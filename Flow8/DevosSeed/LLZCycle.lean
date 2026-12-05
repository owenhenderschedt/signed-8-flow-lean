import Flow8.DevosSeed.LLZInput
import Flow8.DevosSeed.ConcreteSplice
import Flow8.DevosSeed.ClaimFiveArcs
import Mathlib.Data.Nat.ModEq

/-! Necessary cyclic order of terminal pairs. Once a common concrete
circle is found, nonalternation gives an explicit disjoint linkage.
This does not assert that the common circle or the contraction exists. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

/-- Indices of edges in the directed arc from a to b. -/
def ArcEdgeIndex {n : ℕ} (a b i : Fin n) : Prop :=
  if a.val ≤ b.val then a.val ≤ i.val ∧ i.val < b.val else a.val ≤ i.val ∨ i.val < b.val

private theorem openArc_flip {n : ℕ} {a b i : Fin n} (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) :
    InOpenCyclicArc a b i ↔ ¬ InOpenCyclicArc b a i := by
  have hia' : i.val ≠ a.val := fun h => hia (Fin.ext h)
  have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [InOpenCyclicArc, if_pos h, if_neg (not_lt_of_ge h.le)]
    omega
  · simp only [InOpenCyclicArc, if_pos h, if_neg (not_lt_of_ge h.le)]
    omega

private theorem sorted_separation {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : InOpenCyclicArc a b c = InOpenCyclicArc a b d) :
    ∃ a' b' c' d' : Fin n,
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
      ((c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) ∧
      ∀ i, ArcEdgeIndex a' b' i → ¬ ArcEdgeIndex c' d' i := by
  have haa : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  simp only [InOpenCyclicArc, if_pos hab] at h
  by_cases hc : a < c ∧ c < b
  · have hd : a < d ∧ d < b := h ▸ hc
    refine ⟨b,a,c,d,Or.inr ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro i hi hj
    have hab' : ¬ b.val ≤ a.val := by omega
    have hcd' : c.val ≤ d.val := by omega
    simp only [ArcEdgeIndex, if_neg hab'] at hi
    simp only [ArcEdgeIndex, if_pos hcd'] at hj
    omega
  · have hd : ¬ (a < d ∧ d < b) := h ▸ hc
    have hp : c < a ∨ b < c := by omega
    have hq : d < a ∨ b < d := by omega
    have hab' : a.val ≤ b.val := by omega
    have hcd' : c.val ≤ d.val := by omega
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · refine ⟨a,b,c,d,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
      intro i hi hj
      simp only [ArcEdgeIndex, if_pos hab'] at hi
      simp only [ArcEdgeIndex, if_pos hcd'] at hj
      omega
    · refine ⟨a,b,d,c,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,?_⟩
      intro i hi hj
      have hdc : ¬ d.val ≤ c.val := by omega
      simp only [ArcEdgeIndex, if_pos hab'] at hi
      simp only [ArcEdgeIndex, if_neg hdc] at hj
      omega
    · omega
    · refine ⟨a,b,c,d,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
      intro i hi hj
      simp only [ArcEdgeIndex, if_pos hab'] at hi
      simp only [ArcEdgeIndex, if_pos hcd'] at hj
      omega

/-- If two pairs of distinct terminals fail to alternate, one can
choose one arc for each pair with disjoint edge indices. -/
theorem disjoint_arc_indices_of_nonalternating {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : InOpenCyclicArc a b c = InOpenCyclicArc a b d) :
    ∃ a' b' c' d' : Fin n,
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
      ((c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) ∧
      ∀ i, ArcEdgeIndex a' b' i → ¬ ArcEdgeIndex c' d' i := by
  have flip : InOpenCyclicArc b a c = InOpenCyclicArc b a d := propext
    ((openArc_flip hab.symm hbc.symm hac.symm).trans
      ((Iff.of_eq h).not.trans (openArc_flip hab.symm hbd.symm had.symm).symm))
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hcd with h₂ | h₂
  · exact sorted_separation h₁ h₂ hac had hbc hbd h
  · obtain ⟨a',b',c',d',ha,hc,hl⟩ := sorted_separation h₁ h₂ had hac hbd hbc h.symm
    exact ⟨a',b',c',d',ha,hc.symm,hl⟩
  · obtain ⟨a',b',c',d',ha,hc,hl⟩ := sorted_separation h₁ h₂ hbc hbd hac had flip
    exact ⟨a',b',c',d',ha.symm,hc,hl⟩
  · obtain ⟨a',b',c',d',ha,hc,hl⟩ := sorted_separation h₁ h₂ hbd hbc had hac flip.symm
    exact ⟨a',b',c',d',ha.symm,hc.symm,hl⟩

private def idx {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n :=
  ⟨j % n, Nat.mod_lt _ hn⟩

private theorem next_idx {n : ℕ} (hn : 0 < n) (j : ℕ) :
    next (idx hn j) = idx hn (j + 1) := by
  apply Fin.ext
  change (if j % n + 1 = n then 0 else j % n + 1) = (j + 1) % n
  have hb := Nat.mod_lt j hn
  have heq : (j % n + 1) % n = (j + 1) % n := Nat.mod_add_mod _ _ _
  rw [← heq]
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact (Nat.mod_eq_of_lt (show j % n + 1 < n by omega)).symm

private def arcLength {n : ℕ} (a b : Fin n) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else n - a.val + b.val

private theorem arcLength_lt {n : ℕ} (a b : Fin n) : arcLength a b < n := by
  unfold arcLength
  have ha := a.isLt
  have hb := b.isLt
  split <;> omega

private theorem idx_arc_end {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    idx hn (a.val + arcLength a b) = b := by
  apply Fin.ext
  change (a.val + arcLength a b) % n = b.val
  by_cases h : a.val ≤ b.val
  · rw [arcLength, if_pos h, show a.val + (b.val - a.val) = b.val by omega,
      Nat.mod_eq_of_lt b.isLt]
  · have ha := a.isLt
    rw [arcLength, if_neg h, show a.val + (n - a.val + b.val) = n + b.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]

private theorem idx_mem_arc {n : ℕ} (hn : 0 < n) (a b : Fin n) (j : ℕ) (hj : j < arcLength a b) :
    ArcEdgeIndex a b (idx hn (a.val + j)) := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · simp only [arcLength, if_pos h] at hj
    simp only [ArcEdgeIndex, if_pos h, idx, Fin.val_mk]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [arcLength, if_neg h] at hj
    simp only [ArcEdgeIndex, if_neg h, idx, Fin.val_mk]
    by_cases h' : a.val + j < n
    · rw [Nat.mod_eq_of_lt h']
      exact Or.inl (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.val + j), Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (by omega)

variable {V E : Type*} (G : SignedGraph V E)

private theorem exists_index_segment {n : ℕ} (hn : 0 < n) (c : Fin n → V) (eAt : Fin n → E)
    (hEdge : ∀ j, ∃ b : Bool, G.vertex (eAt j) b = c j ∧ G.vertex (eAt j) (!b) = c (next j))
    (start length : ℕ) :
    ∃ p : G.ActualWalk (c (idx hn start)) (c (idx hn (start + length))),
      p.edges = (List.range length).map (fun j => eAt (idx hn (start + j))) := by
  induction length with
  | zero => exact ⟨.nil _, rfl⟩
  | succ len ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨b,h₁,h₂⟩ := hEdge (idx hn (start+len))
    rw [next_idx] at h₂
    let q : G.ActualWalk (c (idx hn (start + len))) (c (idx hn (start + (len + 1)))) :=
      (Remaining.Data.Walk.cons (eAt (idx hn (start + len))) b (.nil _)).cast h₁ h₂
    refine ⟨p.append q, ?_⟩
    simp [q, Remaining.Data.Walk.edges, hp, List.range_succ]

/-- A directed arc in a concrete circle has a walk using its exact
edge indices, with no repeated edge. -/
theorem exists_circular_arc {n : ℕ} (c : Fin n → V) (eAt : Fin n → E)
    (hInj : Function.Injective eAt)
    (hEdge : ∀ j, ∃ b : Bool, G.vertex (eAt j) b = c j ∧ G.vertex (eAt j) (!b) = c (next j))
    (a b : Fin n) :
    ∃ p : G.ActualWalk (c a) (c b), p.edges.Nodup ∧
      ∀ e ∈ p.edges, ∃ j, ArcEdgeIndex a b j ∧ eAt j = e := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  obtain ⟨p,hp⟩ := exists_index_segment G hn c eAt hEdge a.val (arcLength a b)
  have ha : idx hn a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  let q := p.cast (congrArg c ha) (congrArg c (idx_arc_end hn a b))
  have heq : q.edges = p.edges := Remaining.Data.Walk.edges_cast _ _ _
  refine ⟨q, ?_, ?_⟩
  · rw [heq,hp]
    apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj he
    have hlt₁ := List.mem_range.mp hi
    have hlt₂ := List.mem_range.mp hj
    have hn' := arcLength_lt a b
    have he' : Nat.ModEq n (a.val + i) (a.val + j) := congrArg Fin.val (hInj he)
    have he'' : i % n = j % n := Nat.ModEq.add_left_cancel' a.val he'
    rwa [Nat.mod_eq_of_lt (hlt₁.trans hn'), Nat.mod_eq_of_lt (hlt₂.trans hn')] at he''
  · intro e he
    rw [heq,hp] at he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact ⟨_, idx_mem_arc hn a b j (List.mem_range.mp hj), rfl⟩

/-- Closed arc of vertices, including both endpoints. -/
def ArcVertexIndex {n : ℕ} (a b i : Fin n) : Prop :=
  ArcEdgeIndex a b i ∨ i = b

private theorem exists_index_segment_exact {n : ℕ} (hn : 0 < n) (c : Fin n → V) (eAt : Fin n → E)
    (hEdge : ∀ j, ∃ b : Bool, G.vertex (eAt j) b = c j ∧ G.vertex (eAt j) (!b) = c (next j))
    (start length : ℕ) :
    ∃ p : G.ActualWalk (c (idx hn start)) (c (idx hn (start + length))),
      p.edges = (List.range length).map (fun j => eAt (idx hn (start + j))) ∧
      p.vertices = (List.range (length+1)).map (fun j => c (idx hn (start + j))) := by
  induction length with
  | zero => exact ⟨.nil _,rfl,by simp [Remaining.Data.Walk.vertices]⟩
  | succ len ih =>
    obtain ⟨p,hp,hv⟩ := ih
    obtain ⟨b,h₁,h₂⟩ := hEdge (idx hn (start+len))
    rw [next_idx] at h₂
    let q : G.ActualWalk (c (idx hn (start + len))) (c (idx hn (start + (len + 1)))) :=
      (Remaining.Data.Walk.cons (eAt (idx hn (start + len))) b (.nil _)).cast h₁ h₂
    refine ⟨p.append q, ?_,?_⟩
    · simp [q, Remaining.Data.Walk.edges, hp, List.range_succ]
    · rw [show (p.append q).vertices = p.vertices ++ [c (idx hn (start + (len+1)))] from
        Remaining.Data.Walk.vertices_append_step_cast _ _ _ _ _, hv]
      simp only [List.range_succ, List.map_append, List.map_singleton, Nat.add_assoc]

private theorem idx_mem_arc_converse {n : ℕ} (hn : 0 < n) (a b i : Fin n)
    (hi : ArcEdgeIndex a b i) : ∃ j < arcLength a b, idx hn (a.val + j) = i := by
  have ha := a.isLt
  have hb := b.isLt
  have hi' := i.isLt
  by_cases h : a.val ≤ b.val
  · simp only [ArcEdgeIndex,if_pos h] at hi
    refine ⟨i.val - a.val, ?_, Fin.ext ?_⟩
    · simp only [arcLength,if_pos h]; omega
    · change (a.val + (i.val - a.val)) % n = i.val
      rw [show a.val + (i.val - a.val) = i.val by omega, Nat.mod_eq_of_lt hi']
  · simp only [ArcEdgeIndex,if_neg h] at hi
    rcases hi with hi | hi
    · refine ⟨i.val - a.val, ?_, Fin.ext ?_⟩
      · simp only [arcLength,if_neg h]; omega
      · change (a.val + (i.val - a.val)) % n = i.val
        rw [show a.val + (i.val - a.val) = i.val by omega, Nat.mod_eq_of_lt hi']
    · refine ⟨n - a.val + i.val, ?_, Fin.ext ?_⟩
      · simp only [arcLength,if_neg h]; omega
      · change (a.val + (n - a.val + i.val)) % n = i.val
        rw [show a.val + (n - a.val + i.val) = n + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi']

/-- The arc along an injectively indexed boundary is a concrete path,
with its exact edge and closed-arc vertex membership. -/
theorem exists_circular_simple_arc {n : ℕ} (c : Fin n → V) (eAt : Fin n → E)
    (hV : Function.Injective c) (_hE : Function.Injective eAt)
    (hStep : ∀ j, ∃ b : Bool, G.vertex (eAt j) b = c j ∧ G.vertex (eAt j) (!b) = c (next j))
    (a b : Fin n) :
    ∃ p : G.ActualWalk (c a) (c b), p.vertices.Nodup ∧ p.edges.Nodup ∧
      (∀ e, e ∈ p.edges ↔ ∃ j, ArcEdgeIndex a b j ∧ eAt j = e) ∧
      (∀ v, v ∈ p.vertices ↔ ∃ j, ArcVertexIndex a b j ∧ c j = v) := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  obtain ⟨p,hp,hv⟩ := exists_index_segment_exact G hn c eAt hStep a.val (arcLength a b)
  have ha : idx hn a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  let q := p.cast (congrArg c ha) (congrArg c (idx_arc_end hn a b))
  have qe : q.edges = p.edges := Remaining.Data.Walk.edges_cast _ _ _
  have qv : q.vertices = p.vertices := Remaining.Data.Walk.vertices_cast _ _ _
  have hN : q.vertices.Nodup := by
    rw [qv,hv]
    apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj he
    have hlt₁ := List.mem_range.mp hi
    have hlt₂ := List.mem_range.mp hj
    have hn' := arcLength_lt a b
    have he' : Nat.ModEq n (a.val + i) (a.val + j) := congrArg Fin.val (hV he)
    have he'' : i % n = j % n := Nat.ModEq.add_left_cancel' a.val he'
    rwa [Nat.mod_eq_of_lt (by omega : i < n), Nat.mod_eq_of_lt (by omega : j < n)] at he''
  refine ⟨q,hN,q.edges_nodup_of_vertices_nodup hN,?_,?_⟩
  · intro e
    rw [qe,hp]
    constructor
    · intro he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact ⟨_,idx_mem_arc hn a b j (List.mem_range.mp hj),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨r,hr,hrj⟩ := idx_mem_arc_converse hn a b j hj
      exact List.mem_map.mpr ⟨r,List.mem_range.mpr hr,congrArg eAt hrj⟩
  · intro v
    rw [qv,hv]
    constructor
    · intro hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      have hj' := List.mem_range.mp hj
      by_cases ht : j = arcLength a b
      · exact ⟨_,Or.inr (ht.symm ▸ idx_arc_end hn a b),rfl⟩
      · exact ⟨_,Or.inl (idx_mem_arc hn a b j (by omega)),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases hj with hj | hj
      · obtain ⟨r,hr,hrj⟩ := idx_mem_arc_converse hn a b j hj
        exact List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),congrArg c hrj⟩
      · subst j
        exact List.mem_map.mpr ⟨arcLength a b,List.mem_range.mpr (by omega),congrArg c (idx_arc_end hn a b)⟩

private theorem reorient_arc {n : ℕ} (c : Fin n → V) {a b a' b' : Fin n}
    (h : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
    (p : G.ActualWalk (c a') (c b')) (hp : p.edges.Nodup) :
    ∃ q : G.ActualWalk (c a) (c b), q.edges.Nodup ∧ ∀ e, e ∈ q.edges ↔ e ∈ p.edges := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p,hp,fun _ => Iff.rfl⟩
  · exact ⟨p.reverse,by simpa only [Remaining.Data.Walk.edges_reverse] using List.nodup_reverse.mpr hp,by simp⟩

/-- If weak disjoint linkage is absent, endpoints of any two pairs
already lying on a common concrete circle must alternate. -/
theorem alternating_of_common_circle_no_weakLinks {n k : ℕ}
    (A : Finset E) (c : Fin n → V) (eAt : Fin n → E) (pos : Fin k × Bool → Fin n)
    (hInj : Function.Injective eAt) (hPos : Function.Injective pos)
    (hMem : ∀ i, eAt i ∈ A)
    (hEdge : ∀ j, ∃ b : Bool, G.vertex (eAt j) b = c j ∧ G.vertex (eAt j) (!b) = c (next j))
    (hNo : ¬ HasWeakTwoLinks G A (c ∘ pos)) :
    Alternating pos := by
  intro i j hij
  let a := pos (i,false)
  let b := pos (i,true)
  let d := pos (j,false)
  let e := pos (j,true)
  have hab : a ≠ b := fun h => Bool.false_ne_true (congrArg Prod.snd (hPos h))
  have hde : d ≠ e := fun h => Bool.false_ne_true (congrArg Prod.snd (hPos h))
  have had : a ≠ d := fun h => hij (congrArg Prod.fst (hPos h))
  have hae : a ≠ e := fun h => hij (congrArg Prod.fst (hPos h))
  have hbd : b ≠ d := fun h => hij (congrArg Prod.fst (hPos h))
  have hbe : b ≠ e := fun h => hij (congrArg Prod.fst (hPos h))
  intro h
  obtain ⟨a',b',d',e',h₁,h₂,hd⟩ := disjoint_arc_indices_of_nonalternating hab hde had hae hbd hbe h
  obtain ⟨p,hpn,hp⟩ := exists_circular_arc G c eAt hInj hEdge a' b'
  obtain ⟨q,hqn,hq⟩ := exists_circular_arc G c eAt hInj hEdge d' e'
  obtain ⟨r,hrn,hr⟩ := reorient_arc G c h₁ p hpn
  obtain ⟨s,hsn,hs⟩ := reorient_arc G c h₂ q hqn
  apply hNo
  refine ⟨i,j,hij,r,s,hrn,hsn,?_,?_,?_⟩
  · intro f hf
    obtain ⟨z,_,rfl⟩ := hp f ((hr f).mp hf)
    exact hMem _
  · intro f hf
    obtain ⟨z,_,rfl⟩ := hq f ((hs f).mp hf)
    exact hMem _
  · intro f hf hf'
    obtain ⟨z,hz,heq⟩ := hp f ((hr f).mp hf)
    obtain ⟨z',hz',heq'⟩ := hq f ((hs f).mp hf')
    have he := hInj (heq.trans heq'.symm)
    exact hd z hz (he.symm ▸ hz')

end Flow8.DevosSeed.LinkageObstruction

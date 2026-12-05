import Flow8.DevosSeed.ClaimEightSeries
import Flow8.DevosSeed.ClaimThreePath

/-! Positive edges of a minimum signature are connected. A bridge of
that positive selection has exactly one negative companion in its
ambient two-edge cut. All statements are local to a selected support. -/
namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

noncomputable def positiveOn (A : Finset E) : Finset E := by
  classical
  exact A.filter (fun e => ¬ G.negative e)

@[simp] theorem mem_positiveOn {A : Finset E} {e : E} :
    e ∈ G.positiveOn A ↔ e ∈ A ∧ ¬ G.negative e := by
  classical
  simp [positiveOn]

def IsMinimumSignatureOn (A : Finset E) : Prop :=
  ∀ t : V → Bool, G.negCount A ≤ (G.switchBool t).negCount A

theorem isMinimumSignatureOn_univ : G.IsMinimumSignatureOn Finset.univ ↔ G.IsMinimumSignature :=
  Iff.rfl

theorem exists_isMinimumSignatureOn (A : Finset E) :
    ∃ t : V → Bool, (G.switchBool t).IsMinimumSignatureOn A := by
  classical
  let attainable (n : Nat) : Prop := ∃ t : V → Bool, (G.switchBool t).negCount A = n
  have hex : ∃ n, attainable n := ⟨_, fun _ => false, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  refine ⟨t,fun f => ?_⟩
  rw [G.switchBool_comp,ht]
  exact Nat.find_min' hex ⟨_,rfl⟩

/-- The positive and negative parts of a cut obey the minimum-signature
inequality, without counting edges outside the selected support. -/
theorem minimumSignatureOn_positive_cut {A : Finset E}
    (hm : G.IsMinimumSignatureOn A) (S : Finset V) :
    G.negCount (G.boundaryOn A S) ≤ (G.boundaryOn (G.positiveOn A) S).card := by
  classical
  let N := A.filter G.negative
  let B := G.boundaryOn A S
  let M := G.boundaryOn (G.positiveOn A) S
  let t : V → Bool := fun v => decide (v ∈ S)
  have hN : B.filter G.negative = N ∩ B := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, N, B, G.mem_boundaryOn]
    tauto
  have hM : M = B \ N := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter, M, B, N, G.mem_boundaryOn,G.mem_positiveOn]
    tauto
  have hToggle : A.filter (G.switchBool t).negative = (N \ B) ∪ (B \ N) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,G.mem_boundaryOn,N,B,t]
    rw [G.negative_switch_shore]
    simp only [boundary,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hDis : Disjoint (N \ B) (B \ N) := Finset.disjoint_left.mpr
    (fun e hn hb => (Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hb).1)
  have hCard := hm t
  change N.card ≤ (A.filter (G.switchBool t).negative).card at hCard
  rw [hToggle,Finset.card_union_of_disjoint hDis] at hCard
  have hNcard := Finset.card_sdiff_add_card_inter N B
  change (B.filter G.negative).card ≤ M.card
  rw [hN,hM]
  omega

/-- Positivity preserves connectivity in a minimum signature. -/
theorem positiveOn_connected {A : Finset E} {W : Finset V}
    (hm : G.IsMinimumSignatureOn A) (hAw : A ⊆ G.edgesInside A W)
    (hConn : G.ConnectedOn A W) :
    G.ConnectedOn (G.positiveOn A) W := by
  classical
  let B := G.positiveOn A
  let H := (G.underlyingOn (↑B : Set E)).induce (↑W : Set V)
  letI : Nonempty (↑W : Set V) := hConn.nonempty
  refine ⟨fun u v => ?_⟩
  by_contra hReach
  let S := W.filter fun w => ∃ hw : w ∈ W, H.Reachable u ⟨w,hw⟩
  have hSm (w : ↑W) : w.val ∈ S ↔ H.Reachable u w := by
    simp [S]
  have hS : S.Nonempty := ⟨u.val,(hSm u).mpr (.refl _)⟩
  have hSW : S ⊂ W := Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)
    |>.mpr ⟨v.val,v.property,fun hv => hReach ((hSm v).mp hv)⟩
  let A₀ := G.edgesInside A W
  have hConA₀ : G.ConnectedOn A₀ W := by
    let φ : ((G.underlyingOn (↑A : Set E)).induce (↑W : Set V)) →g
        ((G.underlyingOn (↑A₀ : Set E)).induce (↑W : Set V)) :=
      { toFun := id
        map_rel' := by
          rintro x y ⟨hne,e,he,b,hx,hy⟩
          refine ⟨hne,e,G.mem_edgesInside.mpr ⟨he,?_⟩,b,hx,hy⟩
          cases b
          · exact ⟨hx.symm ▸ x.property,hy.symm ▸ y.property⟩
          · exact ⟨hy.symm ▸ y.property,hx.symm ▸ x.property⟩ }
    exact hConn.map φ Function.surjective_id
  have hNo (e : E) (hA : e ∈ A₀) (hp : ¬ G.negative e) : e ∉ G.boundaryOn A₀ S := by
    intro he
    obtain ⟨hA',hW0,hW1⟩ := G.mem_edgesInside.mp hA
    let x : (↑W : Set V) := ⟨G.vertex e false,hW0⟩
    let y : (↑W : Set V) := ⟨G.vertex e true,hW1⟩
    have hxy : H.Reachable x y := by
      by_cases h : G.vertex e false = G.vertex e true
      · rw [show x = y from Subtype.ext h]
      · exact (show H.Adj x y from ⟨h,e,G.mem_positiveOn.mpr ⟨hA',hp⟩,false,rfl,rfl⟩).reachable
    apply (G.mem_boundaryOn.mp he).2
    have hstep : H.Reachable u x ↔ H.Reachable u y :=
      ⟨fun h => h.trans hxy,fun h => h.trans hxy.symm⟩
    exact propext ((hSm x).trans (hstep.trans (hSm y).symm))
  have hPos : G.boundaryOn (G.positiveOn A₀) S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hh,hcut⟩ := G.mem_boundaryOn.mp he
    obtain ⟨hA,hp⟩ := G.mem_positiveOn.mp hh
    exact hNo e hA hp (G.mem_boundaryOn.mpr ⟨hA,hcut⟩)
  have hAll : A₀ = A := Finset.Subset.antisymm (Finset.filter_subset _ _) hAw
  have h := G.minimumSignatureOn_positive_cut hm S
  rw [hAll] at hPos
  rw [hPos,Finset.card_empty] at h
  have hp : 0 < (G.boundaryOn A S).card := G.boundaryOn_card_pos_of_connectedOn A hConn hS hSW
  obtain ⟨e,he⟩ := Finset.card_pos.mp hp
  have heN : G.negative e := by
    by_contra hnp
    exact Finset.notMem_empty _ (hPos ▸ G.mem_boundaryOn.mpr
      ⟨G.mem_positiveOn.mpr ⟨(G.mem_boundaryOn.mp he).1,hnp⟩,(G.mem_boundaryOn.mp he).2⟩)
  exact (Nat.not_lt_of_ge h) (Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,heN⟩⟩)


/-- The two parts of a cut are its negative and positive edge IDs. -/
theorem cut_card_eq_neg_add_pos (A : Finset E) (S : Finset V) :
    (G.boundaryOn A S).card =
      G.negCount (G.boundaryOn A S) + (G.boundaryOn (G.positiveOn A) S).card := by
  classical
  have hP : ((G.boundaryOn A S).filter (fun e => ¬ G.negative e)) =
      G.boundaryOn (G.positiveOn A) S := by
    ext e
    simp only [Finset.mem_filter,G.mem_boundaryOn,G.mem_positiveOn]
    tauto
  unfold negCount
  rw [← hP]
  exact (Finset.card_filter_add_card_filter_not G.negative).symm

theorem ambient_cut_of_positive_singleton {A : Finset E} {S : Finset V} {p : E}
    (hm : G.IsMinimumSignatureOn A) (hBr : G.BridgelessOn A)
    (hCut : G.boundaryOn (G.positiveOn A) S = {p}) :
    ∃ q, G.negative q ∧ ¬ G.negative p ∧ p ≠ q ∧ G.boundaryOn A S = {p,q} := by
  classical
  have hp : p ∈ G.boundaryOn (G.positiveOn A) S := by simp [hCut]
  have hpA : p ∈ G.boundaryOn A S := by
    obtain ⟨h,hb⟩ := G.mem_boundaryOn.mp hp
    exact G.mem_boundaryOn.mpr ⟨(G.mem_positiveOn.mp h).1,hb⟩
  have hpP := (G.mem_positiveOn.mp (G.mem_boundaryOn.mp hp).1).2
  have h₁ := G.minimumSignatureOn_positive_cut hm S
  have h₂ := G.cut_card_eq_neg_add_pos A S
  have hNe := G.boundaryOn_card_ne_one_of_bridgeless hBr S
  rw [hCut,Finset.card_singleton] at h₁ h₂
  have hQ : G.negCount (G.boundaryOn A S) = 1 := by omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hQ
  have hq' : q ∈ (G.boundaryOn A S).filter G.negative := by rw [hq]; simp
  obtain ⟨hqA,hqN⟩ := Finset.mem_filter.mp hq'
  have hpq : p ≠ q := fun hi => hpP (hi.symm ▸ hqN)
  refine ⟨q,hqN,hpP,hpq,Finset.Subset.antisymm ?_ ?_⟩
  · intro e he
    obtain ⟨hea,hb⟩ := G.mem_boundaryOn.mp he
    by_cases hneg : G.negative e
    · have hh : e ∈ (G.boundaryOn A S).filter G.negative := Finset.mem_filter.mpr ⟨he,hneg⟩
      rw [hq,Finset.mem_singleton] at hh
      exact hh.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    · have hh : e ∈ G.boundaryOn (G.positiveOn A) S :=
        G.mem_boundaryOn.mpr ⟨G.mem_positiveOn.mpr ⟨hea,hneg⟩,hb⟩
      rw [hCut,Finset.mem_singleton] at hh
      exact hh.symm ▸ Finset.mem_insert_self p {q}
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hpA
    · exact (Finset.mem_singleton.mp he).symm ▸ hqA

/-- A missing alternate route determines the actual two-cut shore. -/
theorem exists_positive_bridge_shore {A : Finset E} {W : Finset V}
    (hm : G.IsMinimumSignatureOn A) (hBr : G.BridgelessOn A)
    (hAw : A ⊆ G.edgesInside A W)
    {p : E} (hp : p ∈ G.positiveOn A)
    (hB : ¬ (G.underlyingOn (↑((G.positiveOn A).erase p) : Set E)).Reachable
      (G.vertex p false) (G.vertex p true)) :
    ∃ (S : Finset V) (q : E), S ⊂ W ∧ G.vertex p false ∈ S ∧ G.vertex p true ∉ S ∧
      G.negative q ∧ p ≠ q ∧ G.boundaryOn A S = {p,q} ∧
      G.boundaryOn (G.positiveOn A) S = {p} := by
  classical
  let B := (G.positiveOn A).erase p
  let R := G.reachableShore B (G.vertex p false)
  let S := W ∩ R
  have hpA := (G.mem_positiveOn.mp hp).1
  have hW' := (G.mem_edgesInside.mp (hAw hpA)).2
  have hp₀ : G.vertex p false ∈ S := Finset.mem_inter.mpr
    ⟨hW'.1,G.mem_reachableShore.mpr (.refl _)⟩
  have hp₁ : G.vertex p true ∉ S := fun hh => hB (G.mem_reachableShore.mp (Finset.mem_inter.mp hh).2)
  have hPs : G.boundaryOn (G.positiveOn A) S = {p} := by
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨hePos,hc⟩ := G.mem_boundaryOn.mp he
      by_contra! hn
      have hn' : e ≠ p := by simpa using hn
      have hBW := (G.mem_edgesInside.mp (hAw (G.mem_positiveOn.mp hePos).1)).2
      have hBE : e ∈ B := Finset.mem_erase.mpr ⟨hn',hePos⟩
      have hR := G.boundaryOn_reachable_eq_empty B (G.vertex p false)
      have hbr : (G.vertex e false ∈ R) = (G.vertex e true ∈ R) := by
        by_contra hbr
        have hC : e ∈ G.boundaryOn B R := G.mem_boundaryOn.mpr ⟨hBE,hbr⟩
        rw [hR] at hC
        exact Finset.notMem_empty _ hC
      apply hc
      simp [S,hBW.1,hBW.2,hbr]
    · apply Finset.singleton_subset_iff.mpr
      exact G.mem_boundaryOn.mpr ⟨hp,fun he => hp₁ (he ▸ hp₀)⟩
  obtain ⟨q,hq,_,hpq,hC⟩ := G.ambient_cut_of_positive_singleton hm hBr hPs
  exact ⟨S,q,Finset.ssubset_iff_of_subset Finset.inter_subset_left |>.mpr
    ⟨_,hW'.2,hp₁⟩,hp₀,hp₁,hq,hpq,hC,hPs⟩

/-- A positive edge-reachability projection which removes an attached shore.
Its only bridge port is mapped to the retained endpoint, so that edge does
not appear in the resulting route. -/
theorem reachable_inside_complement_of_single_cut {B : Finset E} {W S : Finset V}
    (hBW : B ⊆ G.edgesInside B W)
    (r : V) (hr : ∀ e ∈ G.boundaryOn B S, ∀ b, G.vertex e b ∉ S → G.vertex e b = r)
    {u v : V} (hu : u ∉ S) (hv : v ∉ S)
    (hUV : (G.underlyingOn (↑B : Set E)).Reachable u v) :
    (G.underlyingOn (↑(G.edgesInside B (W \ S)) : Set E)).Reachable u v := by
  classical
  let q (v : V) : V := if v ∈ S then r else v
  let D := G.edgesInside B (W \ S)
  have hEdge (e : E) (he : e ∈ B) (b : Bool) :
      (G.underlyingOn (↑D : Set E)).Reachable (q (G.vertex e b)) (q (G.vertex e (!b))) := by
    have hW₀ := (G.mem_edgesInside.mp (hBW he)).2.1
    have hW₁ := (G.mem_edgesInside.mp (hBW he)).2.2
    have hf : (G.underlyingOn (↑D : Set E)).Reachable (q (G.vertex e false)) (q (G.vertex e true)) := by
      by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S
      · simp [q,h₀,h₁]
      · have hc : e ∈ G.boundaryOn B S := G.mem_boundaryOn.mpr ⟨he,fun h => h₁ (h ▸ h₀)⟩
        simp [q,h₀,hr e hc true h₁]
      · have hc : e ∈ G.boundaryOn B S := G.mem_boundaryOn.mpr ⟨he,fun h => h₀ (h.symm ▸ h₁)⟩
        simp [q,h₁,hr e hc false h₀]
      · have hd : e ∈ D := G.mem_edgesInside.mpr
          ⟨he,Finset.mem_sdiff.mpr ⟨hW₀,h₀⟩,Finset.mem_sdiff.mpr ⟨hW₁,h₁⟩⟩
        simpa [q,h₀,h₁] using G.reachable_step_of_mem D e hd false
    cases b
    · exact hf
    · exact hf.symm
  obtain ⟨w⟩ := hUV
  have hf {a b : V} (p : (G.underlyingOn (↑B : Set E)).Walk a b) :
      (G.underlyingOn (↑D : Set E)).Reachable (q a) (q b) := by
    induction p with
    | nil => exact .refl _
    | cons h p ih =>
      obtain ⟨_,e,he,b,hx,hy⟩ := h
      exact (hx ▸ hy ▸ hEdge e he b).trans ih
  simpa [q,hu,hv] using hf w

end Flow8.SignedGraph

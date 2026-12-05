import Flow8.DevosSeed.LLZTwoCuts
import Flow8.DevosSeed.ClaimNineThetaLift
import Flow8.DevosSeed.LinkageCapGlue

/-! Splitting a connected fibre at a concrete internal bridge. The
boundary arithmetic and connectedness are proved on the original edge
IDs, so this applies to contractions of selected multigraphs. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem boundaryOn_disjoint_union_card_bridge (A : Finset E) (L R : Finset V)
    (hLR : Disjoint L R) :
    (G.boundaryOn A L).card + (G.boundaryOn A R).card =
      (G.boundaryOn A (L ∪ R)).card + 2 * (G.boundaryOn A L ∩ G.boundaryOn A R).card := by
  classical
  have hi : G.boundaryOn A L ∩ G.boundaryOn A R = A.filter (fun e =>
      ((G.vertex e false ∈ L) ≠ (G.vertex e true ∈ L)) ∧
      ((G.vertex e false ∈ R) ≠ (G.vertex e true ∈ R))) := by
    ext e
    simp only [G.mem_boundaryOn, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [hi]
  unfold boundaryOn
  simp only [Finset.card_filter, two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.mem_union]
  have h₀ (hy : G.vertex e false ∈ L) (hz : G.vertex e false ∈ R) : False :=
    Finset.disjoint_left.mp hLR hy hz
  have h₁ (hy : G.vertex e true ∈ L) (hz : G.vertex e true ∈ R) : False :=
    Finset.disjoint_left.mp hLR hy hz
  by_cases hLf : G.vertex e false ∈ L <;> by_cases hLt : G.vertex e true ∈ L <;>
    by_cases hRf : G.vertex e false ∈ R <;> by_cases hRt : G.vertex e true ∈ R <;> simp_all

private theorem boundaryOn_inside_union_eq_inter_bridge (A : Finset E) (L R : Finset V)
    (hLR : Disjoint L R) :
    G.boundaryOn (G.edgesInside A (L ∪ R)) L =
      G.boundaryOn A L ∩ G.boundaryOn A R := by
  classical
  ext e
  simp only [G.mem_boundaryOn,G.mem_edgesInside,Finset.mem_inter,Finset.mem_union]
  have h₀ (hy : G.vertex e false ∈ L) (hz : G.vertex e false ∈ R) : False :=
    Finset.disjoint_left.mp hLR hy hz
  have h₁ (hy : G.vertex e true ∈ L) (hz : G.vertex e true ∈ R) : False :=
    Finset.disjoint_left.mp hLR hy hz
  by_cases hLf : G.vertex e false ∈ L <;> by_cases hLt : G.vertex e true ∈ L <;>
    by_cases hRf : G.vertex e false ∈ R <;> by_cases hRt : G.vertex e true ∈ R <;> simp_all

/-- The two components formed by deleting an internal bridge. -/
structure FiberBridgeSplit (A : Finset E) (S : Finset V) (e : E) where
  left : Finset V
  right : Finset V
  left_end : G.vertex e false ∈ left
  right_end : G.vertex e true ∈ right
  cover : left ∪ right = S
  disjoint : Disjoint left right
  left_connected : G.ConnectedOn (G.edgesInside A left) left
  right_connected : G.ConnectedOn (G.edgesInside A right) right
  internal : G.boundaryOn (G.edgesInside A S) left = {e}
  boundary_sum : (G.boundaryOn A left).card + (G.boundaryOn A right).card =
    (G.boundaryOn A S).card + 2

theorem FiberBridgeSplit.left_subset {A : Finset E} {S : Finset V} {e : E}
    (P : G.FiberBridgeSplit A S e) : P.left ⊆ S :=
  fun _ hx => by rw [← P.cover]; exact Finset.mem_union_left _ hx

theorem FiberBridgeSplit.right_subset {A : Finset E} {S : Finset V} {e : E}
    (P : G.FiberBridgeSplit A S e) : P.right ⊆ S :=
  fun _ hx => by rw [← P.cover]; exact Finset.mem_union_right _ hx

/-- The bridge's two component shores are connected and meet just the
one concrete bridge. Their ambient boundary sizes add to the whole
fibre's boundary size plus two. -/
theorem exists_fiberBridgeSplit {A : Finset E} {S : Finset V}
    (hConn : G.ConnectedOn (G.edgesInside A S) S) {e : E}
    (he : e ∈ G.edgesInside A S)
    (hBr : ¬ (G.underlyingOn (↑((G.edgesInside A S).erase e) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true)) :
    Nonempty (G.FiberBridgeSplit A S e) := by
  classical
  let B := G.edgesInside A S
  let D := B.erase e
  let H := G.underlyingOn (↑D : Set E)
  let u := G.vertex e false
  let v := G.vertex e true
  let L := S.filter (fun x => H.Reachable u x)
  let R := S \ L
  have hL (x : V) : x ∈ L ↔ x ∈ S ∧ H.Reachable u x := by simp [L]
  have hU := (G.mem_edgesInside.mp he).2.1
  have hV := (G.mem_edgesInside.mp he).2.2
  have hUL : u ∈ L := (hL u).mpr ⟨hU,.refl _⟩
  have hVR : v ∈ R := Finset.mem_sdiff.mpr ⟨hV,fun h => hBr ((hL _).mp h).2⟩
  have hLR : Disjoint L R := Finset.disjoint_sdiff
  have hCover : L ∪ R = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hInternal : G.boundaryOn B L = {e} := by
    ext f
    rw [G.mem_boundaryOn,Finset.mem_singleton]
    constructor
    · rintro ⟨hf,hn⟩
      by_contra h
      have hp := G.reachable_step_of_mem D f (Finset.mem_erase.mpr ⟨h,hf⟩) false
      have hEnds := (G.mem_edgesInside.mp hf).2
      apply hn
      apply propext
      simpa only [hL,hEnds.1,hEnds.2,true_and] using
        (show H.Reachable u (G.vertex f false) ↔ H.Reachable u (G.vertex f true) from
          ⟨fun h => h.trans hp,fun h => h.trans hp.symm⟩)
    · rintro rfl
      exact ⟨he,fun h => (Finset.mem_sdiff.mp hVR).2 (h ▸ hUL)⟩
  have hTags (x : V) (hx : x ∈ S) : H.Reachable u x ∨ H.Reachable v x := by
    let K := G.underlyingOn (↑B : Set E)
    have keep {a b : V} (h : K.Adj a b) (ha : H.Reachable u a ∨ H.Reachable v a) :
        H.Reachable u b ∨ H.Reachable v b := by
      obtain ⟨_,f,hf,i,ha',hb'⟩ := h
      by_cases heq : f = e
      · subst f
        cases i
        · exact Or.inr (hb' ▸ SimpleGraph.Reachable.refl v)
        · exact Or.inl (hb' ▸ SimpleGraph.Reachable.refl u)
      · have hp := G.reachable_step_of_mem D f (Finset.mem_erase.mpr ⟨heq,hf⟩) i
        rw [ha',hb'] at hp
        exact ha.imp (fun h => h.trans hp) (fun h => h.trans hp)
    have walk {a b : V} (p : K.Walk a b) :
        (H.Reachable u a ∨ H.Reachable v a) → H.Reachable u b ∨ H.Reachable v b := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hp => ih (keep h hp)
    obtain ⟨p⟩ := G.reachable_of_connectedOn hConn hU hx
    exact walk p (Or.inl (.refl _))
  have hR (x : V) : x ∈ R ↔ x ∈ S ∧ H.Reachable v x := by
    constructor
    · intro hx
      obtain ⟨hxS,hxL⟩ := Finset.mem_sdiff.mp hx
      exact ⟨hxS,(hTags x hxS).resolve_left (fun h => hxL ((hL x).mpr ⟨hxS,h⟩))⟩
    · rintro ⟨hxS,hx⟩
      exact Finset.mem_sdiff.mpr ⟨hxS,fun h => hBr (((hL x).mp h).2.trans hx.symm)⟩
  have connected (X : Finset V) (r : V) (hr : r ∈ X)
      (hX : ∀ x, x ∈ X ↔ x ∈ S ∧ H.Reachable r x) :
      G.ConnectedOn (G.edgesInside A X) X := by
    letI : Nonempty (↥X) := ⟨⟨r,hr⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha := (hX _).mp a.property
    have hb := (hX _).mp b.property
    obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable D (ha.2.symm.trans hb.2)
    have hInside : ∀ x ∈ p.vertices, x ∈ X := by
      intro x hx
      exact (hX x).mpr ⟨G.actualWalk_vertices_inside_of_supported p ha.1
        (fun f hf => Finset.mem_of_mem_erase (hp f hf)) x hx,
        ha.2.trans (G.actual_walk_reachable_of_mem p hp hx)⟩
    have hE : ∀ f ∈ p.edges, f ∈ G.edgesInside A X := by
      intro f hf
      exact G.mem_edgesInside.mpr ⟨(G.mem_edgesInside.mp (Finset.mem_of_mem_erase (hp f hf))).1,
        hInside _ (p.end_mem_vertices_of_edge hf false),hInside _ (p.end_mem_vertices_of_edge hf true)⟩
    exact G.actual_walk_reachable_inside p _ X hE hInside _ p.end_mem_vertices
  have hInter : G.boundaryOn A L ∩ G.boundaryOn A R = {e} := by
    rw [← G.boundaryOn_inside_union_eq_inter_bridge A L R hLR,hCover]
    exact hInternal
  have hSum := G.boundaryOn_disjoint_union_card_bridge A L R hLR
  rw [hCover,hInter,Finset.card_singleton] at hSum
  exact ⟨⟨L,R,hUL,hVR,hCover,hLR,connected L u hUL hL,connected R v hVR hR,hInternal,by omega⟩⟩

open Flow8.DevosSeed.LinkageObstruction

/-- A bridge in a terminal-rich two-cut fibre with at most two labels
separates two marked singletons. In a loopless support the fibre is
exactly their common bridge. -/
theorem FiberBridgeSplit.twoCut_marked_singletons
    {A : Finset E} {S : Finset V} {e : E} (P : G.FiberBridgeSplit A S e)
    {k : ℕ} {T : PairTerminals V k}
    (hRich : TerminalRichTwoCuts G A T)
    (hLower : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ (G.boundaryOn A X).card)
    (hProper : S ≠ Finset.univ) (hCut : (G.boundaryOn A S).card = 2)
    (hAtMost : ∀ a b c, T a ∈ S → T b ∈ S → T c ∈ S → a = b ∨ a = c ∨ b = c) :
    ∃ a b, a ≠ b ∧ P.left = {T a} ∧ P.right = {T b} := by
  have proper {X : Finset V} (hX : X ⊆ S) : X ≠ Finset.univ := by
    intro h
    exact hProper (Finset.eq_univ_of_forall (fun v => hX (h.symm ▸ Finset.mem_univ v)))
  have hL := hLower P.left ⟨_,P.left_end⟩ (proper (P.left_subset G))
  have hR := hLower P.right ⟨_,P.right_end⟩ (proper (P.right_subset G))
  have hSum := P.boundary_sum
  have hL₂ : (G.boundaryOn A P.left).card = 2 := by omega
  have hR₂ : (G.boundaryOn A P.right).card = 2 := by omega
  have hRL := hRich P.left ⟨_,P.left_end⟩ (proper (P.left_subset G)) hL₂
  have hRR := hRich P.right ⟨_,P.right_end⟩ (proper (P.right_subset G)) hR₂
  have hMarkL : ∃ a, T a ∈ P.left := by
    rcases hRL with ⟨a,_,_,hA,_⟩ | ⟨a,hA⟩
    · exact ⟨a,hA⟩
    · exact ⟨a,hA.symm ▸ Finset.mem_singleton_self _⟩
  have hMarkR : ∃ a, T a ∈ P.right := by
    rcases hRR with ⟨a,_,_,hA,_⟩ | ⟨a,hA⟩
    · exact ⟨a,hA⟩
    · exact ⟨a,hA.symm ▸ Finset.mem_singleton_self _⟩
  have hDiff (a b) (ha : T a ∈ P.left) (hb : T b ∈ P.right) : a ≠ b :=
    fun h => (Finset.disjoint_left.mp P.disjoint) ha (h.symm ▸ hb)
  rcases hRL with ⟨a,b,hab,ha,hb⟩ | ⟨a,ha⟩
  · obtain ⟨c,hc⟩ := hMarkR
    rcases hAtMost a b c (P.left_subset G ha) (P.left_subset G hb) (P.right_subset G hc)
      with hh | hh | hh
    · exact (hab hh).elim
    · exact (hDiff a c ha hc hh).elim
    · exact (hDiff b c hb hc hh).elim
  · have ha' : T a ∈ P.left := ha.symm ▸ Finset.mem_singleton_self _
    rcases hRR with ⟨b,c,hbc,hb,hc⟩ | ⟨b,hb⟩
    · rcases hAtMost a b c (P.left_subset G ha') (P.right_subset G hb) (P.right_subset G hc)
        with hh | hh | hh
      · exact (hDiff a b ha' hb hh).elim
      · exact (hDiff a c ha' hc hh).elim
      · exact (hbc hh).elim
    · exact ⟨a,b,hDiff a b ha' (hb.symm ▸ Finset.mem_singleton_self _),ha,hb⟩

theorem FiberBridgeSplit.edges_eq_singleton_of_two_singletons
    {A : Finset E} {S : Finset V} {e : E} (P : G.FiberBridgeSplit A S e)
    (hLoop : ∀ f ∈ A, G.vertex f false ≠ G.vertex f true)
    {u v : V} (hu : P.left = {u}) (hv : P.right = {v}) :
    G.edgesInside A S = {e} := by
  have hS : S = {u,v} := by rw [← P.cover,hu,hv]; simp [Finset.singleton_union]
  have hne : u ≠ v := by
    intro h
    subst v
    exact (Finset.disjoint_left.mp P.disjoint)
      (hu.symm ▸ Finset.mem_singleton_self _) (hv.symm ▸ Finset.mem_singleton_self _)
  apply Finset.Subset.antisymm
  · intro f hf
    have h := G.mem_edgesInside.mp hf
    rw [hS] at h
    have h₀ := Finset.mem_insert.mp h.2.1
    have h₁ := Finset.mem_insert.mp h.2.2
    have hCross : f ∈ G.boundaryOn (G.edgesInside A S) P.left := by
      apply G.mem_boundaryOn.mpr
      refine ⟨hf,?_⟩
      rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
      · exact (hLoop f h.1 (h₀.trans h₁.symm)).elim
      · simp [hu,h₀,Finset.mem_singleton.mp h₁,hne.symm]
      · simp [hu,h₁,Finset.mem_singleton.mp h₀,hne.symm]
      · exact (hLoop f h.1 ((Finset.mem_singleton.mp h₀).trans (Finset.mem_singleton.mp h₁).symm)).elim
    exact P.internal ▸ hCross
  · intro f hf
    exact (G.mem_boundaryOn.mp (P.internal.symm ▸ hf)).1

/-- In a terminal-rich three-cut fibre with exactly one label, any
internal bridge cuts off the marked singleton. The complementary
component is connected, has a three-edge boundary and has no label. -/
theorem FiberBridgeSplit.threeCut_marked_leaf
    {A : Finset E} {S : Finset V} {e : E} (P : G.FiberBridgeSplit A S e)
    {k : ℕ} {T : PairTerminals V k}
    (hRich : TerminalRichTwoCuts G A T)
    (hLower : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ (G.boundaryOn A X).card)
    (hProper : S ≠ Finset.univ) (hCut : (G.boundaryOn A S).card = 3)
    (a : Fin k × Bool) (hOnly : ∀ j, T j ∈ S → j = a) :
    (P.left = {T a} ∧ (G.boundaryOn A P.right).card = 3 ∧ ∀ j, T j ∉ P.right) ∨
      (P.right = {T a} ∧ (G.boundaryOn A P.left).card = 3 ∧ ∀ j, T j ∉ P.left) := by
  have proper {X : Finset V} (hX : X ⊆ S) : X ≠ Finset.univ := by
    intro h
    exact hProper (Finset.eq_univ_of_forall (fun v => hX (h.symm ▸ Finset.mem_univ v)))
  have hL := hLower P.left ⟨_,P.left_end⟩ (proper (P.left_subset G))
  have hR := hLower P.right ⟨_,P.right_end⟩ (proper (P.right_subset G))
  have hSum := P.boundary_sum
  have one {X : Finset V} (hX : X ⊆ S) (hN : X.Nonempty)
      (h₂ : (G.boundaryOn A X).card = 2) : X = {T a} := by
    rcases hRich X hN (proper hX) h₂ with ⟨i,j,hij,hi,hj⟩ | ⟨i,hi⟩
    · exact (hij ((hOnly i (hX hi)).trans (hOnly j (hX hj)).symm)).elim
    · have hM : T i ∈ X := hi.symm ▸ Finset.mem_singleton_self _
      exact (hOnly i (hX hM)) ▸ hi
  by_cases h₂ : (G.boundaryOn A P.left).card = 2
  · have h := one (P.left_subset G) ⟨_,P.left_end⟩ h₂
    refine Or.inl ⟨h,by omega,fun j hj => ?_⟩
    exact (Finset.disjoint_left.mp P.disjoint)
      (h.symm ▸ Finset.mem_singleton.mpr (congrArg T (hOnly j (P.right_subset G hj)))) hj
  · have h := one (P.right_subset G) ⟨_,P.right_end⟩ (by omega)
    refine Or.inr ⟨h,by omega,fun j hj => ?_⟩
    exact (Finset.disjoint_left.mp P.disjoint) hj
      (h.symm ▸ Finset.mem_singleton.mpr (congrArg T (hOnly j (P.left_subset G hj))))

end Flow8.SignedGraph

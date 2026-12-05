import Flow8.DevosSeed.LLZThreeArmLocal

/-! Exact degree and terminal labels in the local fibre of a cubic
last-pair vertex. Retained incidences are counted individually, including
actual edge identifiers and their incidence bits. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
set_option linter.unusedSectionVars false

variable {V E W : Type*} [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem fiberGraph_degree_eq_subgraphDegree
    {A R : Finset E} {owner : V → W} (h : G.SupportContraction A owner R) (x : W)
    (u : OwnerFiber owner x) :
    (G.fiberGraph h x).degree u = G.subgraphDegree (G.fiberEdges h x) u.val := by
  classical
  unfold degree subgraphDegree
  simp only [Finset.product_eq_sprod]
  apply Finset.card_bij (fun a _ => (a.1.val,a.2))
  · intro a ha
    obtain ⟨_, ha⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.1.property, Finset.mem_univ _⟩,
      congrArg Subtype.val ha⟩
  · intro a _ b _ he
    have hf := congrArg (fun a : E × Bool => a.1) he
    have hs := congrArg (fun a : E × Bool => a.2) he
    exact Prod.ext (Subtype.ext hf) hs
  · rintro ⟨e,b⟩ h
    obtain ⟨he,h₁⟩ := Finset.mem_filter.mp h
    exact ⟨(⟨e,(Finset.mem_product.mp he).1⟩,b),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext h₁⟩,rfl⟩

/-- A fibre vertex's original degree is the sum of its local degree and
the concrete retained incidences at that same original vertex. -/
theorem subgraphDegree_eq_fiberGraph_add_retained
    {A R : Finset E} {owner : V → W} (h : G.SupportContraction A owner R) (x : W)
    (u : OwnerFiber owner x) :
    G.subgraphDegree A u.val =
      (G.fiberGraph h x).degree u + G.subgraphDegree R u.val := by
  classical
  let B := G.fiberEdges h x
  have hDis : Disjoint B R := Finset.disjoint_left.mpr fun e he =>
    ((G.mem_fiberEdges h x e).mp he).2.1
  rw [G.fiberGraph_degree_eq_subgraphDegree,← G.subgraphDegree_union hDis]
  unfold subgraphDegree
  apply congrArg Finset.card
  ext ⟨e,b⟩
  simp only [Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true,Finset.mem_union]
  constructor
  · rintro ⟨he, hb⟩
    refine ⟨?_,hb⟩
    by_cases hR : e ∈ R
    · exact Or.inr hR
    · have hU : owner (G.vertex e b) = x :=
        (congrArg owner hb).trans u.property
      have hF : owner (G.vertex e false) = x := by
        cases b
        · exact hU
        · exact (h.deletedInternal e he hR).trans hU
      exact Or.inl ((G.mem_fiberEdges h x e).mpr ⟨he,hR,hF⟩)
  · rintro ⟨hB | hR,hv⟩
    · exact ⟨((G.mem_fiberEdges h x e).mp hB).1,hv⟩
    · exact ⟨h.retained_subset hR,hv⟩

/-- Two different concrete incidences at the same supported vertex give
degree at least two. -/
theorem two_le_subgraphDegree_of_incidence_ne {A : Finset E} {x : V} {e f : E}
    {b c : Bool} (he : e ∈ A) (hf : f ∈ A)
    (h₁ : G.vertex e b = x) (h₂ : G.vertex f c = x) (hd : (e,b) ≠ (f,c)) :
    2 ≤ G.subgraphDegree A x := by
  classical
  have h : 1 < ((A.product (Finset.univ : Finset Bool)).filter
      (fun a : Incidence E => G.atVertex a = x)).card := Finset.one_lt_card.mpr ⟨(e,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩,h₁⟩,
      (f,c),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,Finset.mem_univ _⟩,h₂⟩,hd⟩
  exact h

end Flow8.SignedGraph

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T}

namespace PartialPairMinor.LastExteriorArms

variable {d : Bool} (D : M.LastExteriorArms d)

abbrev originalMark (_D : M.LastExteriorArms d) := T (Fin.last m,d)
abbrev oldOwner (D : M.LastExteriorArms d) := M.owner D.originalMark
noncomputable abbrev localGraph (D : M.LastExteriorArms d) := G.fiberGraph M.contraction D.oldOwner

/-- The three old incidences at the cubic vertex are exhausted by the
three concrete exterior arms. -/
theorem incidence_exhaustion (h₃ : M.H.degree D.oldOwner = 3) :
    (Finset.univ.filter (fun a : Incidence (↥M.retained) => M.H.atVertex a = D.oldOwner)) =
      {(D.toMate.edge,D.toMate.bit),(D.toOldFalse.edge,D.toOldFalse.bit),
        (D.toOldTrue.edge,D.toOldTrue.bit)} := by
  classical
  have hw₁ := D.toMate.edge_ne_of_disjoint_tails D.toOldFalse D.mate_false_disjoint
  have hw₂ := D.toMate.edge_ne_of_disjoint_tails D.toOldTrue D.mate_true_disjoint
  have hw₃ := D.toOldFalse.edge_ne_of_disjoint_tails D.toOldTrue D.false_true_disjoint
  have ne₁ : (D.toMate.edge,D.toMate.bit) ≠ (D.toOldFalse.edge,D.toOldFalse.bit) :=
    fun h => hw₁ (congrArg Prod.fst h)
  have ne₂ : (D.toMate.edge,D.toMate.bit) ≠ (D.toOldTrue.edge,D.toOldTrue.bit) :=
    fun h => hw₂ (congrArg Prod.fst h)
  have ne₃ : (D.toOldFalse.edge,D.toOldFalse.bit) ≠ (D.toOldTrue.edge,D.toOldTrue.bit) :=
    fun h => hw₃ (congrArg Prod.fst h)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.toMate.starts⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.toOldFalse.starts⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.toOldTrue.starts⟩
  · change M.H.degree D.oldOwner ≤ _
    rw [h₃]
    simp [Finset.card_insert_of_notMem,ne₁,ne₂,ne₃]

theorem retained_degree_zero_of_not_port (h₃ : M.H.degree D.oldOwner = 3)
    (u : OwnerFiber M.owner D.oldOwner)
    (hnm : u.val ≠ D.toMate.port) (hnf : u.val ≠ D.toOldFalse.port)
    (hnt : u.val ≠ D.toOldTrue.port) :
    G.subgraphDegree M.retained u.val = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro ⟨e,b⟩ he hb
  have hR := (Finset.mem_product.mp he).1
  let a : Incidence (↥M.retained) := (⟨e,hR⟩,b)
  have hA : M.H.atVertex a = D.oldOwner := (congrArg M.owner hb).trans u.property
  have hMem : a ∈ Finset.univ.filter (fun a : Incidence (↥M.retained) => M.H.atVertex a = D.oldOwner) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,hA⟩
  rw [D.incidence_exhaustion h₃] at hMem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMem
  have hSame (p : ↥M.retained) (c : Bool) (h : a = (p,c)) : G.vertex p.val c = u.val :=
    (congrArg (fun b : Incidence (↥M.retained) => G.vertex b.1.val b.2) h).symm.trans hb
  rcases hMem with h | h | h
  · exact hnm (hSame _ _ h).symm
  · exact hnf (hSame _ _ h).symm
  · exact hnt (hSame _ _ h).symm

private theorem port_degree_pos {z : V}
    (a : FiberArm G (R := M.retained) M.owner D.oldOwner z) :
    0 < G.subgraphDegree M.retained a.port := G.subgraphDegree_pos_of_endpoint a.edge.property a.bit

private theorem ports_ne_of_min_degree
    (hMin : ∀ u, 2 ≤ D.localGraph.degree u) (hSub : ∀ v, G.subgraphDegree A v ≤ 3)
    {i j : V} (a : FiberArm G (R := M.retained) M.owner D.oldOwner i)
    (b : FiberArm G (R := M.retained) M.owner D.oldOwner j)
    (hNe : a.edge ≠ b.edge) : a.port ≠ b.port := by
  intro he
  let u : OwnerFiber M.owner D.oldOwner := ⟨a.port,a.starts⟩
  have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
    G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner u
  have hA := hSub u.val
  have hLow := hMin u
  have hTwo : 2 ≤ G.subgraphDegree M.retained u.val :=
    G.two_le_subgraphDegree_of_incidence_ne a.edge.property b.edge.property rfl he.symm
      (fun h => hNe (Subtype.ext (congrArg Prod.fst h)))
  omega

private theorem mark_ne_port_of_min_degree
    (hMin : ∀ u, 2 ≤ D.localGraph.degree u) (hMark : G.subgraphDegree A D.originalMark = 2)
    {i : V} (a : FiberArm G (R := M.retained) M.owner D.oldOwner i) :
    D.originalMark ≠ a.port := by
  intro he
  let u : OwnerFiber M.owner D.oldOwner := ⟨a.port,a.starts⟩
  have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
    G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner u
  have hLow := hMin u
  have hPos := D.port_degree_pos a
  have hA : G.subgraphDegree A u.val = 2 := by
    change G.subgraphDegree A a.port = 2
    rw [← he]
    exact hMark
  change 0 < G.subgraphDegree M.retained u.val at hPos
  omega

/-- In a local part of minimum degree two, the original terminal and
the three distinct old incidence ports are four distinct vertices. -/
theorem localPair_injective_of_min_degree (hMin : ∀ u, 2 ≤ D.localGraph.degree u)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3) (hMark : G.subgraphDegree A D.originalMark = 2) :
    Function.Injective D.localPairTerminals := by
  have h01 := D.mark_ne_port_of_min_degree hMin hMark D.toMate
  have h02 := D.mark_ne_port_of_min_degree hMin hMark D.toOldFalse
  have h03 := D.mark_ne_port_of_min_degree hMin hMark D.toOldTrue
  have h12 := D.ports_ne_of_min_degree hMin hSub D.toMate D.toOldFalse
    (D.toMate.edge_ne_of_disjoint_tails D.toOldFalse D.mate_false_disjoint)
  have h13 := D.ports_ne_of_min_degree hMin hSub D.toMate D.toOldTrue
    (D.toMate.edge_ne_of_disjoint_tails D.toOldTrue D.mate_true_disjoint)
  have h23 := D.ports_ne_of_min_degree hMin hSub D.toOldFalse D.toOldTrue
    (D.toOldFalse.edge_ne_of_disjoint_tails D.toOldTrue D.false_true_disjoint)
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> try rfl
  all_goals simp only [localPairTerminals_zero_false,localPairTerminals_zero_true,
    localPairTerminals_one_false,localPairTerminals_one_true] at hh
  all_goals first
    | exact (h01 hh).elim | exact (h01 hh.symm).elim
    | exact (h02 hh).elim | exact (h02 hh.symm).elim
    | exact (h03 hh).elim | exact (h03 hh.symm).elim
    | exact (h12 hh).elim | exact (h12 hh.symm).elim
    | exact (h13 hh).elim | exact (h13 hh.symm).elim
    | exact (h23 hh).elim | exact (h23 hh.symm).elim

theorem localPair_degree_two_of_min_degree (hMin : ∀ u, 2 ≤ D.localGraph.degree u)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3) (hMark : G.subgraphDegree A D.originalMark = 2) :
    ∀ i, D.localGraph.degree (D.localPairTerminals i) = 2 := by
  have mark : D.localGraph.degree (⟨D.originalMark,rfl⟩ : OwnerFiber M.owner D.oldOwner) = 2 := by
    let u : OwnerFiber M.owner D.oldOwner := ⟨D.originalMark,rfl⟩
    have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
      G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner u
    have hLow := hMin u
    change G.subgraphDegree A u.val = 2 at hMark
    change D.localGraph.degree u = 2
    omega
  have port {i : V} (a : FiberArm G (R := M.retained) M.owner D.oldOwner i) :
      D.localGraph.degree (⟨a.port,a.starts⟩ : OwnerFiber M.owner D.oldOwner) = 2 := by
    let u : OwnerFiber M.owner D.oldOwner := ⟨a.port,a.starts⟩
    have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
      G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner u
    have hLow := hMin u
    have hPos := D.port_degree_pos a
    have hA := hSub u.val
    change 0 < G.subgraphDegree M.retained u.val at hPos
    change D.localGraph.degree u = 2
    omega
  rintro ⟨i,b⟩
  fin_cases i <;> cases b
  · exact mark
  · exact port D.toMate
  · exact port D.toOldFalse
  · exact port D.toOldTrue

theorem localOther_degree_three (h₃ : M.H.degree D.oldOwner = 3)
    (hAmbient : ∀ v, (∀ j, T j ≠ v) → G.subgraphDegree A v = 3)
    (hInj : Function.Injective (M.owner ∘ T)) (u : OwnerFiber M.owner D.oldOwner)
    (hu : ∀ i, D.localPairTerminals i ≠ u) :
    D.localGraph.degree u = 3 := by
  have hMark : D.originalMark ≠ u.val := fun e => hu (0,false) (Subtype.ext e)
  have hA : G.subgraphDegree A u.val = 3 := by
    apply hAmbient
    intro j hj
    have hEq : j = (Fin.last m,d) := hInj ((congrArg M.owner hj).trans u.property)
    exact hMark ((congrArg T hEq.symm).trans hj)
  have hZero := D.retained_degree_zero_of_not_port h₃ u
    (fun e => hu (0,true) (Subtype.ext e.symm))
    (fun e => hu (1,false) (Subtype.ext e.symm))
    (fun e => hu (1,true) (Subtype.ext e.symm))
  have h : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
    G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner u
  omega

end PartialPairMinor.LastExteriorArms
end Flow8.DevosSeed.LinkageObstruction

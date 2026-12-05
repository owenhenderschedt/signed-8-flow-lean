import Flow8.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union

/-! Inclusion-minimal one- and two-edge cuts and the maximal disjoint
cut-piece family used in the global construction. All cut counts are on
original edges, not on the simple graph used to express connectivity. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- An induced graph used only for reachability and connected components.
Parallel edges in the original graph still remain distinct in `boundary`. -/
def induced (S : Finset V) : SimpleGraph ↥(↑S : Set V) :=
  G.underlying.induce (↑S : Set V)

/-- The nonempty proper shores whose boundary has one or two edges. -/
def SmallShore (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
  ((G.boundary S).card = 1 ∨ (G.boundary S).card = 2)

/-- Cut-pieces are inclusion-minimal small shores. -/
def CutPiece (S : Finset V) : Prop :=
  G.SmallShore S ∧ ∀ T : Finset V, T ⊂ S → ¬ G.SmallShore T

theorem boundary_card_pos_of_connected (hconn : G.underlying.Connected)
    {S : Finset V} (hS : S.Nonempty) (hproper : S ≠ Finset.univ) :
    0 < (G.boundary S).card := by
  classical
  by_contra hzero
  have hempty : G.boundary S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hclosed : ∀ ⦃u v : V⦄, G.underlying.Adj u v → u ∈ S → v ∈ S := by
    rintro u v ⟨_, e, h, hu, hv⟩ hmem
    have hn : e ∉ G.boundary S := by simp [hempty]
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hn
    cases h <;> simp_all
  have hwalk : ∀ {u v : V}, G.underlying.Walk u v → u ∈ S → v ∈ S := by
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hclosed h hu)
  obtain ⟨u, hu⟩ := hS
  apply hproper
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn.preconnected u v
  exact hwalk p hu

theorem exists_cutPiece_subset {S : Finset V} (hS : G.SmallShore S) :
    ∃ T ⊆ S, G.CutPiece T := by
  classical
  let candidates : Set (Finset V) := {T | T ⊆ S ∧ G.SmallShore T}
  obtain ⟨T, hT⟩ := candidates.toFinite.exists_minimal
    (show candidates.Nonempty from ⟨S, Finset.Subset.refl S, hS⟩)
  have hmem : T ⊆ S ∧ G.SmallShore T := hT.prop
  refine ⟨T, hmem.1, hmem.2, ?_⟩
  intro U hUT hU
  apply hT.not_lt (show U ∈ candidates from ⟨hUT.le.trans hmem.1, hU⟩)
  exact hUT

/-- A component of an induced graph, viewed as a finset of original vertices. -/
noncomputable def componentPart (S : Finset V) (C : (G.induced S).ConnectedComponent) :
    Finset V := by
  classical
  exact S.filter fun v => ∃ hv : v ∈ S, (⟨v, hv⟩ : ↥(↑S : Set V)) ∈ C

omit [Fintype V] [Fintype E] in
theorem mem_componentPart {S : Finset V} {C : (G.induced S).ConnectedComponent}
    {v : V} : v ∈ G.componentPart S C ↔ ∃ hv : v ∈ S, (⟨v, hv⟩ : ↥(↑S : Set V)) ∈ C := by
  classical
  rw [componentPart, Finset.mem_filter]
  exact ⟨And.right, fun ⟨h, hc⟩ => ⟨h, ⟨h, hc⟩⟩⟩

omit [Fintype V] [Fintype E] in
theorem componentPart_subset (S : Finset V) (C : (G.induced S).ConnectedComponent) :
    G.componentPart S C ⊆ S :=
  fun ⦃_⦄ hv => ((G.mem_componentPart.mp hv)).choose

omit [Fintype V] [Fintype E] in
theorem componentPart_nonempty (S : Finset V) (C : (G.induced S).ConnectedComponent) :
    (G.componentPart S C).Nonempty := by
  obtain ⟨u, hu⟩ := C.nonempty_supp
  exact ⟨u.val, G.mem_componentPart.mpr ⟨u.property, hu⟩⟩

omit [Fintype V] [Fintype E] in
theorem componentPart_connected (S : Finset V) (C : (G.induced S).ConnectedComponent) :
    (G.induced (G.componentPart S C)).Connected := by
  let map : C.toSimpleGraph →g G.induced (G.componentPart S C) :=
    { toFun := fun u => ⟨u.val.val, G.mem_componentPart.mpr ⟨u.val.property, u.property⟩⟩
      map_rel' := id }
  apply C.connected_toSimpleGraph.map map
  intro v
  obtain ⟨hv, hc⟩ := G.mem_componentPart.mp v.property
  exact ⟨⟨⟨v.val, hv⟩, hc⟩, Subtype.ext rfl⟩

omit [Fintype V] [Fintype E] in
theorem componentPart_cover {S : Finset V} {v : V} (hv : v ∈ S) :
    ∃ C : (G.induced S).ConnectedComponent, v ∈ G.componentPart S C :=
  ⟨(G.induced S).connectedComponentMk ⟨v, hv⟩, G.mem_componentPart.mpr ⟨hv, rfl⟩⟩

omit [Fintype V] [Fintype E] in
theorem componentPart_disjoint {S : Finset V} {C D : (G.induced S).ConnectedComponent}
    (hCD : C ≠ D) : Disjoint (G.componentPart S C) (G.componentPart S D) := by
  apply Finset.disjoint_left.mpr
  intro v hC hD
  obtain ⟨hv, hC'⟩ := G.mem_componentPart.mp hC
  obtain ⟨_, hD'⟩ := G.mem_componentPart.mp hD
  exact hCD (hC'.symm.trans hD')

omit [Fintype V] [Fintype E] in
theorem componentPart_closed {S : Finset V} {C : (G.induced S).ConnectedComponent}
    {u v : V} (hu : u ∈ G.componentPart S C) (hv : v ∈ S)
    (hadj : G.underlying.Adj u v) : v ∈ G.componentPart S C := by
  obtain ⟨huS, huC⟩ := G.mem_componentPart.mp hu
  have hadj' : (G.induced S).Adj ⟨u, huS⟩ ⟨v, hv⟩ := hadj
  exact G.mem_componentPart.mpr ⟨hv, C.mem_supp_of_adj_mem_supp huC hadj'⟩

omit [Fintype V] in
theorem boundary_componentPart_subset (S : Finset V)
    (C : (G.induced S).ConnectedComponent) :
    G.boundary (G.componentPart S C) ⊆ G.boundary S := by
  classical
  intro e he
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  intro h
  have hne : G.vertex e false ≠ G.vertex e true := by
    intro heq
    exact he (by rw [heq])
  have hadj : G.underlying.Adj (G.vertex e false) (G.vertex e true) :=
    ⟨hne, e, false, rfl, rfl⟩
  apply he
  apply propext
  constructor
  · intro hfalse
    have hin : G.vertex e true ∈ S := h.mp (G.componentPart_subset S C hfalse)
    exact G.componentPart_closed hfalse hin hadj
  · intro htrue
    have hin : G.vertex e false ∈ S := h.mpr (G.componentPart_subset S C htrue)
    exact G.componentPart_closed htrue hin hadj.symm

theorem CutPiece.connected {S : Finset V} (hs : G.CutPiece S)
    (hconn : G.underlying.Connected) : (G.induced S).Connected := by
  obtain ⟨u, hu⟩ := hs.1.1
  obtain ⟨C, hC⟩ := G.componentPart_cover hu
  have hsubset := G.componentPart_subset S C
  have heq : G.componentPart S C = S := by
    by_contra hne
    have hstrict : G.componentPart S C ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩
    have hn : (G.componentPart S C).Nonempty := ⟨u, hC⟩
    have hp : G.componentPart S C ≠ Finset.univ := by
      intro he
      apply hs.1.2.1
      ext v
      simp only [Finset.mem_univ, iff_true]
      exact hsubset (by simp [he])
    have hpos := G.boundary_card_pos_of_connected hconn hn hp
    have hle := Finset.card_le_card (G.boundary_componentPart_subset S C)
    have h12 := hs.1.2.2
    exact hs.2 _ hstrict ⟨hn, hp, by omega⟩
  rw [← heq]
  exact G.componentPart_connected S C

/-- A family of pairwise disjoint cut-pieces. -/
def IsCutPieceFamily (P : Finset (Finset V)) : Prop :=
  (∀ S ∈ P, G.CutPiece S) ∧
  ∀ ⦃S T⦄, S ∈ P → T ∈ P → S ≠ T → Disjoint S T

/-- A disjoint family is maximal precisely when no new cut-piece is
disjoint from its union. This stronger-looking condition also excludes an
existing piece since cut-pieces are nonempty. -/
def MaximalCutPieceFamily (P : Finset (Finset V)) : Prop :=
  G.IsCutPieceFamily P ∧ ∀ S, G.CutPiece S → ¬ Disjoint S (P.biUnion id)

theorem exists_maximal_cutPieceFamily_superset {P₀ : Finset (Finset V)}
    (h₀ : G.IsCutPieceFamily P₀) : ∃ P ⊇ P₀, G.MaximalCutPieceFamily P := by
  classical
  let families : Set (Finset (Finset V)) := {P | P₀ ⊆ P ∧ G.IsCutPieceFamily P}
  obtain ⟨P, hP⟩ := families.toFinite.exists_maximal
    (show families.Nonempty from ⟨P₀, Finset.Subset.refl P₀, h₀⟩)
  obtain ⟨hle, hfamily⟩ : P₀ ⊆ P ∧ G.IsCutPieceFamily P := hP.prop
  refine ⟨P, hle, hfamily, ?_⟩
  intro S hS hd
  have hdisj : ∀ T ∈ P, Disjoint S T := by
    intro T hT
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    exact Finset.disjoint_left.mp hd hvS
      (Finset.mem_biUnion.mpr ⟨T, hT, hvT⟩)
  have hSn : S ∉ P := by
    intro hin
    obtain ⟨v, hv⟩ := hS.1.1
    exact Finset.disjoint_left.mp (hdisj S hin) hv hv
  have hins : G.IsCutPieceFamily (insert S P) := by
    constructor
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hTp
      · exact hS
      · exact hfamily.1 T hTp
    · intro T U hT hU hne
      rcases Finset.mem_insert.mp hT with rfl | hTp <;>
        rcases Finset.mem_insert.mp hU with rfl | hUp
      · exact (hne rfl).elim
      · exact hdisj U hUp
      · exact (hdisj T hTp).symm
      · exact hfamily.2 hTp hUp hne
  have hins' : insert S P ∈ families :=
    ⟨hle.trans (Finset.subset_insert S P), hins⟩
  have hlt : P < insert S P := Finset.ssubset_iff_of_subset (Finset.subset_insert S P) |>.mpr
    ⟨S, Finset.mem_insert_self S P, hSn⟩
  exact hP.not_gt hins' hlt

theorem exists_nonempty_maximal_cutPieceFamily {S : Finset V} (hs : G.SmallShore S) :
    ∃ P, P.Nonempty ∧ G.MaximalCutPieceFamily P := by
  classical
  obtain ⟨T, _, hT⟩ := G.exists_cutPiece_subset hs
  have hf : G.IsCutPieceFamily {T} := by
    constructor
    · simpa
    · intro X Y hX hY hne
      simp only [Finset.mem_singleton] at hX hY
      exact (hne (hX.trans hY.symm)).elim
  obtain ⟨P, hsub, hP⟩ := G.exists_maximal_cutPieceFamily_superset hf
  exact ⟨P, ⟨T, hsub (Finset.mem_singleton_self T)⟩, hP⟩

/-- Vertices not covered by any selected cut-piece. -/
def remainder (P : Finset (Finset V)) : Finset V :=
  Finset.univ \ P.biUnion id

theorem remaining_boundary_ge_three {P : Finset (Finset V)}
    (hP : G.MaximalCutPieceFamily P) (hPn : P.Nonempty)
    (hconn : G.underlying.Connected) {S : Finset V}
    (hSn : S.Nonempty) (hS : S ⊆ remainder P) :
    3 ≤ (G.boundary S).card := by
  classical
  have hdisj : Disjoint S (P.biUnion id) := Finset.disjoint_left.mpr
    (fun ⦃_⦄ hv => (Finset.mem_sdiff.mp (hS hv)).2)
  have hproper : S ≠ Finset.univ := by
    intro he
    obtain ⟨T, hT⟩ := hPn
    obtain ⟨v, hv⟩ := (hP.1.1 T hT).1.1
    exact Finset.disjoint_left.mp hdisj (by simp [he])
      (Finset.mem_biUnion.mpr ⟨T, hT, hv⟩ : v ∈ P.biUnion id)
  have hpos := G.boundary_card_pos_of_connected hconn hSn hproper
  by_contra hlt
  obtain ⟨T, hTS, hT⟩ := G.exists_cutPiece_subset
    (show G.SmallShore S from ⟨hSn, hproper, by omega⟩)
  exact hP.2 T hT (Finset.disjoint_left.mpr
    (fun ⦃_⦄ hv => Finset.disjoint_left.mp hdisj (hTS hv)))

/-- In particular, every nonempty shore inside a remaining connected
component has at least three boundary edges. -/
theorem remaining_component_boundary_ge_three {P : Finset (Finset V)}
    (hP : G.MaximalCutPieceFamily P) (hPn : P.Nonempty)
    (hconn : G.underlying.Connected) (C : (G.induced (remainder P)).ConnectedComponent)
    {S : Finset V} (hSn : S.Nonempty) (hS : S ⊆ G.componentPart (remainder P) C) :
    3 ≤ (G.boundary S).card :=
  G.remaining_boundary_ge_three hP hPn hconn hSn (hS.trans (G.componentPart_subset _ C))

abbrev PartIndex (P : Finset (Finset V)) :=
  {S // S ∈ P} ⊕ (G.induced (remainder P)).ConnectedComponent

noncomputable def part (P : Finset (Finset V)) : G.PartIndex P → Finset V
  | .inl p => p.val
  | .inr c => G.componentPart (remainder P) c

omit [Fintype E] in
theorem part_cover (P : Finset (Finset V)) (v : V) :
    ∃ i : G.PartIndex P, v ∈ G.part P i := by
  classical
  by_cases h : v ∈ P.biUnion id
  · obtain ⟨S, hS, hv⟩ := Finset.mem_biUnion.mp h
    exact ⟨.inl ⟨S, hS⟩, hv⟩
  · have hr : v ∈ remainder P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨C, hC⟩ := G.componentPart_cover hr
    exact ⟨.inr C, hC⟩

theorem part_connected {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)
    (hc : G.underlying.Connected) (i : G.PartIndex P) :
    (G.induced (G.part P i)).Connected := by
  cases i with
  | inl S => exact CutPiece.connected G (hP.1 S.val S.property) hc
  | inr C => exact G.componentPart_connected _ C

omit [Fintype E] in
theorem cutPiece_componentPart_disjoint {P : Finset (Finset V)} {S : Finset V}
    (hS : S ∈ P) (C : (G.induced (remainder P)).ConnectedComponent) :
    Disjoint S (G.componentPart (remainder P) C) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvS hvC
  have hvR := G.componentPart_subset _ C hvC
  exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩)

theorem part_disjoint {P : Finset (Finset V)} (hp : G.IsCutPieceFamily P)
    {i j : G.PartIndex P} (hij : i ≠ j) :
    Disjoint (G.part P i) (G.part P j) := by
  cases i with
  | inl S =>
    cases j with
    | inl T =>
      exact hp.2 S.property T.property (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
    | inr C => exact G.cutPiece_componentPart_disjoint S.property C
  | inr C =>
    cases j with
    | inl S => exact (G.cutPiece_componentPart_disjoint S.property C).symm
    | inr D => exact G.componentPart_disjoint (fun h => hij (congrArg Sum.inr h))

theorem part_exists_unique {P : Finset (Finset V)} (hp : G.IsCutPieceFamily P) (v : V) :
    ∃! i : G.PartIndex P, v ∈ G.part P i := by
  classical
  obtain ⟨i, hi⟩ := G.part_cover P v
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne
  exact Finset.disjoint_left.mp (G.part_disjoint hp hne) hj hi

omit [Fintype V] [Fintype E] in
/-- Distinct remaining components have no edge between them. -/
theorem nonadjacent_componentParts {S : Finset V} {C D : (G.induced S).ConnectedComponent}
    (hCD : C ≠ D) {u v : V} (hu : u ∈ G.componentPart S C) (hv : v ∈ G.componentPart S D) :
    ¬ G.underlying.Adj u v := by
  intro hadj
  have hvC := G.componentPart_closed hu (G.componentPart_subset S D hv) hadj
  exact Finset.disjoint_left.mp (G.componentPart_disjoint hCD) hvC hv

end Flow8.SignedGraph

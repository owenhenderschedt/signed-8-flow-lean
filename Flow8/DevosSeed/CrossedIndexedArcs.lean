import Flow8.DevosSeed.CircularSpliceCyclic
import Flow8.DevosSeed.CrossedOrdered

/-! Four consecutive closed arcs on a circle meet only in common corners.
Edges are covered by the corresponding four half-open arcs. -/
namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

structure FourRimPositions (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ab : a < b
  bc : b < c
  cd : c < d

namespace FourRimPositions

variable {n : ℕ} (P : FourRimPositions n)

private theorem finFour : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

def index (i : Fin 4) : Fin n :=
  if i.val = 0 then P.a else if i.val = 1 then P.b else if i.val = 2 then P.c else P.d

theorem index_injective : Function.Injective P.index := by
  intro i j h
  by_contra hne
  have p := P.ab
  have q := P.bc
  have r := P.cd
  rcases finFour i with rfl|rfl|rfl|rfl <;> rcases finFour j with rfl|rfl|rfl|rfl <;> first
  | exact hne rfl
  | simp [index,Fin.ext_iff] at h; omega

private theorem edgeCases (i : Fin 4) (j : Fin n) :
    ArcEdgeIndex (P.index i) (P.index (i+1)) j ↔
      if i.val = 0 then P.a ≤ j ∧ j < P.b else if i.val = 1 then P.b ≤ j ∧ j < P.c else
        if i.val = 2 then P.c ≤ j ∧ j < P.d else P.d ≤ j ∨ j < P.a := by
  have hab : P.a.val ≤ P.b.val := P.ab.le
  have hbc : P.b.val ≤ P.c.val := P.bc.le
  have hcd : P.c.val ≤ P.d.val := P.cd.le
  have hda : ¬ P.d.val ≤ P.a.val := not_le.mpr (P.ab.trans (P.bc.trans P.cd))
  rcases finFour i with rfl|rfl|rfl|rfl
  · change ArcEdgeIndex P.a P.b j ↔ P.a ≤ j ∧ j < P.b
    exact Iff.of_eq (if_pos hab)
  · change ArcEdgeIndex P.b P.c j ↔ P.b ≤ j ∧ j < P.c
    exact Iff.of_eq (if_pos hbc)
  · change ArcEdgeIndex P.c P.d j ↔ P.c ≤ j ∧ j < P.d
    exact Iff.of_eq (if_pos hcd)
  · change ArcEdgeIndex P.d P.a j ↔ P.d ≤ j ∨ j < P.a
    exact Iff.of_eq (if_neg hda)

private theorem vertexCases (i : Fin 4) (j : Fin n) :
    ArcVertexIndex (P.index i) (P.index (i+1)) j ↔
      if i.val = 0 then P.a ≤ j ∧ j ≤ P.b else if i.val = 1 then P.b ≤ j ∧ j ≤ P.c else
        if i.val = 2 then P.c ≤ j ∧ j ≤ P.d else P.d ≤ j ∨ j ≤ P.a := by
  have h₁ := P.ab
  have h₂ := P.bc
  have h₃ := P.cd
  simp only [ArcVertexIndex,P.edgeCases]
  rcases finFour i with rfl|rfl|rfl|rfl
  · change ((P.a ≤ j ∧ j < P.b) ∨ j = P.b) ↔ (P.a ≤ j ∧ j ≤ P.b)
    omega
  · change ((P.b ≤ j ∧ j < P.c) ∨ j = P.c) ↔ (P.b ≤ j ∧ j ≤ P.c)
    omega
  · change ((P.c ≤ j ∧ j < P.d) ∨ j = P.d) ↔ (P.c ≤ j ∧ j ≤ P.d)
    omega
  · change ((P.d ≤ j ∨ j < P.a) ∨ j = P.a) ↔ (P.d ≤ j ∨ j ≤ P.a)
    omega

theorem edge_covered (j : Fin n) :
    ∃ i : Fin 4, ArcEdgeIndex (P.index i) (P.index (i+1)) j := by
  by_cases h₁ : j < P.a
  · exact ⟨3,(P.edgeCases 3 j).mpr (Or.inr h₁)⟩
  by_cases h₂ : j < P.b
  · exact ⟨0,(P.edgeCases 0 j).mpr ⟨le_of_not_gt h₁,h₂⟩⟩
  by_cases h₃ : j < P.c
  · exact ⟨1,(P.edgeCases 1 j).mpr ⟨le_of_not_gt h₂,h₃⟩⟩
  by_cases h₄ : j < P.d
  · exact ⟨2,(P.edgeCases 2 j).mpr ⟨le_of_not_gt h₃,h₄⟩⟩
  exact ⟨3,(P.edgeCases 3 j).mpr (Or.inl (le_of_not_gt h₄))⟩

theorem vertex_covered (j : Fin n) :
    ∃ i : Fin 4, ArcVertexIndex (P.index i) (P.index (i+1)) j := by
  obtain ⟨i,hi⟩ := P.edge_covered j
  exact ⟨i,Or.inl hi⟩

theorem indexed_corner_on_arc {i j : Fin 4}
    (h : ArcVertexIndex (P.index i) (P.index (i+1)) (P.index j)) :
    j = i ∨ j = i+1 := by
  have h₁ := P.ab
  have h₂ := P.bc
  have h₃ := P.cd
  rw [P.vertexCases] at h
  rcases finFour i with rfl|rfl|rfl|rfl <;> rcases finFour j with rfl|rfl|rfl|rfl <;> first
  | exact Or.inl rfl
  | exact Or.inr rfl
  | simp [index,Fin.ext_iff] at h; omega

theorem indexed_arc_intersection {i j : Fin 4} (hne : i ≠ j) {a : Fin n}
    (hi : ArcVertexIndex (P.index i) (P.index (i+1)) a)
    (hj : ArcVertexIndex (P.index j) (P.index (j+1)) a) :
    ∃ k : Fin 4, a = P.index k := by
  have h₁ := P.ab
  have h₂ := P.bc
  have h₃ := P.cd
  have hCorners : (a = P.a ∨ a = P.b ∨ a = P.c ∨ a = P.d) →
      ∃ k : Fin 4, a = P.index k := by
    rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  apply hCorners
  rw [P.vertexCases] at hi hj
  rcases finFour i with rfl|rfl|rfl|rfl <;> rcases finFour j with rfl|rfl|rfl|rfl <;> first
  | exact (hne rfl).elim
  | simp [Fin.ext_iff] at hi hj; omega

theorem index_between :
    InOpenCyclicArc (P.index 3) (P.index 1) (P.index 0) := by
  change InOpenCyclicArc P.d P.b P.a
  rw [InOpenCyclicArc,if_neg (not_lt_of_ge (P.bc.trans P.cd).le)]
  exact Or.inr P.ab

theorem index_opposite :
    ¬ InOpenCyclicArc (P.index 3) (P.index 1) (P.index 2) := by
  change ¬ InOpenCyclicArc P.d P.b P.c
  rw [InOpenCyclicArc,if_neg (not_lt_of_ge (P.bc.trans P.cd).le)]
  exact fun h => h.elim (not_lt_of_ge P.cd.le) (not_lt_of_ge P.bc.le)

end FourRimPositions

namespace CircularFrame

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Flow8.SignedGraph V E} (C : CircularFrame G)

structure FourArcs (P : FourRimPositions C.n) where
  path : ∀ i : Fin 4, G.ActualWalk (C.v (P.index i)) (C.v (P.index (i+1)))
  simple : ∀ i, (path i).vertices.Nodup
  edge_exact : ∀ i e, e ∈ (path i).edges ↔
    ∃ j, ArcEdgeIndex (P.index i) (P.index (i+1)) j ∧ C.e j = e
  vertex_exact : ∀ i v, v ∈ (path i).vertices ↔
    ∃ j, ArcVertexIndex (P.index i) (P.index (i+1)) j ∧ C.v j = v

theorem exists_fourArcs (P : FourRimPositions C.n) : Nonempty (C.FourArcs P) := by
  classical
  have h (i : Fin 4) := exists_circular_simple_arc G C.v C.e C.inj_v C.inj_e C.step
    (P.index i) (P.index (i+1))
  choose p hp _ he hv using h
  exact ⟨⟨p,hp,he,hv⟩⟩

namespace FourArcs

variable {C} {P : FourRimPositions C.n} (F : C.FourArcs P)

theorem vertex_covered (v : V) : v ∈ C.vertexSupport ↔ ∃ i, v ∈ (F.path i).vertices := by
  simp only [vertexSupport,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := P.vertex_covered j
    exact ⟨i,(F.vertex_exact i _).mpr ⟨j,hi,rfl⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,h⟩ := (F.vertex_exact i _).mp hi
    exact ⟨j,h⟩

theorem edge_covered (e : E) : e ∈ C.edgeSupport ↔ ∃ i, e ∈ (F.path i).edges := by
  simp only [edgeSupport,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := P.edge_covered j
    exact ⟨i,(F.edge_exact i _).mpr ⟨j,hi,rfl⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,h⟩ := (F.edge_exact i _).mp hi
    exact ⟨j,h⟩

theorem corner_on_arc (i j : Fin 4) (hj : C.v (P.index j) ∈ (F.path i).vertices) :
    j = i ∨ j = i+1 := by
  obtain ⟨k,h,hk⟩ := (F.vertex_exact i _).mp hj
  exact P.indexed_corner_on_arc ((C.inj_v hk) ▸ h)

theorem arc_intersection_at_corner {i j : Fin 4} (hne : i ≠ j) (v : V)
    (hi : v ∈ (F.path i).vertices) (hj : v ∈ (F.path j).vertices) :
    ∃ k, v = C.v (P.index k) := by
  obtain ⟨a,ha,hav⟩ := (F.vertex_exact i _).mp hi
  obtain ⟨b,hb,hbv⟩ := (F.vertex_exact j _).mp hj
  have hEq := C.inj_v (hav.trans hbv.symm)
  obtain ⟨k,hk⟩ := P.indexed_arc_intersection hne ha (hEq.symm ▸ hb)
  exact ⟨k,hav.symm.trans (congrArg C.v hk)⟩

end FourArcs
end CircularFrame
end Flow8.DevosSeed.LinkageObstruction

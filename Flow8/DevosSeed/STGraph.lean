import Flow8.DevosSeed.ConcretePath
import GraphMinor.GM11.Walks

/-! Concrete bridge between Flow8 edge IDs and the abstract graphs in the
Graph Minor library. Both endpoint orientations are retained. -/

namespace Flow8.SignedGraph

open Set GraphMinor Graph GraphMinor.Surface

variable {V E : Type*} (G : SignedGraph V E)

/-- The unsigned graph of a support, keeping every original edge ID. -/
def graphMinorOn (A : Finset E) : Graph V E where
  vertexSet := Set.univ
  edgeSet := (↑A : Set E)
  IsLink e x y := e ∈ A ∧ ∃ b : Bool, G.vertex e b = x ∧ G.vertex e (!b) = y
  isLink_symm _ _ := by
    constructor <;> rintro _ _ ⟨he,b,hx,hy⟩ <;>
      exact ⟨he,!b,hy,by simpa using hx⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h₁ h₂ := by
    obtain ⟨_,b,hx,hy⟩ := h₁
    obtain ⟨_,c,hz,hw⟩ := h₂
    cases b <;> cases c <;> simp_all
  edge_mem_iff_exists_isLink e := by
    constructor
    · intro he
      exact ⟨G.vertex e false,G.vertex e true,he,false,rfl,rfl⟩
    · rintro ⟨_,_,he,_,_,_⟩
      exact he
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] theorem graphMinorOn_vertexSet (A : Finset E) : (G.graphMinorOn A).vertexSet = Set.univ := rfl

@[simp] theorem graphMinorOn_edgeSet (A : Finset E) : (G.graphMinorOn A).edgeSet = (↑A : Set E) := rfl

@[simp] theorem graphMinorOn_isLink {A : Finset E} {e : E} {u v : V} :
    (G.graphMinorOn A).IsLink e u v ↔ e ∈ A ∧ ∃ b : Bool, G.vertex e b = u ∧ G.vertex e (!b) = v := Iff.rfl

theorem graphMinorOn_noLoop {A : Finset E}
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) (e : E) (v : V) :
    ¬ (G.graphMinorOn A).IsLoopAt e v := by
  rintro ⟨he,b,hb,hc⟩
  cases b
  · exact hLoop e he (hb.trans hc.symm)
  · exact hLoop e he (hc.trans hb.symm)

/-- The graph library's paths lift with identical vertex and edge lists. -/
theorem graphMinorOn_actualWalk {A : Finset E} {P : Graph V E} (hPG : P ≤ G.graphMinorOn A)
    {u v : V} (w : GraphWalk P u v) :
    ∃ p : G.ActualWalk u v, p.edges = w.edges ∧ p.vertices = w.support := by
  open Flow8.Remaining.Data.Walk in
  induction w with
  | nil _ => exact ⟨.nil _,rfl,rfl⟩
  | @cons u x v e hl w ih =>
    obtain ⟨p,hpe,hpv⟩ := ih
    obtain ⟨_,b,hu,hx⟩ := G.graphMinorOn_isLink.mp (hl.mono hPG)
    let q : G.ActualWalk u v := ((cons e b (p.cast hx.symm rfl)).cast hu rfl)
    refine ⟨q,?_,?_⟩
    · simp [q,edges,hpe,GraphWalk.edges]
    · simp [q,vertices,hpv,hu,GraphWalk.support]

end Flow8.SignedGraph

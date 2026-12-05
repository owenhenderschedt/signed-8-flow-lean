import Flow8.ActualPaths
import Flow8.DevosSeed.SeedExtraction
import Flow8.DevosSeed.SubgraphBalance

/-! Paths in the auxiliary simple graph can be lifted, retaining the
actual edges, vertex list and degree counts in the signed multigraph. -/

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

def vertices {u v : V} : Walk ends u v → List V
  | .nil x => [x]
  | .cons e i t => ends e i :: t.vertices

@[simp] theorem vertices_cast {u v u' v' : V} (w : Walk ends u v)
    (hu : u = u') (hv : v = v') : (w.cast hu hv).vertices = w.vertices := by
  subst u'; subst v'; rfl

@[simp] theorem start_mem_vertices {u v : V} (w : Walk ends u v) : u ∈ w.vertices := by
  cases w <;> simp [vertices]

@[simp] theorem end_mem_vertices {u v : V} (w : Walk ends u v) : v ∈ w.vertices := by
  induction w with
  | nil => simp [vertices]
  | cons e i t ih => simp [vertices,ih]

theorem end_mem_vertices_of_edge {u v : V} (w : Walk ends u v)
    {e : E} (he : e ∈ w.edges) (i : Bool) : ends e i ∈ w.vertices := by
  induction w with
  | nil => simp [edges] at he
  | cons e' b t ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · have hi : i = b ∨ i = !b := by cases i <;> cases b <;> simp
      rcases hi with rfl | rfl
      · simp [vertices]
      · exact List.mem_cons_of_mem _ t.start_mem_vertices
    · exact List.mem_cons_of_mem _ (ih ht)

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

variable {V E : Type*} (G : SignedGraph V E)

/-- Lift a walk over the underlying simple graph of the selected edges. -/
theorem exists_lift_supported_walk (A : Finset E) {u v : V}
    (w : (G.underlyingOn (↑A : Set E)).Walk u v) :
    ∃ p : G.ActualWalk u v, p.vertices = w.support ∧
      p.edges.map G.unorderedEnds = w.edges ∧ ∀ e ∈ p.edges, e ∈ A := by
  induction w with
  | nil => exact ⟨.nil _, rfl, rfl, fun e he => (List.not_mem_nil he).elim⟩
  | @cons u v z ha w ih =>
    obtain ⟨p, hvtx, hedges, hmem⟩ := ih
    obtain ⟨_,e,he,b,hu,hv⟩ := ha
    let q : G.ActualWalk u z :=
      (Remaining.Data.Walk.cons e b (p.cast hv.symm rfl)).cast hu rfl
    have heb : G.unorderedEnds e = s(u,v) := by
      cases b
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hu,hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hv,hu⟩)
    refine ⟨q, ?_, ?_, ?_⟩
    · simp [q,Remaining.Data.Walk.vertices, hu, hvtx]
    · simp [q,Remaining.Data.Walk.edges, heb, hedges]
    · intro f hf
      have hf' : f = e ∨ f ∈ p.edges := by simpa [q,Remaining.Data.Walk.edges] using hf
      rcases hf' with rfl | hp
      · exact he
      · exact hmem _ hp

theorem exists_actual_path_of_reachable (A : Finset E) {u v : V}
    (h : (G.underlyingOn (↑A : Set E)).Reachable u v) :
    ∃ p : G.ActualWalk u v, p.vertices.Nodup ∧ p.edges.Nodup ∧ ∀ e ∈ p.edges, e ∈ A := by
  obtain ⟨w,hw⟩ := h.exists_isPath
  obtain ⟨p,hv,he,hs⟩ := G.exists_lift_supported_walk A w
  refine ⟨p, hv ▸ hw.support_nodup, ?_, hs⟩
  apply List.Nodup.of_map G.unorderedEnds
  rw [he]
  exact hw.isTrail.edges_nodup

variable [DecidableEq V]

theorem single_subgraphDegree (e : E) (v : V) :
    G.subgraphDegree {e} v = (if G.vertex e false = v then 1 else 0) +
      (if G.vertex e true = v then 1 else 0) := by
  classical
  simp only [subgraphDegree, Finset.card_filter, Finset.product_eq_sprod,
    Finset.sum_product, Finset.sum_singleton, Fintype.sum_bool]
  exact add_comm _ _

/-- An ordinary path has degree two at its interior vertices, one at its
ends, and zero off the path. The formula also covers a zero-edge path. -/
theorem actual_path_degree [DecidableEq E] {u v : V} (w : G.ActualWalk u v)
    (hv : w.vertices.Nodup) (he : w.edges.Nodup) (x : V) :
    G.subgraphDegree w.edges.toFinset x + (if u = x then 1 else 0) + (if v = x then 1 else 0) =
      2 * (if x ∈ w.vertices then 1 else 0) := by
  induction w with
  | nil u =>
    by_cases h : u = x
    · simp [Remaining.Data.Walk.edges, Remaining.Data.Walk.vertices, subgraphDegree, h]
    · simp [Remaining.Data.Walk.edges, Remaining.Data.Walk.vertices, subgraphDegree, h, Ne.symm h]
  | @cons e b v' t ih =>
    have hn := List.nodup_cons.mp hv
    have hne := List.nodup_cons.mp he
    have hd : Disjoint ({e} : Finset E) t.edges.toFinset := by
      simpa using hne.1
    have hD := ih hn.2 hne.2
    rw [show (Remaining.Data.Walk.cons e b t).edges.toFinset = {e} ∪ t.edges.toFinset by
      simp [Remaining.Data.Walk.edges, Finset.singleton_union], G.subgraphDegree_union hd,
      G.single_subgraphDegree]
    have hn₀ : G.vertex e b ∉ t.vertices := hn.1
    by_cases h₀ : G.vertex e b = x <;> by_cases hx : x ∈ t.vertices
    · exact (hn₀ (h₀.symm ▸ hx)).elim
    all_goals
      have hb : x ≠ G.vertex e b ↔ G.vertex e b ≠ x := ne_comm
      simp [Remaining.Data.Walk.vertices, h₀, hx, eq_comm] at hD ⊢
      cases b <;> simp_all <;> omega

/-- A concrete walk gives connectivity to every vertex of the walk even
when restricted to an ambient shore and edge set. -/
theorem actual_walk_reachable_inside {u v : V} (w : G.ActualWalk u v)
    (A : Finset E) (X : Finset V)
    (he : ∀ e ∈ w.edges, e ∈ A) (hv : ∀ x ∈ w.vertices, x ∈ X)
    (x : V) (hx : x ∈ w.vertices) :
    ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)).Reachable
      ⟨u,hv u w.start_mem_vertices⟩ ⟨x,hv x hx⟩ := by
  induction w with
  | nil u =>
    have h : x = u := by simpa [Remaining.Data.Walk.vertices] using hx
    subst x
    exact .refl _
  | @cons e b v' t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact .refl _
    · have hE : e ∈ A := he e (List.mem_cons_self)
      have hr := ih (fun f hf => he f (List.mem_cons_of_mem _ hf))
        (fun y hy => hv y (List.mem_cons_of_mem _ hy)) ht
      apply SimpleGraph.Reachable.trans _ hr
      by_cases hb : G.vertex e b = G.vertex e (!b)
      · have hh : (⟨G.vertex e b, hv _ (List.mem_cons_self)⟩ : (↑X : Set V)) =
            ⟨G.vertex e (!b), hv _ (List.mem_cons_of_mem _ t.start_mem_vertices)⟩ := Subtype.ext hb
        rw [hh]
      · exact (show ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)).Adj
            ⟨G.vertex e b, hv _ (List.mem_cons_self)⟩
            ⟨G.vertex e (!b), hv _ (List.mem_cons_of_mem _ t.start_mem_vertices)⟩ from
          ⟨hb,e,hE,b,rfl,rfl⟩).reachable

end Flow8.SignedGraph

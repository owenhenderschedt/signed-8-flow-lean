import Flow8.DevosSeed.SeriesTraversal

/-! Gluing the selected fibre routes along the cyclic quotient. -/

namespace Flow8.SignedGraph

open SimpleGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)
variable {B F : Finset E} {X : Finset (G.supportComponent B)}

noncomputable def routeCarrier (R : ∀ k : ↥X, G.QuotientRoute B F k) : Finset V := by
  classical
  exact X.attach.biUnion fun k => (R k).walk.vertices.toFinset

noncomputable def routeEdges (R : ∀ k : ↥X, G.QuotientRoute B F k) : Finset E := by
  classical
  exact X.attach.biUnion fun k => (R k).walk.edges.toFinset

@[simp] theorem mem_routeCarrier {R : ∀ k : ↥X, G.QuotientRoute B F k} {v : V} :
    v ∈ G.routeCarrier R ↔ ∃ k : ↥X, v ∈ (R k).walk.vertices := by
  classical
  simp [routeCarrier]

@[simp] theorem mem_routeEdges {R : ∀ k : ↥X, G.QuotientRoute B F k} {e : E} :
    e ∈ G.routeEdges R ↔ ∃ k : ↥X, e ∈ (R k).walk.edges := by
  classical
  simp [routeEdges]

lemma routeEdges_subset (R : ∀ k : ↥X, G.QuotientRoute B F k) : G.routeEdges R ⊆ B :=
  fun _ he => by
    obtain ⟨k,hk⟩ := G.mem_routeEdges.mp he
    exact (R k).kept _ hk

lemma routeEdges_degree (R : ∀ k : ↥X, G.QuotientRoute B F k) (k : ↥X) {v : V}
    (hv : G.supportComponentOf B v = k) :
    G.subgraphDegree (G.routeEdges R) v = G.subgraphDegree (R k).walk.edges.toFinset v := by
  classical
  unfold subgraphDegree
  rw [Finset.product_eq_sprod,Finset.product_eq_sprod]
  congr 1
  ext d
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,G.mem_routeEdges,List.mem_toFinset]
  constructor
  · rintro ⟨⟨j,hj⟩,hd⟩
    have hq := (R j).confined _ ((R j).walk.end_mem_vertices_of_edge hj d.2)
    have eq : j = k := Subtype.ext (hq.symm.trans (show G.supportComponentOf B (G.vertex d.1 d.2) = k by simpa only [show G.vertex d.1 d.2 = v from hd] using hv))
    exact ⟨eq ▸ hj, hd⟩
  · rintro ⟨hd,hv'⟩
    exact ⟨⟨k,hd⟩,hv'⟩

/-- Replacing every contracted fibre by its selected route preserves
circuit structure, without losing any of the series edges. -/
theorem circuitOn_of_routes (R : ∀ k : ↥X, G.QuotientRoute B F k)
    (hQ : (G.supportQuotient B F).CircuitOn Finset.univ X) (hDis : Disjoint B F) :
    G.CircuitOn (G.routeEdges R ∪ F) (G.routeCarrier R) := by
  classical
  let Q := G.supportQuotient B F
  let Y := G.routeCarrier R
  let C := G.routeEdges R ∪ F
  let q := G.supportComponentOf B
  have hnon : Y.Nonempty := by
    obtain ⟨k,hk⟩ := hQ.nonempty
    let j : ↥X := ⟨k,hk⟩
    exact ⟨_,G.mem_routeCarrier.mpr ⟨j,(R j).walk.start_mem_vertices⟩⟩
  have hPort (e : E) (he : e ∈ F) (b : Bool) : G.vertex e b ∈ Y := by
    let f : ↥F := ⟨e,he⟩
    have hs := (Q.mem_edgesInside.mp (hQ.inside (Finset.mem_univ f))).2
    have hk : q (G.vertex e b) ∈ X := by cases b; exact hs.1; exact hs.2
    let j : ↥X := ⟨q (G.vertex e b),hk⟩
    exact G.mem_routeCarrier.mpr ⟨j,(R j).port_mem_vertices (d := (e,b)) (G.mem_quotientPorts.mpr ⟨he,rfl⟩)⟩
  have hEnds (e : E) (he : e ∈ C) (b : Bool) : G.vertex e b ∈ Y := by
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨k,hk⟩ := G.mem_routeEdges.mp h
      exact G.mem_routeCarrier.mpr ⟨k,(R k).walk.end_mem_vertices_of_edge hk b⟩
    · exact hPort e h b
  refine ⟨hnon,fun e he => G.mem_edgesInside.mpr ⟨he,hEnds e he false,hEnds e he true⟩,?_,?_⟩
  · have reach_in_fibre (x y : ↥Y) (hxy : q x.val = q y.val) :
        ((G.underlyingOn (↑C : Set E)).induce (↑Y : Set V)).Reachable x y := by
      obtain ⟨k,hk⟩ := G.mem_routeCarrier.mp x.property
      obtain ⟨j,hj⟩ := G.mem_routeCarrier.mp y.property
      have hkj : k = j := Subtype.ext (((R k).confined _ hk).symm.trans (hxy.trans ((R j).confined _ hj)))
      subst j
      have hE (e : E) (he : e ∈ (R k).walk.edges) : e ∈ C :=
        Finset.mem_union.mpr (Or.inl (G.mem_routeEdges.mpr ⟨k,he⟩))
      have hV (v : V) (hv : v ∈ (R k).walk.vertices) : v ∈ Y := G.mem_routeCarrier.mpr ⟨k,hv⟩
      exact (G.actual_walk_reachable_inside (R k).walk C Y hE hV x.val hk).symm.trans
        (G.actual_walk_reachable_inside (R k).walk C Y hE hV y.val hj)
    have lift {k l : G.supportComponent B}
        (p : (Q.underlyingOn (↑(Finset.univ : Finset (↥F)) : Set (↥F))).Walk k l) :
        ∀ x y : ↥Y, q x.val = k → q y.val = l →
          ((G.underlyingOn (↑C : Set E)).induce (↑Y : Set V)).Reachable x y := by
      induction p with
      | nil => intro x y hx hy; exact reach_in_fibre x y (hx.trans hy.symm)
      | cons hadj _ ih =>
        intro x y hx hy
        obtain ⟨hnq, f, _, b, h₀, h₁⟩ := hadj
        let z₀ : ↥Y := ⟨G.vertex f.val b,hPort _ f.property b⟩
        let z₁ : ↥Y := ⟨G.vertex f.val (!b),hPort _ f.property (!b)⟩
        have hn : z₀.val ≠ z₁.val := by
          intro h
          have hh := congrArg q h
          apply hnq
          exact h₀.symm.trans (hh.trans h₁)
        have hz : ((G.underlyingOn (↑C : Set E)).induce (↑Y : Set V)).Adj z₀ z₁ :=
          ⟨hn,f.val,Finset.mem_union.mpr (Or.inr f.property),b,rfl,rfl⟩
        exact (reach_in_fibre x z₀ (hx.trans h₀.symm)).trans (hz.reachable.trans (ih z₁ y h₁ hy))
    have hreach (x y : ↥Y) : ((G.underlyingOn (↑C : Set E)).induce (↑Y : Set V)).Reachable x y := by
      obtain ⟨k,hk⟩ := G.mem_routeCarrier.mp x.property
      obtain ⟨j,hj⟩ := G.mem_routeCarrier.mp y.property
      obtain ⟨p⟩ := Q.reachable_of_connectedOn hQ.connected k.property j.property
      exact lift p x y ((R k).confined _ hk) ((R j).confined _ hj)
    obtain ⟨r,hr⟩ := hnon
    letI : Nonempty ↥Y := ⟨⟨r,hr⟩⟩
    exact ⟨hreach⟩
  · intro v hv
    obtain ⟨k,hk⟩ := G.mem_routeCarrier.mp hv
    have eq := (R k).confined _ hk
    change G.subgraphDegree (G.routeEdges R ∪ F) v = 2
    rw [G.subgraphDegree_union (hDis.mono_left (G.routeEdges_subset R)),G.routeEdges_degree R k eq,
      (R k).degree_ports eq]
    have hp := G.actual_path_degree (R k).walk (R k).vertices_nodup (R k).edges_nodup v
    simp only [hk,if_true,mul_one] at hp
    omega

end Flow8.SignedGraph

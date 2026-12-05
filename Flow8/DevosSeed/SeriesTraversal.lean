import Flow8.DevosSeed.SeriesComponents

/-! Expand a quotient circuit by choosing an actual simple path between
its two incidences in each contracted fibre. A trivial path (coincident
ports) also expands correctly. -/

namespace Flow8.SignedGraph

open SimpleGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- All concrete incidences of `F` landing at a particular quotient vertex. -/
noncomputable def quotientPorts (B F : Finset E) (k : G.supportComponent B) :
    Finset (Incidence E) := by
  classical
  exact (F ×ˢ (Finset.univ : Finset Bool)).filter
    (fun d => G.supportComponentOf B (G.atVertex d) = k)

@[simp] theorem mem_quotientPorts {B F : Finset E} {k : G.supportComponent B} {d : Incidence E} :
    d ∈ G.quotientPorts B F k ↔ d.1 ∈ F ∧ G.supportComponentOf B (G.atVertex d) = k := by
  classical
  simp [quotientPorts]

lemma quotientPorts_card (B F : Finset E) (k : G.supportComponent B) :
    (G.quotientPorts B F k).card = (G.supportQuotient B F).subgraphDegree Finset.univ k := by
  classical
  symm
  unfold subgraphDegree
  rw [Finset.product_eq_sprod, Finset.univ_product_univ]
  apply Finset.card_bij (fun (a : Incidence (↥F)) _ => (a.1.val,a.2))
  · rintro ⟨f,b⟩ h
    exact G.mem_quotientPorts.mpr ⟨f.property,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨f,b⟩ _ ⟨g,c⟩ _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Incidence E => x.2) h)
  · rintro ⟨f,b⟩ h
    have h := G.mem_quotientPorts.mp h
    exact ⟨(⟨f,h.1⟩,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩,rfl⟩

/-- Data selecting the portion of the expanded circuit at one fibre. -/
structure QuotientRoute (B F : Finset E) (k : G.supportComponent B) where
  p₀ : Incidence E
  p₁ : Incidence E
  distinct : p₀ ≠ p₁
  ports : G.quotientPorts B F k = {p₀,p₁}
  walk : G.ActualWalk (G.atVertex p₀) (G.atVertex p₁)
  vertices_nodup : walk.vertices.Nodup
  edges_nodup : walk.edges.Nodup
  kept : ∀ e ∈ walk.edges, e ∈ B
  confined : ∀ x ∈ walk.vertices, G.supportComponentOf B x = k

namespace QuotientRoute

variable {G} {B F : Finset E} {k : G.supportComponent B}

theorem port₀ (R : G.QuotientRoute B F k) : R.p₀ ∈ G.quotientPorts B F k := by rw [R.ports]; simp
theorem port₁ (R : G.QuotientRoute B F k) : R.p₁ ∈ G.quotientPorts B F k := by rw [R.ports]; simp

lemma port_mem_vertices (R : G.QuotientRoute B F k) {d : Incidence E}
    (hd : d ∈ G.quotientPorts B F k) : G.atVertex d ∈ R.walk.vertices := by
  rw [R.ports] at hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact R.walk.start_mem_vertices
  · rw [Finset.mem_singleton.mp hd]
    exact R.walk.end_mem_vertices

lemma degree_ports (R : G.QuotientRoute B F k) {x : V}
    (hx : G.supportComponentOf B x = k) :
    G.subgraphDegree F x = (if G.atVertex R.p₀ = x then 1 else 0) +
      (if G.atVertex R.p₁ = x then 1 else 0) := by
  classical
  unfold subgraphDegree
  rw [Finset.product_eq_sprod]
  have hport : (F ×ˢ (Finset.univ : Finset Bool)).filter (fun d => G.atVertex d = x) =
      (G.quotientPorts B F k).filter (fun d => G.atVertex d = x) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, G.mem_quotientPorts]
    exact ⟨fun h => ⟨⟨h.1,h.2 ▸ hx⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [hport,R.ports,Finset.card_filter,Finset.sum_insert (by simpa using R.distinct),Finset.sum_singleton]

end QuotientRoute

/-- Choose a default route. The other Claim 6 lemmas replace this by a
path through a marked vertex or by a path of specified sign. -/
theorem exists_quotientRoute (B F : Finset E) (k : G.supportComponent B)
    (h : (G.supportQuotient B F).subgraphDegree Finset.univ k = 2) :
    Nonempty (G.QuotientRoute B F k) := by
  classical
  have hc : (G.quotientPorts B F k).card = 2 := (G.quotientPorts_card B F k).trans h
  obtain ⟨p,q,hne,hs⟩ := Finset.card_eq_two.mp hc
  have hp := G.mem_quotientPorts.mp (show p ∈ G.quotientPorts B F k by rw [hs]; simp)
  have hq := G.mem_quotientPorts.mp (show q ∈ G.quotientPorts B F k by rw [hs]; simp)
  have hr : (G.underlyingOn (↑B : Set E)).Reachable (G.atVertex p) (G.atVertex q) :=
    ConnectedComponent.exact (hp.2.trans hq.2.symm)
  obtain ⟨path,hv,he,hB⟩ := G.exists_actual_path_of_reachable B hr
  refine ⟨⟨p,q,hne,hs,path,hv,he,hB,?_⟩⟩
  intro x hx
  exact G.mem_supportFibre.mp (G.actualWalk_verts_in_supportFibre B k path (G.mem_supportFibre.mpr hp.2) hB x hx)

end Flow8.SignedGraph

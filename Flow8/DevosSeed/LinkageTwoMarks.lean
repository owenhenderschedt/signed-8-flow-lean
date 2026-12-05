import Flow8.DevosSeed.LinkageMarkedThree

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem bridgelessOn_of_all_cuts_ge_two {A : Finset E} {W : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card) :
    G.BridgelessOn A := by
  intro e he
  by_cases h : G.vertex e false = G.vertex e true
  · exact h ▸ SimpleGraph.Reachable.refl _
  let u := G.vertex e false
  let v := G.vertex e true
  have hST : Disjoint ({u} : Finset V) {v} := by simpa [u,v] using h
  obtain ⟨L⟩ := G.exists_two_edge_links_of_all_cuts hEnds hCut
    (Finset.singleton_subset_iff.mpr (hEnds e he false))
    (Finset.singleton_subset_iff.mpr (hEnds e he true)) (Finset.singleton_nonempty _)
    (Finset.singleton_nonempty _) hST
  have hChoose : ∃ i : Fin 2, e ∉ (L.path i).edges := by
    by_cases h₀ : e ∈ (L.path 0).edges
    · exact ⟨1,L.disjoint 0 1 (by decide) e h₀⟩
    · exact ⟨0,h₀⟩
  obtain ⟨i,hi⟩ := hChoose
  have hs := Finset.mem_singleton.mp (L.source_mem i)
  have ht := Finset.mem_singleton.mp (L.target_mem i)
  have hW := G.actual_walk_reachable_of_mem (A := A.erase e) (L.path i)
    (fun f hf => Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hf),L.path_in i f hf⟩)
    (L.path i).end_mem_vertices
  rw [hs,ht] at hW
  exact hW

/-- Any two concrete edge IDs in a bridgeless selected support occur in
a common even support. -/
theorem evenOn_contains_two {A : Finset E} (hBr : G.BridgelessOn A)
    {e f : E} (he : e ∈ A) (hf : f ∈ A) :
    ∃ D ⊆ A, G.EvenOn D ∧ e ∈ D ∧ f ∈ D := by
  obtain ⟨C,hCA,hC,heC,_⟩ := G.exists_evenOn_of_alternate he (Finset.erase_subset e A)
    (Finset.notMem_erase e A) (hBr e he)
  by_cases hfC : f ∈ C
  · exact ⟨C,hCA,hC,heC,hfC⟩
  obtain ⟨D,hDA,hD,hfD,_⟩ := G.exists_evenOn_of_alternate hf (Finset.erase_subset f A)
    (Finset.notMem_erase f A) (hBr f hf)
  by_cases heD : e ∈ D
  · exact ⟨D,hDA,hD,heD,hfD⟩
  exact ⟨(C \ D) ∪ (D \ C),
    Finset.union_subset (Finset.sdiff_subset.trans hCA) (Finset.sdiff_subset.trans hDA),
    G.evenOn_symmetricDifference hC hD,
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heC,heD⟩),
    Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hfD,hfC⟩)⟩

/-- Two edge-disjoint links combine one edge of each circuit into one
circuit. -/
theorem TrimmedEdgeLinkage.join_one_and_one
    {A C D : Finset E} {X Y : Finset V}
    (F : G.TrimmedEdgeLinkage A X Y 2) (hXY : Disjoint X Y)
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {e f : E} (he : e ∈ C) (hf : f ∈ D) :
    ∃ B ⊆ A, ∃ Z, G.CircuitOn B Z ∧ e ∈ B ∧ f ∈ B := by
  let L := F.links
  have hSkipC (i : Fin 2) : ∀ e ∈ (L.path i).edges, e ∉ C :=
    hC.path_avoids_of_single_touch G _ (L.path_in i) hLoop (F.source_only i)
  have hSkipD (i : Fin 2) : ∀ e ∈ (L.path i).edges, e ∉ D :=
    hD.path_avoids_of_single_touch G _ (L.path_in i) hLoop (F.target_only i)
  have hInjC := L.circuit_attachments_injective G hXY hCA hC hDeg L.source L.source_mem
    (fun i => (L.path i).start_mem_vertices) hSkipC
  have hInjD := L.circuit_attachments_injective G hXY hDA hD hDeg L.target L.target_mem
    (fun i => (L.path i).end_mem_vertices) hSkipD
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨p,hpE,hpC,hep⟩ := hC.exists_arc_containing_mark G he
    (L.source_mem 0) (L.source_mem 1) (fun h => h01 (hInjC h))
  obtain ⟨q,hqE,hqD,hfq⟩ := hD.exists_arc_containing_mark G hf
    (L.target_mem 1) (L.target_mem 0) (fun h => h01 (hInjD h).symm)
  obtain ⟨B,hB,Z,hZ,hp,hq⟩ := L.splice_circuits G hXY hC hD hXY hCA hDA hSkipC hSkipD
    hDeg h01 p q hpE hqE hpC hqD
  exact ⟨B,hB,Z,hZ,hp (List.mem_toFinset.mpr hep),hq (List.mem_toFinset.mpr hfq)⟩

/-- Any two concrete edges of a loopless, subcubic, 2-edge-connected
selected support lie on one common circuit. -/
theorem exists_circuit_through_two_edges
    {A : Finset E} {W : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {e f : E} (he : e ∈ A) (hf : f ∈ A) :
    ∃ B ⊆ A, ∃ Z, G.CircuitOn B Z ∧ e ∈ B ∧ f ∈ B := by
  classical
  obtain ⟨D,hDA,hD,heD,hfD⟩ := G.evenOn_contains_two (G.bridgelessOn_of_all_cuts_ge_two hEnds hCut) he hf
  obtain ⟨C,hCD,X,hC,heC⟩ := G.exists_circuit_on_even_containing hD heD
  have hCA := hCD.trans hDA
  by_cases hfC : f ∈ C
  · exact ⟨C,hCA,X,hC,heC,hfC⟩
  obtain ⟨B,hBD,Y,hB,hfB⟩ := G.exists_circuit_on_even_containing
    (hD.sdiff_circuit G hC hCD) (Finset.mem_sdiff.mpr ⟨hfD,hfC⟩)
  have hBA := hBD.trans (Finset.sdiff_subset.trans hDA)
  have hCB : Disjoint C B := Finset.disjoint_left.mpr
    (fun _ hc hb => (Finset.mem_sdiff.mp (hBD hb)).2 hc)
  have hXY := hC.vertex_disjoint_of_edge_disjoint G hB hCA hBA hCB hDeg
  obtain ⟨L⟩ := G.exists_two_edge_links_of_all_cuts hEnds hCut
    (hC.vertices_inside_support G hCA hEnds) (hB.vertices_inside_support G hBA hEnds)
    hC.nonempty hB.nonempty hXY
  obtain ⟨L'⟩ := L.trim G
  exact L'.join_one_and_one G hXY hC hB hCA hBA hLoop hDeg heC hfB

end Flow8.SignedGraph

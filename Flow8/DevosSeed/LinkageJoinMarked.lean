import Flow8.DevosSeed.LinkageCircuitJoin

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Either of two circuit arcs can be oriented between the attachments. -/
theorem CircuitOn.exists_arc_containing_mark {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {e : E} (he : e ∈ C)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    ∃ p : G.ActualWalk u v, p.edges.Nodup ∧ p.edges.toFinset ⊆ C ∧ e ∈ p.edges := by
  obtain ⟨a⟩ := hC.exists_arc_pair_any G hu hv huv
  have he' : e ∈ a.head.edges.toFinset ∪ a.tail.edges.toFinset := a.partition.symm ▸ he
  rcases Finset.mem_union.mp he' with h | h
  · exact ⟨a.head,a.head_edges,fun f hf => a.partition ▸ Finset.mem_union_left _ hf,
      List.mem_toFinset.mp h⟩
  · exact ⟨a.tail.reversePath,by simpa using a.tail_edges,fun f hf =>
      a.partition ▸ Finset.mem_union_right _ (by simpa using hf),by simpa using h⟩

/-- Three disjoint links suffice to join two marked edges in the first
circuit to one marked edge in the other. -/
theorem TrimmedEdgeLinkage.join_two_and_one {A C D : Finset E} {X Y : Finset V}
    (F : G.TrimmedEdgeLinkage A X Y 3) (hXY : Disjoint X Y)
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {e f g : E} (he : e ∈ C) (hf : f ∈ C) (hEF : e ≠ f) (hg : g ∈ D) :
    ∃ B ⊆ A, ∃ Z, G.CircuitOn B Z ∧ e ∈ B ∧ f ∈ B ∧ g ∈ B := by
  let L := F.links
  have hSkipC (i : Fin 3) : ∀ e ∈ (L.path i).edges, e ∉ C :=
    hC.path_avoids_of_single_touch G _ (L.path_in i) hLoop (F.source_only i)
  have hSkipD (i : Fin 3) : ∀ e ∈ (L.path i).edges, e ∉ D :=
    hD.path_avoids_of_single_touch G _ (L.path_in i) hLoop (F.target_only i)
  have hInjC := L.circuit_attachments_injective G hXY hCA hC hDeg L.source L.source_mem
    (fun i => (L.path i).start_mem_vertices) hSkipC
  have hInjD := L.circuit_attachments_injective G hXY hDA hD hDeg L.target L.target_mem
    (fun i => (L.path i).end_mem_vertices) hSkipD
  obtain ⟨i,j,hij,p,_,hpE,hpC,hep,hfp⟩ := hC.exists_arc_containing_two_marks G
    he hf hEF L.source L.source_mem hInjC
  obtain ⟨q,hqE,hqD,hgq⟩ := hD.exists_arc_containing_mark G hg
    (L.target_mem j) (L.target_mem i) (fun h => hij (hInjD h).symm)
  obtain ⟨B,hB,Z,hZ,hp,hq⟩ := L.splice_circuits G hXY hC hD hXY hCA hDA hSkipC hSkipD
    hDeg hij p q hpE hqE hpC hqD
  exact ⟨B,hB,Z,hZ,hp (List.mem_toFinset.mpr hep),hp (List.mem_toFinset.mpr hfp),
    hq (List.mem_toFinset.mpr hgq)⟩

/-- When three links end on a disjoint union of two circuit shores, at
least two end on the same circuit. They join its mark to the source mark,
avoiding every edge of the unused circuit. -/
theorem TrimmedEdgeLinkage.join_one_and_one_of_two
    {A C D F : Finset E} {X Y Z : Finset V}
    (L' : G.TrimmedEdgeLinkage A X (Y ∪ Z) 3)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hF : G.CircuitOn F Z)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hFA : F ⊆ A)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {e f g : E} (he : e ∈ C) (hf : f ∈ D) (hg : g ∈ F) :
    ∃ B ⊆ A, ∃ U, G.CircuitOn B U ∧ e ∈ B ∧
      ((f ∈ B ∧ Disjoint B F) ∨ (g ∈ B ∧ Disjoint B D)) := by
  classical
  let L := L'.links
  have hST : Disjoint X (Y ∪ Z) := Finset.disjoint_union_right.mpr ⟨hXY,hXZ⟩
  have hSkipC (i : Fin 3) : ∀ e ∈ (L.path i).edges, e ∉ C :=
    hC.path_avoids_of_single_touch G _ (L.path_in i) hLoop (L'.source_only i)
  have hInjC := L.circuit_attachments_injective G hST hCA hC hDeg L.source L.source_mem
    (fun i => (L.path i).start_mem_vertices) hSkipC
  have branch {D F : Finset E} {Y Z : Finset V}
      (hD : G.CircuitOn D Y) (hF : G.CircuitOn F Z)
      (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
      (hDA : D ⊆ A) {f : E} (hf : f ∈ D)
      (hY : Y ⊆ Y ∪ Z) (hZ : Z ⊆ Y ∪ Z)
      (hMeet : ∀ i v, v ∈ (L.path i).vertices → v ∈ Y ∪ Z → v = L.target i)
      (i j : Fin 3) (hij : i ≠ j) (hi : L.target i ∈ Y) (hj : L.target j ∈ Y) :
      ∃ B ⊆ A, ∃ U, G.CircuitOn B U ∧ e ∈ B ∧ f ∈ B ∧ Disjoint B F := by
    have hSkipD (k : Fin 3) : ∀ e ∈ (L.path k).edges, e ∉ D :=
      hD.path_avoids_of_single_touch G _ (L.path_in k) hLoop
        (fun v hv h => hMeet k v hv (hY h))
    have hSkipF (k : Fin 3) : ∀ e ∈ (L.path k).edges, e ∉ F :=
      hF.path_avoids_of_single_touch G _ (L.path_in k) hLoop
        (fun v hv h => hMeet k v hv (hZ h))
    have hNe : L.target j ≠ L.target i := by
      intro h
      have hStart (k : Fin 3) : L.source k ≠ L.target k :=
        fun h => (Finset.disjoint_left.mp hST) (L.source_mem k) (h.symm ▸ L.target_mem k)
      obtain ⟨a,ha,b,hAb⟩ := (L.path i).exists_incidence_of_mem_vertices_of_ne_nil
        ((L.path i).edges_ne_nil_of_endpoints_ne (hStart i)) (L.path i).end_mem_vertices
      obtain ⟨c,hc,d,hCd⟩ := (L.path j).exists_incidence_of_mem_vertices_of_ne_nil
        ((L.path j).edges_ne_nil_of_endpoints_ne (hStart j)) (L.path j).end_mem_vertices
      have hEq := G.other_incidence_unique hDA (hD.degree _ hi) (hDeg (L.target i))
        (L.path_in i a ha) (L.path_in j c hc) (hSkipD i a ha) (hSkipD j c hc)
        hAb (hCd.trans h)
      have hac : a = c := congrArg Prod.fst hEq
      exact L.disjoint i j hij a ha (hac.symm ▸ hc)
    obtain ⟨p,hpE,hpC,hep⟩ := hC.exists_arc_containing_mark G he
      (L.source_mem i) (L.source_mem j) (fun h => hij (hInjC h))
    obtain ⟨q,hqE,hqD,hfq⟩ := hD.exists_arc_containing_mark G hf hj hi hNe
    let r := L.path j
    let s := (L.path i).reversePath
    have hs (e : E) : e ∈ s.edges ↔ e ∈ (L.path i).edges := by simp [s]
    have hp (e : E) (he : e ∈ p.edges) : e ∈ C := hpC (List.mem_toFinset.mpr he)
    have hq (e : E) (he : e ∈ q.edges) : e ∈ D := hqD (List.mem_toFinset.mpr he)
    have hCD : Disjoint C D := Finset.disjoint_left.mpr (fun e he hf =>
      (Finset.disjoint_left.mp hXY) (G.mem_edgesInside.mp (hC.inside he)).2.1
        (G.mem_edgesInside.mp (hD.inside hf)).2.1)
    have hPR : p.edges.Disjoint r.edges := fun e hep her => hSkipC j e her (hp e hep)
    have hPQ : p.edges.Disjoint q.edges := fun e hep heq =>
      (Finset.disjoint_left.mp hCD) (hp e hep) (hq e heq)
    have hPS : p.edges.Disjoint s.edges := fun e hep hes => hSkipC i e ((hs e).mp hes) (hp e hep)
    have hRQ : r.edges.Disjoint q.edges := fun e her heq => hSkipD j e her (hq e heq)
    have hRS : r.edges.Disjoint s.edges := fun e her hes => L.disjoint j i hij.symm e her ((hs e).mp hes)
    have hQS : q.edges.Disjoint s.edges := fun e heq hes => hSkipD i e ((hs e).mp hes) (hq e heq)
    have hA : ∀ e ∈ p.edges ++ r.edges ++ q.edges ++ s.edges, e ∈ A := by
      intro e he
      simp only [List.mem_append,or_assoc] at he
      rcases he with he | he | he | he
      · exact hCA (hp e he)
      · exact L.path_in j e he
      · exact hDA (hq e he)
      · exact L.path_in i e ((hs e).mp he)
    have hNeP : p.edges ≠ [] := by intro h; simpa [h] using hep
    obtain ⟨B,hB,U,hU,hMem⟩ := G.circuit_of_four_walks p r q s (Or.inl hNeP)
      hpE (L.path_nodup j) hqE (by simp [s,L.path_nodup i]) hPR hPQ hPS hRQ hRS hQS hA hDeg
    refine ⟨B,hB,U,hU,(hMem e).mpr (by simp [hep]),(hMem f).mpr (by simp [hfq]),?_⟩
    apply Finset.disjoint_left.mpr
    intro d hd hdF
    have h := (hMem d).mp hd
    simp only [List.mem_append,or_assoc] at h
    have hdZ := (G.mem_edgesInside.mp (hF.inside hdF)).2.1
    rcases h with he | he | he | he
    · exact (Finset.disjoint_left.mp hXZ) (G.mem_edgesInside.mp (hC.inside (hp _ he))).2.1 hdZ
    · exact hSkipF j d he hdF
    · exact (Finset.disjoint_left.mp hYZ) (G.mem_edgesInside.mp (hD.inside (hq _ he))).2.1 hdZ
    · exact hSkipF i d ((hs d).mp he) hdF
  let key : Fin 3 → Bool := fun i => decide (L.target i ∈ Y)
  have hKey : ¬ Function.Injective key := by
    intro h
    have hc := Fintype.card_le_of_injective key h
    simp at hc
  obtain ⟨i,j,hK,hij⟩ := Function.not_injective_iff.mp hKey
  have hEq : L.target i ∈ Y ↔ L.target j ∈ Y := by
    exact decide_eq_decide.mp hK
  by_cases hi : L.target i ∈ Y
  · obtain ⟨B,hB,U,hU,he,hf,hBF⟩ := branch hD hF hXY hXZ hYZ hDA hf
      (fun _ => Finset.mem_union_left _) (fun _ => Finset.mem_union_right _)
      L'.target_only i j hij hi (hEq.mp hi)
    exact ⟨B,hB,U,hU,he,Or.inl ⟨hf,hBF⟩⟩
  · obtain ⟨B,hB,U,hU,he,hg,hBD⟩ := branch hF hD hXZ hXY hYZ.symm hFA hg
      (fun _ => Finset.mem_union_left _) (fun _ => Finset.mem_union_right _)
      (fun k v hv hV => L'.target_only k v hv (Finset.union_comm Z Y ▸ hV))
      i j hij ((Finset.mem_union.mp (L.target_mem i)).resolve_left hi)
      ((Finset.mem_union.mp (L.target_mem j)).resolve_left (fun h => hi (hEq.mpr h)))
    exact ⟨B,hB,U,hU,he,Or.inr ⟨hg,hBD⟩⟩

end Flow8.SignedGraph

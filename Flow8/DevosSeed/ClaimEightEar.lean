import Flow8.DevosSeed.ClaimEightSegment
import Flow8.DevosSeed.ClaimFiveTrail
import Flow8.DevosSeed.ConcreteSplice

/-! An odd ear of a positive circuit supplies an unbalanced theta in a
concrete subcubic support. This supplies the outside witness in Claim 8. -/

namespace Flow8.SignedGraph

open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem theta_of_single_negative_ear {A C : Finset E} {Y : Finset V} {e : E}
    (hmax : ∀ x, G.subgraphDegree A x ≤ 3)
    (hPos : ∀ f ∈ A, f ≠ e → ¬ G.negative f) (he : G.negative e)
    (hC : C ⊆ A) (hCir : G.CircuitOn C Y)
    {u v : V} (p : G.ActualWalk u v) (hpV : p.vertices.Nodup)
    (hu : u ∈ Y) (hv : v ∈ Y) (huv : u ≠ v)
    (hP : ∀ f ∈ p.edges, f ∈ A ∧ f ∉ C) (hep : e ∈ p.edges) :
    G.UnbalancedThetaOn A := by
  classical
  let M := C ∪ p.edges.toFinset
  have hMA : M ⊆ A := Finset.union_subset hC (fun f hf => (hP f (List.mem_toFinset.mp hf)).1)
  have hMC : C ⊆ M := Finset.subset_union_left
  have hMP : p.edges.toFinset ⊆ M := Finset.subset_union_right
  have hM (x : V) : G.subgraphDegree M x ≤ 3 := (G.subgraphDegree_mono hMA x).trans (hmax x)
  have hPNo : Disjoint C p.edges.toFinset := Finset.disjoint_left.mpr
    (fun f hf hf' => (hP f (List.mem_toFinset.mp hf')).2 hf)
  obtain ⟨q,_,hqE,hq⟩ := G.exists_actual_path_of_reachable C (G.reachable_of_connectedOn hCir.connected hv hu)
  let w := p.append q
  let D := w.edges.toFinset
  have hE : w.edges = p.edges ++ q.edges := edges_append p q
  have hN : w.edges.Nodup := by
    rw [hE,List.nodup_append']
    exact ⟨p.edges_nodup_of_vertices_nodup hpV,hqE,fun f hp hq' => (hP f hp).2 (hq f hq')⟩
  have hew : e ∈ w.edges := by rw [hE]; exact List.mem_append_left _ hep
  have hW (f : E) (hf : f ∈ w.edges) : f ∈ M := by
    rw [hE] at hf
    exact (List.mem_append.mp hf).elim
      (fun hp => hMP (List.mem_toFinset.mpr hp)) (fun hq' => hMC (hq f hq'))
  have hD : G.CircuitOn D w.vertices.toFinset :=
    G.circuitOn_of_nonempty_closed_trail_subcubic w
      (fun h => List.not_mem_nil (h ▸ hew)) hN hW hM
  have hDM : D ⊆ M := fun f hf => hW f (List.mem_toFinset.mp hf)
  have hEven := hD.even_degrees G
  have hNeg : ¬ G.BalancedOn D := by
    have hneg : D.filter G.negative = {e} := by
      ext f
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hf,hN⟩
        by_contra hn
        exact hPos f (hMA (hDM hf)) hn hN
      · rintro rfl
        exact ⟨List.mem_toFinset.mpr hew,he⟩
    apply G.unbalanced_of_even_support_odd_neg D hEven
    rw [negCount,hneg,Finset.card_singleton]
    decide
  have hBr : G.BridgelessOn M := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact ((G.bridgelessOn_of_evenOn (hCir.even_degrees G)) f hf).mono'
        (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hMC))
    · have hfD : f ∈ D := by
        apply List.mem_toFinset.mpr
        rw [hE]
        exact List.mem_append_left _ (List.mem_toFinset.mp hf)
      exact ((G.bridgelessOn_of_evenOn hEven) f hfD).mono'
        (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hDM))
  have huD : u ∈ w.vertices.toFinset := List.mem_toFinset.mpr w.start_mem_vertices
  have hDg : G.subgraphDegree M u = 3 := by
    have hp := G.actual_path_degree p hpV (p.edges_nodup_of_vertices_nodup hpV) u
    have hm := hM u
    simp [p.start_mem_vertices,huv.symm] at hp
    rw [G.subgraphDegree_union hPNo,hCir.degree _ hu]
    omega
  exact G.unbalancedThetaOn_mono hMA (G.unbalancedThetaOn_of_cubic_vertex_on_circuit
    hM hBr hDM hD hNeg huD hDg)

theorem SingleNegativeCore.theta_outside_of_core_circuit_and_reachable
    {A C : Finset E} {e : E} {W X Y S : Finset V} {x₀ x₁ : V}
    (h : G.SingleNegativeCore A e W X) (hA : G.ShrubberyOn A)
    (hPos : ∀ f ∈ A, f ≠ e → ¬ G.negative f) (heA : e ∈ A) (he : G.negative e)
    (hLoop : ∀ f ∈ A, G.vertex f false ≠ G.vertex f true)
    (hS : S ⊆ X) (hx₀ : x₀ ∉ S) (hx₁ : x₁ ∉ S) (hx : x₀ ≠ x₁)
    (seg : G.ActualWalk x₀ x₁) (hsegV : seg.vertices.Nodup)
    (hsegF : seg.edges.toFinset = G.seriesClass A e)
    (hsegX : ∀ v ∈ seg.vertices, v ∈ X → v = x₀ ∨ v = x₁)
    (hC : C ⊆ G.outsideSupport (A \ G.seriesClass A e) S) (hCir : G.CircuitOn C Y)
    (hx₁Y : x₁ ∈ Y) (hx₁B : G.subgraphDegree (A \ G.seriesClass A e) x₁ = 2)
    (hReach : (G.underlyingOn (↑(G.outsideSupport (A \ G.seriesClass A e) S) : Set E)).Reachable x₀ x₁) :
    G.UnbalancedThetaOn (G.outsideSupport A S) := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let O := G.outsideSupport B S
  have hCA : C ⊆ G.outsideSupport A S := fun f hf => by
    obtain ⟨hfB,hf₀,hf₁⟩ := Finset.mem_filter.mp (hC hf)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hfB).1,hf₀,hf₁⟩
  have hCB : C ⊆ B := hC.trans (G.outsideSupport_subset _ _)
  have hFA : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
  have hSegO (f : E) (hf : f ∈ seg.edges) : f ∈ G.outsideSupport A S := by
    have hfF : f ∈ F := by
      change f ∈ G.seriesClass A e
      rw [← hsegF]
      exact List.mem_toFinset.mpr hf
    refine Finset.mem_filter.mpr ⟨hFA hfF,?_⟩
    have hn (b : Bool) : G.vertex f b ∉ S := by
      intro hs
      rcases hsegX _ (seg.end_mem_vertices_of_edge hf b) (hS hs) with h | h
      · exact hx₀ (h ▸ hs)
      · exact hx₁ (h ▸ hs)
    exact ⟨hn false,hn true⟩
  have hSegNo (f : E) (hf : f ∈ seg.edges) : f ∉ C := by
    intro hc
    apply (Finset.mem_sdiff.mp (hCB hc)).2
    change f ∈ G.seriesClass A e
    rw [← hsegF]
    exact List.mem_toFinset.mpr hf
  have route : ∃ z, ∃ q : G.ActualWalk x₀ z, z ∈ Y ∧ z ≠ x₁ ∧ q.vertices.Nodup ∧
      (∀ v ∈ q.vertices, v ∈ X ∧ v ≠ x₁) ∧
      ∀ f ∈ q.edges, f ∈ G.outsideSupport A S ∧ f ∉ C := by
    by_cases hxY : x₀ ∈ Y
    · refine ⟨x₀,.nil x₀,hxY,hx,by change [x₀].Nodup; simp,?_,?_⟩
      · intro v hv
        change v ∈ [x₀] at hv
        have hv₀ : v = x₀ := List.mem_singleton.mp hv
        subst v
        obtain ⟨f,hf,b,hEq⟩ := hCir.incident_at G hxY
        have hEnd := (G.mem_edgesInside.mp (h.inside (hCB hf))).2
        exact ⟨hEq ▸ (by cases b; exact hEnd.1; exact hEnd.2),hx⟩
      · intro f hf
        change f ∈ [] at hf
        exact (List.not_mem_nil hf).elim
    · obtain ⟨t,htV,htE,htO⟩ := G.exists_actual_path_of_reachable O hReach
      obtain ⟨z,q,hz,hqV,hqE,hqFirst,f,hf,b,hbf,hfOut⟩ := t.exists_first_hit Y hxY hx₁Y
      have hqO (d : E) (hd : d ∈ q.edges) : d ∈ O := htO d (hqE.subset hd)
      have hz₁ : z ≠ x₁ := by
        intro hh
        have hfB := (G.outsideSupport_subset B S) (hqO f hf)
        have hEq : G.subgraphDegree C (G.vertex f b) = G.subgraphDegree B (G.vertex f b) := by
          rw [hbf,hh,hCir.degree _ hx₁Y,hx₁B]
        have hfC := G.endpoint_mem_of_same_subgraphDegree hCB hfB b hEq
        have hm := (G.mem_edgesInside.mp (hCir.inside hfC)).2
        exact hfOut (by cases b; exact hm.2; exact hm.1)
      have hne : x₀ ≠ z := fun h => hxY (h.symm ▸ hz)
      refine ⟨z,q,hz,hz₁,hqV.nodup htV,?_,?_⟩
      · intro v hv
        obtain ⟨d,hd,i,hEq⟩ := q.exists_incidence_of_mem_vertices_of_ne_nil
          (q.edges_ne_nil_of_endpoints_ne hne) hv
        have hdB := (G.outsideSupport_subset B S) (hqO d hd)
        have hdX := (G.mem_edgesInside.mp (h.inside hdB)).2
        refine ⟨hEq ▸ (by cases i; exact hdX.1; exact hdX.2),?_⟩
        intro hEq'
        exact hz₁ ((hqFirst v hv (hEq'.symm ▸ hx₁Y)).symm.trans hEq')
      · intro d hd
        obtain ⟨hm,hm₀,hm₁⟩ := Finset.mem_filter.mp (hqO d hd)
        have hdA := (Finset.mem_sdiff.mp hm).1
        refine ⟨Finset.mem_filter.mpr ⟨hdA,hm₀,hm₁⟩,?_⟩
        intro hdC
        obtain ⟨_,hd₀,hd₁⟩ := G.mem_edgesInside.mp (hCir.inside hdC)
        exact hLoop d hdA ((hqFirst _ (q.end_mem_vertices_of_edge hd false) hd₀).trans
          (hqFirst _ (q.end_mem_vertices_of_edge hd true) hd₁).symm)
  obtain ⟨z,q,hz,hz₁,hqV,hqX,hqO⟩ := route
  let p := seg.reverse.append q
  have hpV : p.vertices.Nodup := by
    apply seg.reverse.append_vertices_nodup q (by simpa only [vertices_reverse,List.nodup_reverse]) hqV
    intro v hs hq
    rw [vertices_reverse,List.mem_reverse] at hs
    exact (hsegX v hs (hqX v hq).1).resolve_right (hqX v hq).2
  have hpO (f : E) (hf : f ∈ p.edges) : f ∈ G.outsideSupport A S ∧ f ∉ C := by
    simp only [p,edges_append,List.mem_append,edges_reverse,List.mem_reverse] at hf
    exact hf.elim (fun hs => ⟨hSegO f hs,hSegNo f hs⟩) (hqO f)
  have heP : e ∈ p.edges := by
    have heF : e ∈ F := G.mem_seriesClass.mpr ⟨heA,G.sameCycleCoordinate_refl A e⟩
    have hm : e ∈ seg.edges := List.mem_toFinset.mp (hsegF.symm ▸ heF)
    simp [p,hm]
  exact G.theta_of_single_negative_ear
    (fun v => (G.subgraphDegree_mono (G.outsideSupport_subset _ _) v).trans (hA.subcubic v))
    (fun f hf => hPos f (G.outsideSupport_subset _ _ hf)) he hCA hCir p hpV
    hx₁Y hz hz₁.symm hpO heP

end Flow8.SignedGraph

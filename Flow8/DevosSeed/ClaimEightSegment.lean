import Flow8.DevosSeed.ClaimEightPorts

/-! When the series quotient of a connected loopless shrubbery has only
one nontrivial fibre, the omitted series edges form the subdivided
negative edge of Claim 8. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem degreeOne_incidence_unique {F : Finset E} {x : V}
    (hD : G.subgraphDegree F x = 1) {e f : E} {b c : Bool}
    (he : e ∈ F) (hf : f ∈ F) (hb : G.vertex e b = x) (hc : G.vertex f c = x) :
    (e,b) = (f,c) := by
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hD
  have hu : (e,b) ∈ (F.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩,hb⟩
  have hv : (f,c) ∈ (F.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,Finset.mem_univ _⟩,hc⟩
  rw [hd,Finset.mem_singleton] at hu hv
  exact hu.trans hv.symm

theorem SingleNegativeCore.exists_series_path {A : Finset E} {e : E} {W X : Finset V}
    (h : G.SingleNegativeCore A e W X) (hA : G.BridgelessOn A)
    (hLoop : ∀ f ∈ A, G.vertex f false ≠ G.vertex f true)
    {x₀ x₁ : V} (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X) (hx : x₀ ≠ x₁)
    (hPort : ∀ v ∈ X, G.subgraphDegree (G.seriesClass A e) v = if v = x₀ ∨ v = x₁ then 1 else 0) :
    ∃ p : G.ActualWalk x₀ x₁, p.vertices.Nodup ∧ p.edges.Nodup ∧
      p.edges.toFinset = G.seriesClass A e ∧
      ∀ v ∈ p.vertices, v ∈ X → v = x₀ ∨ v = x₁ := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  have hFA : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hEnd (f : E) (hf : f ∈ F) (b : Bool) (hb : G.vertex f b ∈ X) :
      G.vertex f b = x₀ ∨ G.vertex f b = x₁ := by
    by_contra hN
    have hd := hPort _ hb
    rw [if_neg hN] at hd
    exact (Nat.ne_of_gt (G.subgraphDegree_pos_of_endpoint hf b)) hd
  have hD₀ : G.subgraphDegree F x₀ = 1 := by simpa [F] using hPort x₀ hx₀
  have hD₀' : 0 < G.supportDegree F x₀ := by
    rw [G.supportDegree_eq_subgraphDegree,hD₀]
    decide
  obtain ⟨f,hf,b,hfb⟩ := G.exists_incident_of_supportDegree_pos hD₀'
  have hFReach : (G.underlyingOn (↑F : Set E)).Reachable x₀ x₁ := by
    have hfstep := G.reachable_step_of_mem F f hf b
    by_cases hIn : G.vertex f (!b) ∈ X
    · have hz : G.vertex f (!b) = x₁ := (hEnd f hf (!b) hIn).resolve_left (fun h => by
        have hp := hfb.trans h.symm
        exact hLoop f (hFA hf) (by cases b <;> first | exact hp | exact hp.symm))
      simpa only [hfb,hz] using hfstep
    · have hR : (G.underlyingOn (↑(A.erase f) : Set E)).Reachable (G.vertex f (!b)) x₀ := by
        rw [← hfb]
        cases b
        · exact (hA f (hFA hf)).symm
        · exact (hA f (hFA hf))
      obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable _ hR
      obtain ⟨z,q,hz,_,hqE,hQ,endEdge,hEndEdge,c,hEc,hEout⟩ := p.exists_first_hit X hIn hx₀
      have qMem (d : E) (hd : d ∈ q.edges) : d ∈ A.erase f := hp d (hqE.subset hd)
      have qF (d : E) (hd : d ∈ q.edges) : d ∈ F := by
        by_contra hn
        have hdA := (Finset.mem_erase.mp (qMem d hd)).2
        have hdB : d ∈ B := Finset.mem_sdiff.mpr ⟨hdA,hn⟩
        have hEnds := (G.mem_edgesInside.mp (h.inside hdB)).2
        have h₀ := hQ _ (q.end_mem_vertices_of_edge hd false) hEnds.1
        have h₁ := hQ _ (q.end_mem_vertices_of_edge hd true) hEnds.2
        exact hLoop d hdA (h₀.trans h₁.symm)
      have hz₁ : z = x₁ := by
        have hx := hEnd endEdge (qF endEdge hEndEdge) c (hEc.symm ▸ hz)
        rw [hEc] at hx
        apply hx.resolve_left
        intro hZ
        have hd := G.degreeOne_incidence_unique hD₀ (qF endEdge hEndEdge) hf
          (hEc.trans hZ) hfb
        exact (Finset.mem_erase.mp (qMem endEdge hEndEdge)).1 (congrArg Prod.fst hd)
      rw [hfb] at hfstep
      exact hfstep.trans (hz₁ ▸ G.reachable_of_actualWalk F q qF)
  obtain ⟨p,hPV,hPE,hP⟩ := G.exists_actual_path_of_reachable F hFReach
  have hPsub : p.edges.toFinset ⊆ F := fun f hf => hP f (List.mem_toFinset.mp hf)
  have hPne : p.edges ≠ [] := by
    intro hNil
    have aux {u v : V} (p : G.ActualWalk u v) : p.edges = [] → u = v := by
      cases p <;> simp [Remaining.Data.Walk.edges]
    exact hx (aux p hNil)
  obtain ⟨f₀,hf₀⟩ : ∃ f, f ∈ p.edges := List.exists_mem_of_ne_nil _ hPne
  have hf₀F := hP f₀ hf₀
  let R := G.underlyingOn (↑B : Set E)
  have hBReach : R.Reachable x₀ x₁ :=
    (h.connected.preconnected ⟨x₀,hx₀⟩ ⟨x₁,hx₁⟩).map
      (show (R.induce (↑X : Set V)) →g R from ⟨Subtype.val,id⟩)
  obtain ⟨q,hQV,hQE,hQ⟩ := G.exists_actual_path_of_reachable B hBReach
  have hQsub : q.edges.toFinset ⊆ B := fun f hf => hQ f (List.mem_toFinset.mp hf)
  let D := p.edges.toFinset ∪ q.edges.toFinset
  have hDA : D ⊆ A := Finset.union_subset (hPsub.trans hFA) (hQsub.trans hBA)
  have hDisj : Disjoint p.edges.toFinset q.edges.toFinset :=
    Finset.disjoint_left.mpr (fun _ hp hq => (Finset.mem_sdiff.mp (hQsub hq)).2 (hPsub hp))
  have hEven : G.EvenOn D := by
    intro v
    change Even (G.subgraphDegree (p.edges.toFinset ∪ q.edges.toFinset) v)
    rw [G.subgraphDegree_union hDisj,Nat.even_iff]
    have hdp := G.actual_path_degree p hPV hPE v
    have hdq := G.actual_path_degree q hQV hQE v
    omega
  have heD : e ∈ D := ((G.mem_seriesClass.mp hf₀F).2 D hDA hEven).mpr
    (Finset.mem_union_left _ (List.mem_toFinset.mpr hf₀))
  have hEq : p.edges.toFinset = F := by
    apply Finset.Subset.antisymm hPsub
    intro f hf
    have hIn := ((G.mem_seriesClass.mp hf).2 D hDA hEven).mp heD
    exact (Finset.mem_union.mp hIn).resolve_right
      (fun hq => (Finset.mem_sdiff.mp (hQsub hq)).2 hf)
  refine ⟨p,hPV,hPE,hEq,?_⟩
  intro v hv hvX
  by_contra hx
  have hpd := G.actual_path_degree p hPV hPE v
  have hx₀' : x₀ ≠ v := fun h => hx (Or.inl h.symm)
  have hx₁' : x₁ ≠ v := fun h => hx (Or.inr h.symm)
  have hd := hPort v hvX
  rw [if_neg hx] at hd
  rw [hEq] at hpd
  change G.subgraphDegree F v = 0 at hd
  simp [hv,hx₀',hx₁',hd] at hpd

end Flow8.SignedGraph

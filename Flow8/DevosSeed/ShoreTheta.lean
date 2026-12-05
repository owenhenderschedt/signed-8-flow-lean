import Flow8.DevosSeed.BridgeShore
import Flow8.DevosSeed.Theta

/-! Complete the geometric step in DeVos et al. §6.3. An unbalanced
cubic admissible graph contains either a negative loop or an
unbalanced theta. The bridgeless witness can lie inside a one-exit shore. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem bridgelessOn_of_shore_no_single_cut (S : Finset V)
    (hNo : ∀ T : Finset (LeftShore S), ((G.leftShoreGraph S).boundary T).card ≠ 1) :
    G.BridgelessOn (G.edgesInside Finset.univ S) := by
  intro e he
  let K := G.leftShoreGraph S
  let ea : G.LeftInternal S := ⟨e, (G.mem_edgesInside.mp he).2⟩
  have h := K.endpoints_reachable_of_no_single_cut hNo ea
  let incl : (K.underlyingOn {d | d ≠ ea}) →g
      (G.underlyingOn (↑((G.edgesInside Finset.univ S).erase e) : Set E)) :=
    { toFun := Subtype.val
      map_rel' := by
        rintro u v ⟨hn,d,hd,b,hu,hv⟩
        refine ⟨fun h => hn (Subtype.ext h),d.val,?_ ,b,
          congrArg Subtype.val hu,congrArg Subtype.val hv⟩
        apply Finset.mem_erase.mpr
        exact ⟨fun h => hd (Subtype.ext h),
          G.mem_edgesInside.mpr ⟨Finset.mem_univ _,d.property⟩⟩ }
  exact h.map incl

/-- If the edges of a concrete circuit lie on a shore, its vertices
also lie on that shore. -/
theorem circuitOn_vertices_subset_shore {S X : Finset V} {C : Finset E}
    (hC : G.CircuitOn C X) (h : C ⊆ G.edgesInside Finset.univ S) :
    X ⊆ S := by
  intro v hv
  have hd := hC.degree v hv
  let I := (C.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v)
  have hcard : I.card = 2 := hd
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < I.card from by omega)
  obtain ⟨haC,hav⟩ := Finset.mem_filter.mp ha
  have he : a.1 ∈ C := (Finset.mem_product.mp haC).1
  have hh := (G.mem_edgesInside.mp (h he)).2
  have hj : G.atVertex a ∈ S := by
    rcases a with ⟨e,b⟩
    cases b
    · exact hh.1
    · exact hh.2
  exact hav ▸ hj

theorem unbalancedTheta_or_negativeLoop_of_admissible_cubic
    (hconn : G.underlying.Connected) (hcub : G.Cubic) (hA : G.FlowAdmissible)
    (hu : ¬ G.BalancedOn Finset.univ) :
    G.UnbalancedThetaOn Finset.univ ∨ G.NegativeLoopOn Finset.univ := by
  classical
  by_cases hloop : G.NegativeLoopOn Finset.univ
  · exact Or.inr hloop
  left
  obtain ⟨S,hS,hcut,hc,hNo,hNot,hDegPair⟩ :=
    G.exists_unbalanced_bridgeless_shore hconn hcub hA hu
  let B := G.edgesInside Finset.univ S
  obtain ⟨C,X,hCA,hCirc,hCNo⟩ := G.exists_unbalanced_circuitOn B hNot
  have hXS : X ⊆ S := G.circuitOn_vertices_subset_shore hCirc hCA
  have hex : ∃ u ∈ X, ∃ v ∈ X, u ≠ v := by
    by_contra! hall
    apply hCNo
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    intro e he
    have hmem := (G.mem_edgesInside.mp (hCirc.inside he)).2
    have hp : ¬ G.negative e := fun hn =>
      hloop ⟨e,Finset.mem_univ _,hall _ hmem.1 _ hmem.2,hn⟩
    change 1 * G.sign e false + 1 * G.sign e true = 0
    simp only [one_mul]
    cases h₀ : G.outward e false <;> cases h₁ : G.outward e true
    · exact (hp (h₀.trans h₁.symm)).elim
    · simp [sign,h₀,h₁]
    · simp [sign,h₀,h₁]
    · exact (hp (h₀.trans h₁.symm)).elim
  obtain ⟨u,huX,v,hvX,huv⟩ := hex
  have hmax (w : V) : G.subgraphDegree B w ≤ 3 := by
    have h := G.subgraphDegree_mono (Finset.subset_univ B) w
    rwa [G.subgraphDegree_univ,hcub w] at h
  have hBr : G.BridgelessOn B := G.bridgelessOn_of_shore_no_single_cut S hNo
  have hw := hDegPair u (hXS huX) v (hXS hvX) huv
  rcases hw with h₃ | h₃
  · exact G.unbalancedThetaOn_mono (Finset.subset_univ B)
      (G.unbalancedThetaOn_of_cubic_vertex_on_circuit hmax hBr hCA hCirc hCNo huX h₃)
  · exact G.unbalancedThetaOn_mono (Finset.subset_univ B)
      (G.unbalancedThetaOn_of_cubic_vertex_on_circuit hmax hBr hCA hCirc hCNo hvX h₃)

end Flow8.SignedGraph

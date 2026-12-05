import Flow8.DevosSeed.DirectedPinning

namespace Flow8.SignedGraph

open DevosSeed

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- The distinct edges incident with an ordinary root, independently of
the chosen orientation. -/
noncomputable def ordinaryStar (v : V) : Finset E := rootStar G.ordinaryDigraph v

@[simp] theorem mem_ordinaryStar (v : V) (e : E) :
    e ∈ G.ordinaryStar v ↔ G.vertex e false = v ∨ G.vertex e true = v := by
  rw [ordinaryStar, mem_rootStar, mem_edges]
  cases h : G.outward e false
  · simp [ordinaryDigraph, ordinarySource, ordinaryTarget, h, or_comm]
  · simp [ordinaryDigraph, ordinarySource, ordinaryTarget, h]

theorem ordinaryStar_card_le_degree (v : V) : (G.ordinaryStar v).card ≤ G.degree v := by
  classical
  let I : Finset (E × Bool) := Finset.univ.filter (fun a => G.atVertex a = v)
  have hI : I.card = G.degree v := rfl
  have hembed (e : G.ordinaryStar v) : ∃ b : Bool, G.atVertex (e.val,b) = v := by
    rcases (G.mem_ordinaryStar v e.val).mp e.property with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let emb (e : G.ordinaryStar v) : I :=
    ⟨(e.val,(hembed e).choose), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hembed e).choose_spec⟩⟩
  have hinj : Function.Injective emb := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun x : I => x.val.1) h
  have hle := Fintype.card_le_of_injective emb hinj
  simpa only [Fintype.card_coe, hI] using hle

/-- Prescribe a nonzero, balanced value at every edge incident with a
loopless vertex of degree at most three. The ordinary graph admits such a
prescription whenever it admits a nowhere-zero flow in the first place. -/
theorem pinnedTwoThree_of_positive_hasBalancedTwoThree
    (hpos : ∀ e, ¬ G.negative e) (hbase : G.HasBalancedTwoThree)
    (v : V) (hdegree : G.degree v ≤ 3)
    (hloop : ∀ e, ¬ (G.vertex e false = v ∧ G.vertex e true = v))
    (p : E → ZMod 2 × ZMod 3)
    (hp : ∀ e, (G.vertex e false = v ∨ G.vertex e true = v) → p e ≠ 0)
    (hp0 : G.modularNet p v = 0) :
    ∃ f : E → ZMod 2 × ZMod 3, (∀ e, f e ≠ 0) ∧
      (∀ w, G.modularNet f w = 0) ∧
      ∀ e, (G.vertex e false = v ∨ G.vertex e true = v) → f e = p e := by
  classical
  obtain ⟨g,hgNZ,hg,_⟩ := hbase
  let D := G.ordinaryDigraph
  have hLoop : ∀ e ∈ edges D, ¬ (D.source e = v ∧ D.target e = v) := by
    intro e _ he
    apply hloop e
    cases h : G.outward e false
    · simpa [D,ordinaryDigraph,ordinarySource,ordinaryTarget,h,and_comm] using he
    · simpa [D,ordinaryDigraph,ordinarySource,ordinaryTarget,h] using he
  have hDegree : (rootStar D v).card ≤ 3 :=
    (G.ordinaryStar_card_le_degree v).trans hdegree
  have hFlow := (G.ordinaryDigraph_flow_iff hpos g).mpr hg
  have hpNZ : ∀ e ∈ rootStar D v, p e ≠ 0 :=
    fun e he => hp e ((G.mem_ordinaryStar v e).mp he)
  have hdiv : flow_divergence D p v = 0 := by
    change (∑ e ∈ (finite_outStar D v).toFinset, p e) -
      (∑ e ∈ (finite_inStar D v).toFinset, p e) = 0
    exact (G.modularNet_eq_ordinaryStarDiff hpos p v).symm.trans hp0
  obtain ⟨f,hf,hfNZ,hMatch⟩ := root_pinning D v hLoop hDegree g p hFlow
    (fun e _ => hgNZ e) hpNZ hdiv
  refine ⟨f, fun e => hfNZ e ((mem_edges D e).mpr (Set.mem_univ e)),
    (G.ordinaryDigraph_flow_iff hpos f).mp hf, ?_⟩
  intro e he
  exact hMatch e ((G.mem_ordinaryStar v e).mpr he)

/-- The ordinary rooted extension used in Lemma 6.5 of DeVos et al.
Every 2-edge-connected ordinary multigraph supports any admissible nonzero
prescription at a loopless vertex of degree at most three. -/
theorem pinnedTwoThree_of_positive_twoEdgeConnected
    (hpos : ∀ e, ¬ G.negative e)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card)
    (v : V) (hdegree : G.degree v ≤ 3)
    (hloop : ∀ e, ¬ (G.vertex e false = v ∧ G.vertex e true = v))
    (p : E → ZMod 2 × ZMod 3)
    (hp : ∀ e, (G.vertex e false = v ∨ G.vertex e true = v) → p e ≠ 0)
    (hp0 : G.modularNet p v = 0) :
    ∃ f : E → ZMod 2 × ZMod 3, (∀ e, f e ≠ 0) ∧
      (∀ w, G.modularNet f w = 0) ∧
      ∀ e, (G.vertex e false = v ∨ G.vertex e true = v) → f e = p e :=
  G.pinnedTwoThree_of_positive_hasBalancedTwoThree hpos
    (G.hasBalancedTwoThree_of_positive_twoEdgeConnected hpos hcut) v hdegree hloop p hp hp0

end Flow8.SignedGraph

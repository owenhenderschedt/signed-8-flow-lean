-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Logic.Relation
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsRel
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be a set of edge labels, let `U : Set α`,
and let `w` be an element of the quotient vertex type that is the codomain of the accepted
quotient-class map `identifyEndsMap G S`, induced by the equivalence relation `identifyEndsRel G S`.

Assume:

- `U` is nonempty.
- For every edge label `s ∈ S`, `G.source s ∈ U` if and only if `G.target s ∈ U`.
- For every vertex `v ∈ U`, `identifyEndsMap G S v = w`.

Then, for every original vertex `v : α`,
`identifyEndsMap G S v = w` if and only if `v ∈ U`.

The statement applies to an arbitrary edge-label set `S`; it introduces no assumptions about
parallel edges, flows, connectivity, `G-u`, or finite sums.
-/
theorem identifyEndsMap_fiber_eq_of_closed {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (U : Set α)
    (w :
      Quotient
        (Relation.EqvGen.setoid
          (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)))
    (hU : U.Nonempty)
    (hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U)
    (hw : ∀ v ∈ U, identifyEndsMap G S v = w) :
    ∀ v, identifyEndsMap G S v = w ↔ v ∈ U := by
  have hrel : ∀ {x y : α},
      (∃ e ∈ S, G.toGraph.IsLink e x y) → (x ∈ U ↔ y ∈ U) := by
    intro x y hxy
    rcases hxy with ⟨e, heS, hxy⟩
    have heE : e ∈ G.toGraph.edgeSet := hxy.edge_mem
    have hsourceTarget := G.isLink_source_target e heE
    rcases hxy.eq_and_eq_or_eq_and_eq hsourceTarget with h | h
    · rcases h with ⟨rfl, rfl⟩
      exact hclosed e heS
    · rcases h with ⟨rfl, rfl⟩
      exact (hclosed e heS).symm
  have hclosure : ∀ {x y : α},
      Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y) x y →
        (x ∈ U ↔ y ∈ U) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        exact hrel hxy
    | refl x =>
        exact Iff.rfl
    | symm x y hxy ih =>
        exact ih.symm
    | trans x y z hxy hyz ihxy ihyz =>
        exact ihxy.trans ihyz
  have heqv_collapse : ∀ {x y : α},
      Relation.EqvGen
          (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) x y →
        Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y) x y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        exact hxy
    | refl x =>
        exact Relation.EqvGen.refl x
    | symm x y hxy ih =>
        exact Relation.EqvGen.symm _ _ ih
    | trans x y z hxy hyz ihxy ihyz =>
        exact Relation.EqvGen.trans _ _ _ ihxy ihyz
  have hquot : ∀ x y : α,
      identifyEndsMap G S x = identifyEndsMap G S y ↔
        Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y) x y := by
    intro x y
    constructor
    · intro hxy
      change
        Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) x =
          Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) y at hxy
      exact heqv_collapse (Quot.eqvGen_exact hxy)
    · intro hxy
      change
        Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) x =
          Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) y
      exact Quot.eqvGen_sound (Relation.EqvGen.rel x y hxy)
  rcases hU with ⟨u, hu⟩
  intro v
  constructor
  · intro hv
    have hvu : identifyEndsMap G S v = identifyEndsMap G S u :=
      hv.trans (hw u hu).symm
    exact (hclosure ((hquot v u).mp hvu)).mpr hu
  · intro hv
    exact hw v hv

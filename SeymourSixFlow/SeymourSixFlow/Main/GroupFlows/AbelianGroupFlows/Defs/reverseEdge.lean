-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Combinatorics.Graph.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let e : β be an edge label;
DecidableEq β may be required for the pointwise comparison of edge labels.

Then reverseEdge G e is the FiniteDirectedMultigraph α β whose underlying Graph is copied from G:
(reverseEdge G e).toGraph = G.toGraph, so vertexSet and edgeSet are identical to those of G, and
vertexSet_finite and edgeSet_finite are copied from G. The source and target maps agree with those
of G except at the chosen edge: the source of e in reverseEdge G e is G.target e and the target of e
is G.source e, while for every e' ≠ e the source and target equal those of G. The field
isLink_source_target of reverseEdge G e holds by undirected Graph.IsLink symmetry
(Graph.IsLink.symm): G.toGraph.IsLink e (G.source e) (G.target e) implies G.toGraph.IsLink e
(G.target e) (G.source e). No new incidence representation is introduced.

This construction is only the reversed digraph. It does not negate flow values and does not include
preservation of A-flow, nowhere-zero, or k-flow.
-/
def reverseEdge {α β : Type*} [DecidableEq β]
    (G : FiniteDirectedMultigraph α β) (e : β) :
    FiniteDirectedMultigraph α β where
  toGraph := G.toGraph
  source := fun e' ↦ if e' = e then G.target e else G.source e'
  target := fun e' ↦ if e' = e then G.source e else G.target e'
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite
  isLink_source_target := by
    intro e' he'
    split_ifs with h
    · subst h
      exact Graph.IsLink.symm (G.isLink_source_target e' he')
    · exact G.isLink_source_target e' he'

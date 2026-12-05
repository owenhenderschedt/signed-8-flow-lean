-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Combinatorics.Graph.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G with vertex type V and global edge-label type E, EdgePath G is
the type of finite edge-labelled vertex sequences consisting of a list of vertices v₀, …, vₙ and a
list of edge labels e₀, …, eₙ₋₁ with exactly one more vertex than edge label. For every i < n, the
underlying graph of G satisfies Graph.IsLink eᵢ vᵢ vᵢ₊₁. This step condition is
orientation-agnostic: because Graph.IsLink is symmetric, either ordering of the two consecutive
endpoints is allowed, independently of G's stored source and target functions. The edge entries are
the global labels of G, so distinct parallel edges remain distinct path data rather than being
identified by their endpoints. A loop is a valid step when vᵢ = vᵢ₊₁, and no condition requires the
first and last vertices to be different; hence coincident endpoints, including a zero-edge or closed
sequence when the length and step conditions hold, are allowed. The carrier records these finite
vertex and edge sequences without introducing a second graph type or any connectivity hypothesis.
-/
def EdgePath {α β : Type*} (G : FiniteDirectedMultigraph α β) :=
  {p : List α × List β //
    p.1.length = p.2.length + 1 ∧
      (∀ v ∈ p.1, v ∈ G.toGraph.vertexSet) ∧
        (∀ e ∈ p.2, e ∈ G.toGraph.edgeSet) ∧
          (p.2.zip (p.1.zip p.1.tail)).Forall
            (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2)}

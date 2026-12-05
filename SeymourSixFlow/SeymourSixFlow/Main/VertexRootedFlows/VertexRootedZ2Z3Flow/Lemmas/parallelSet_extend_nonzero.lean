-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every edge set S ⊆ β, and
every function f : β → ZMod 3, assume IsParallelSet(G, S), IsAFlow(contractEdgeSet(G, S), f), and
IsNowhereZero(contractEdgeSet(G, S), f). Then there exists a function g : β → ZMod 3 such that:

- for every retained edge e ∈ G.toGraph.edgeSet \ S, one has g(e) = f(e);
- IsAFlow(G, g);
- S ⊆ support(g);
- IsNowhereZero(G, g).

Thus the nowhere-zero ZMod 3-flow on the canonical contraction can be extended across the parallel
edge set S to a nowhere-zero ZMod 3-flow on G, with every edge of S receiving a nonzero value.
-/
lemma parallelSet_extend_nonzero {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hS : IsParallelSet G S) (f : β → ZMod 3)
    (hf : IsAFlow (contractEdgeSet G S) f)
    (hfnz : IsNowhereZero (contractEdgeSet G S) f) :
    ∃ g : β → ZMod 3,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧ S ⊆ support g ∧ IsNowhereZero G g := by
  have hcard : 3 ≤ Fintype.card (ZMod 3) := by
    simp
  exact exists_nonzero_flow_extension_on_parallel_set G S hS hcard f hf hfnz

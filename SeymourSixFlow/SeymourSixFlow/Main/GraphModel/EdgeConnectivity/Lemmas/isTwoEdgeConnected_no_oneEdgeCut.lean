-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Data.Set.Card
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.IsOneEdgeCut
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.IsTwoEdgeConnected
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.cutEdges
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every `FiniteDirectedMultigraph α β` `G`, if `IsTwoEdgeConnected G` holds, then no edge is a
one-edge cut:

`IsTwoEdgeConnected G → ∀ e : β, ¬ IsOneEdgeCut G e`.

Here `IsOneEdgeCut G e` retains the committed source-exact meaning: there are nonempty, disjoint
vertex sets `V1` and `V2` whose union is the vertex set of the underlying `Graph` of `G`, and
`cutEdges G V1 V2 = {e}`. Thus the conclusion is only the one-way exclusion of singleton cuts. It
preserves the standing finite directed multigraph model, including loops and parallel edges, and
does not add a connectivity hypothesis, reinterpret zero-edge cuts, or assert a converse.
-/
theorem isTwoEdgeConnected_no_oneEdgeCut {α β : Type*}
    (G : FiniteDirectedMultigraph α β) :
    IsTwoEdgeConnected G → ∀ e : β, ¬ IsOneEdgeCut G e := by
  intro h₂ e h₁
  rcases h₁ with ⟨V1, V2, hV1, hV2, hdisj, hunion, hcut⟩
  have hcard : 2 ≤ (cutEdges G V1 V2).ncard :=
    h₂ V1 V2 hV1 hV2 hdisj hunion
  rw [hcut, Set.ncard_singleton] at hcard
  omega

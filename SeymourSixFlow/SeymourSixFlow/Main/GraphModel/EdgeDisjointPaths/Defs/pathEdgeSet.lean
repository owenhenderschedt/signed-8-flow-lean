-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Data.Finset.Dedup
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G and an EdgePath p over G, pathEdgeSet p is the finite set (a
Finset of G's global edge labels) consisting exactly of the edge labels occurring in p's edge-label
sequence. Thus membership means that the label is traversed somewhere by p. Distinct parallel edges
remain distinct elements because the set is formed from the global edge-label type rather than from
endpoint pairs; if the same label occurs more than once, the Finset records it once as a support
set. A traversed loop contributes its global edge label in the same way as any other traversed edge,
and the construction does not use the stored orientation or impose any connectivity assumption.
-/
noncomputable def pathEdgeSet {α β : Type*}
    {G : FiniteDirectedMultigraph α β} (p : EdgePath G) : Finset β := by
  classical
  exact p.1.2.toFinset

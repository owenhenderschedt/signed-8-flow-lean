-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Data.Finset.Dedup
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G and an EdgePath p over G, pathVertexSet p is the finite set (a
Finset of G's vertices) consisting exactly of the vertices in p's stored vertex sequence. It
includes every intermediate vertex and explicitly includes the first and last vertices of the
sequence, so both path endpoints belong to the set even when they coincide; in that case the common
endpoint is present once as a Finset element. In particular, the zero-edge case still includes its
endpoint because the EdgePath vertex sequence contains the endpoint required by the carrier, and a
closed path includes its common start/end vertex. The construction follows the orientation-agnostic
vertex sequence of EdgePath and introduces no connectivity assumption or SimpleGraph path
representation.
-/
noncomputable def pathVertexSet {α β : Type*}
    {G : FiniteDirectedMultigraph α β} (p : EdgePath G) : Finset α := by
  classical
  let hne : p.1.1 ≠ [] := by
    intro h
    have hlen := p.2.1
    simp [h] at hlen
  exact insert (p.1.1.head hne)
    (insert (p.1.1.getLast hne) p.1.1.toFinset)

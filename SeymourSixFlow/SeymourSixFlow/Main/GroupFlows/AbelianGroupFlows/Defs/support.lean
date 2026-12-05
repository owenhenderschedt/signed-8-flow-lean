-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.Notation.Support
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let β and A be types, with A equipped with a zero, and let f : β → A be a function on the global
edge type.

Then support f is Function.support f, the set of points of β at which f is nonzero: { e : β | f e ≠
0 }. This matches the paper's operator supp.

The definition is a thin wrapper of Function.support. It does not intersect with a graph edge set
and does not require conservation of values at vertices.
-/
def support {β A : Type*} [Zero A] (f : β → A) : Set β :=
  Function.support f

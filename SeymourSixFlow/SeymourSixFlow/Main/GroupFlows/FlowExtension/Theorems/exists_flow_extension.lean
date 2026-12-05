-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Prelude
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.exists_balanced_flow_extension
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.isAFlow_iff_flow_divergence_eq_zero
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α, β, and A be types, let G : FiniteDirectedMultigraph α β, let S : Set β be an arbitrary set of
global edge labels, and let A carry an AddCommGroup structure. For every function f : β → A
satisfying IsAFlow (contractEdgeSet G S) f, there exists a function g : β → A such that g agrees
with f on every retained edge label of the contraction (equivalently, for every e ∈
G.toGraph.edgeSet \ S, g e = f e) and IsAFlow G g holds. The set S is arbitrary; no parallel-set,
nowhere-zero, path, connectivity, or induction hypothesis or conclusion is part of this interface.
-/
theorem exists_flow_extension {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (S : Set β) (f : β → A)
    (hf : IsAFlow (contractEdgeSet G S) f) :
    ∃ g : β → A,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧ IsAFlow G g := by
  rcases exists_balanced_flow_extension G S f hf with
    ⟨g, hg_agree, hg_div⟩
  refine ⟨g, hg_agree, ?_⟩
  exact (isAFlow_iff_flow_divergence_eq_zero G g).mpr hg_div

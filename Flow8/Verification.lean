import Flow8.Paper
import Lean.Elab.Command

/-! Check both the public types and the complete axiom dependency
sets. Run `lake build Flow8.Verification`. -/

universe u

example : Flow8.EightFlowTheorem.{u} := Flow8.eightFlow
example : Flow8.ThreeConnectedEight.{u} := Flow8.threeConnectedEight
example : Flow8.DeVosBalancedSix.{u} := Flow8.deVosBalancedSix

open Lean Elab Command in
run_cmd do
  for d in [``Flow8.eightFlow, ``Flow8.signedGraph_has_nowhereZero_8_flow,
    ``Flow8.deVosBalancedSix, ``Flow8.signedGraph_has_balanced_two_three,
    ``Flow8.threeConnectedEight,
    ``Flow8.SignedGraph.remaining_component_extension,
    ``Flow8.SignedGraph.cut_piece_extension,
    ``Flow8.Assembly.chain_end_single,
    ``Flow8.Assembly.chain_path_values,
    ``Flow8.DevosSeed.LinkageObstruction.subcubicOrderedPairs] do
    let axioms ← Lean.collectAxioms d
    for a in axioms do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "{d} depends on nonstandard axiom {a}"

#print axioms Flow8.eightFlow
#print axioms Flow8.signedGraph_has_nowhereZero_8_flow
#print axioms Flow8.deVosBalancedSix
#print axioms Flow8.signedGraph_has_balanced_two_three
#print axioms Flow8.DevosSeed.LinkageObstruction.subcubicOrderedPairs
#print axioms Flow8.threeConnectedEight
#print axioms Flow8.SignedGraph.remaining_component_extension
#print axioms Flow8.SignedGraph.cut_piece_extension
#print axioms Flow8.Assembly.chain_end_single
#print axioms Flow8.Assembly.chain_path_values

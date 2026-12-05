import Flow8.Manuscript
import Flow8.CRT
import Flow8.DeVosReduction
import Flow8.PartitionAssembly
import Flow8.RoutedWiring

namespace Flow8

universe u

/-- The manuscript's signed 8-flow theorem, conditional only on the
    separately published balanced modular-flow theorem of DeVos et al.
    That premise is stated exactly in `Flow8.DeVosBalancedSix`; it is not
    declared as an axiom. -/
theorem eightFlow_of_deVos (hDeVos : DeVosBalancedSix.{u}) : EightFlowTheorem.{u} := by
  apply eightFlow_of_deVos_and_unbalanced_assembly hDeVos
  intro V E _ _ _ G hconn hC hA P hPn hmax hU
  exact G.hasFlow_assemble_partition hmax.1 hDeVos hconn hC hA hPn hU
    (fun other hInv hNe => G.exists_remainder_wiring_and_oracle hmax.1 hmax hPn hconn
      hDeVos other hInv hNe)

/-- Direct formulation for a finite signed multigraph in any fixed
    bidirection, including loops and parallel edges. -/
theorem signedGraph_has_nowhereZero_8_flow_of_deVos
    (hDeVos : DeVosBalancedSix.{u})
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (hA : G.FlowAdmissible) : G.HasFlow 8 :=
  eightFlow_of_deVos hDeVos V E G hA


/-- It suffices to provide the published seed theorem on connected cubics. -/
theorem eightFlow_of_deVosConnectedCubic
    (hDeVos : DeVosConnectedCubic.{u}) : EightFlowTheorem.{u} :=
  eightFlow_of_deVos (deVosBalancedSix_of_connectedCubic hDeVos)

end Flow8

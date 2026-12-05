import Flow8.DevosSeed.LLZPositiveBridge

/-! Switching preserves every premise and every target in the minimal
bad-watering argument. Thus minimum negative support may be chosen
without changing the established structural conclusions. -/
namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem switchBool_involutive (t : V → Bool) : (G.switchBool t).switchBool t = G := by
  rw [G.switchBool_comp]
  have h : (fun v => Bool.xor (t v) (t v)) = fun _ => false := by
    funext v
    exact Bool.xor_self _
  rw [h,G.switchBool_false]

private def switchUnit (t : V → Bool) (v : V) : ℤ := if t v then -1 else 1

private theorem switchUnit_values (t : V → Bool) (v : V) :
    switchUnit t v = 1 ∨ switchUnit t v = -1 := by
  unfold switchUnit
  split <;> simp

theorem switchBool_compatible_iff (t : V → Bool) (s : V → ℤ) (e : E) :
    (G.switchBool t).compatible s e ↔ G.compatible (fun v => s v * switchUnit t v) e := by
  rw [G.switchBool_eq_switchBy]
  unfold compatible
  change (s (G.vertex e false) * (G.switchBy (switchUnit t)).sign e false +
      s (G.vertex e true) * (G.switchBy (switchUnit t)).sign e true = 0) ↔ _
  rw [G.sign_switchBy _ (switchUnit_values t),G.sign_switchBy _ (switchUnit_values t)]
  simp only [mul_assoc]

theorem switchBool_compatibleInside (t : V → Bool) (s : V → ℤ)
    (A : Finset E) (X : Finset V) :
    (G.switchBool t).compatibleInside A X s =
      G.compatibleInside A X (fun v => s v * switchUnit t v) := by
  classical
  ext e
  change e ∈ (G.edgesInside A X).filter ((G.switchBool t).compatible s) ↔ _
  simp only [compatibleInside,Finset.mem_filter,G.switchBool_compatible_iff]

theorem balancedOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).BalancedOn A ↔ G.BalancedOn A := by
  have hf (H : SignedGraph V E) (h : (H.switchBool t).BalancedOn A) : H.BalancedOn A := by
    obtain ⟨s,hs,hp⟩ := h
    exact ⟨(fun v => s v * switchUnit t v),fun v => unit_mul (hs v) (switchUnit_values t v),
      fun e he => (H.switchBool_compatible_iff t s e).mp (hp e he)⟩
  refine ⟨hf G,fun h => hf (G.switchBool t) ?_⟩
  rwa [G.switchBool_involutive]

theorem circuitOn_switchBool_iff (t : V → Bool) (C : Finset E) (X : Finset V) :
    (G.switchBool t).CircuitOn C X ↔ G.CircuitOn C X :=
  ⟨fun h => ⟨h.nonempty,h.inside,h.connected,h.degree⟩,
    fun h => ⟨h.nonempty,h.inside,h.connected,h.degree⟩⟩

theorem flowAdmissibleOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).FlowAdmissibleOn A ↔ G.FlowAdmissibleOn A := by
  rw [G.switchBool_eq_switchBy]
  refine ⟨?_,?_⟩
  · rintro ⟨x,hx,hxA⟩
    exact ⟨x,(G.isFlow_switchBy_iff _ (switchUnit_values t) x).mp hx,hxA⟩
  · rintro ⟨x,hx,hxA⟩
    exact ⟨x,(G.isFlow_switchBy_iff _ (switchUnit_values t) x).mpr hx,hxA⟩

theorem ShrubberyOn.switchBool {G : SignedGraph V E} {A : Finset E}
    (h : G.ShrubberyOn A) (t : V → Bool) : (G.switchBool t).ShrubberyOn A := by
  refine ⟨h.subcubic,?_,?_,?_⟩
  · intro B hB hC
    exact (G.flowAdmissibleOn_switchBool_iff t B).mpr (h.cubic_admissible B hB hC)
  · intro B X s hB hConn hX hs hComp
    rw [G.switchBool_compatibleInside]
    exact h.density B X (fun v => s v * switchUnit t v) hB hConn hX
      (fun v => unit_mul (hs v) (switchUnit_values t v))
      (fun e he => (G.switchBool_compatible_iff t s e).mp (hComp e he))
  · intro C X hC hCir hFour hBal
    exact h.no_balanced_four C X hC ((G.circuitOn_switchBool_iff t C X).mp hCir) hFour
      ((G.balancedOn_switchBool_iff t C).mp hBal)

theorem shrubberyOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).ShrubberyOn A ↔ G.ShrubberyOn A := by
  refine ⟨fun h => ?_,fun h => h.switchBool t⟩
  simpa only [G.switchBool_involutive] using h.switchBool t

theorem switchBool_negative_loop_iff (t : V → Bool) (e : E)
    (he : G.vertex e false = G.vertex e true) :
    (G.switchBool t).negative e ↔ G.negative e := by
  unfold switchBool negative
  dsimp only
  rw [he]
  cases t (G.vertex e true) <;> cases G.outward e false <;> cases G.outward e true <;> decide

theorem negativeLoopOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).NegativeLoopOn A ↔ G.NegativeLoopOn A := by
  refine ⟨?_,?_⟩
  · rintro ⟨e,he,hh,hn⟩
    exact ⟨e,he,hh,(G.switchBool_negative_loop_iff t e hh).mp hn⟩
  · rintro ⟨e,he,hh,hn⟩
    exact ⟨e,he,hh,(G.switchBool_negative_loop_iff t e hh).mpr hn⟩

theorem noPositiveLoopsOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).NoPositiveLoopsOn A ↔ G.NoPositiveLoopsOn A :=
  ⟨fun h e he hl => (G.switchBool_negative_loop_iff t e hl).mp (h e he hl),
    fun h e he hl => (G.switchBool_negative_loop_iff t e hl).mpr (h e he hl)⟩

theorem unbalancedThetaOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).UnbalancedThetaOn A ↔ G.UnbalancedThetaOn A := by
  refine ⟨?_,?_⟩
  · rintro ⟨C,X,hC,hCir,hNeg,u,v,p,hu,hv,hn,hV,hE,hp,hX⟩
    exact ⟨C,X,hC,(G.circuitOn_switchBool_iff t C X).mp hCir,
      fun h => hNeg ((G.balancedOn_switchBool_iff t C).mpr h),
      u,v,p,hu,hv,hn,hV,hE,hp,hX⟩
  · rintro ⟨C,X,hC,hCir,hNeg,u,v,p,hu,hv,hn,hV,hE,hp,hX⟩
    exact ⟨C,X,hC,(G.circuitOn_switchBool_iff t C X).mpr hCir,
      fun h => hNeg ((G.balancedOn_switchBool_iff t C).mp h),
      u,v,p,hu,hv,hn,hV,hE,hp,hX⟩

theorem wateringWitnessOn_switchBool_iff (t : V → Bool) (A : Finset E) :
    (G.switchBool t).WateringWitnessOn A ↔ G.WateringWitnessOn A := by
  unfold WateringWitnessOn
  rw [G.unbalancedThetaOn_switchBool_iff,G.negativeLoopOn_switchBool_iff]

theorem wateringTargetAllowed_switchBool_iff (s : V → Bool) (A : Finset E)
    (t : Option (ZMod 2)) :
    WateringTargetAllowed (G.switchBool s).WateringWitnessOn A t ↔
      WateringTargetAllowed G.WateringWitnessOn A t := by
  cases t with
  | none => exact Iff.rfl
  | some p => exact G.wateringWitnessOn_switchBool_iff s A

theorem WateringTargetOn.switchBool {G : SignedGraph V E} {A : Finset E} {t : Option (ZMod 2)}
    (h : G.WateringTargetOn A t) (s : V → Bool) : (G.switchBool s).WateringTargetOn A t := by
  obtain ⟨w,hw⟩ := h
  rw [G.switchBool_eq_switchBy]
  refine ⟨w.switchBy G (switchUnit s) (switchUnit_values s),fun p hp => ?_⟩
  change (G.switchBy (switchUnit s)).negativeParityOn w.binarySupport = p
  exact (G.negativeParityOn_switchBy _ _ (w.even_binarySupport G)).trans (hw p hp)

theorem wateringTargetOn_switchBool_iff (s : V → Bool) (A : Finset E) (t : Option (ZMod 2)) :
    (G.switchBool s).WateringTargetOn A t ↔ G.WateringTargetOn A t := by
  refine ⟨fun h => ?_,fun h => h.switchBool s⟩
  simpa only [G.switchBool_involutive] using h.switchBool s

theorem MinimalBadWatering.switchBool {G : SignedGraph V E} {A : Finset E} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t) (s : V → Bool) :
    (G.switchBool s).MinimalBadWatering (G.switchBool s).WateringWitnessOn A t := by
  refine ⟨h.shrubbery.switchBool s,(G.noPositiveLoopsOn_switchBool_iff s A).mpr h.no_positive_loops,
    (G.wateringTargetAllowed_switchBool_iff s A t).mpr h.allowed,
    fun h' => h.bad ((G.wateringTargetOn_switchBool_iff s A t).mp h'),?_⟩
  intro B hBA t' ht
  exact (h.smaller B hBA t' ((G.wateringTargetAllowed_switchBool_iff s B t').mp ht)).switchBool s

theorem noDisjointUnbalancedCircuitsOn_switchBool_iff (s : V → Bool) (A : Finset E) :
    (G.switchBool s).NoDisjointUnbalancedCircuitsOn A ↔ G.NoDisjointUnbalancedCircuitsOn A := by
  have hT (K : SignedGraph V E) (h : K.NoDisjointUnbalancedCircuitsOn A) :
      (K.switchBool s).NoDisjointUnbalancedCircuitsOn A := by
    intro C X D Y hCA hDA hC hD hnC hnD hDis
    exact h C X D Y hCA hDA
      ((K.circuitOn_switchBool_iff s C X).mp hC) ((K.circuitOn_switchBool_iff s D Y).mp hD)
      (fun h => hnC ((K.balancedOn_switchBool_iff s C).mpr h))
      (fun h => hnD ((K.balancedOn_switchBool_iff s D).mpr h)) hDis
  refine ⟨fun h => ?_,hT G⟩
  simpa only [G.switchBool_involutive] using hT (G.switchBool s) h

/-- A bad watering and the no-packing condition can be moved together
to a minimum signature. -/
theorem MinimalBadWatering.exists_minimum_signature
    {G : SignedGraph V E} {A : Finset E} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hNo : G.NoDisjointUnbalancedCircuitsOn A) :
    ∃ s : V → Bool, (G.switchBool s).MinimalBadWatering (G.switchBool s).WateringWitnessOn A t ∧
      (G.switchBool s).IsMinimumSignatureOn A ∧
      (G.switchBool s).NoDisjointUnbalancedCircuitsOn A := by
  obtain ⟨s,hs⟩ := G.exists_isMinimumSignatureOn A
  exact ⟨s,h.switchBool s,hs,(G.noDisjointUnbalancedCircuitsOn_switchBool_iff s A).mpr hNo⟩

end Flow8.SignedGraph

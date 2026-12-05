import Flow8.DevosSeed.CircularCrossings
import Flow8.DevosSeed.LLZCycle

/-! A circular frame with no weak linkage and noninterlacing attachments
is an ordered boundary. -/

namespace Flow8.DevosSeed.LinkageObstruction.CircularFrame

open Set Flow8.SignedGraph Flow8.DevosSeed.CircleInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} (C : CircularFrame G)

omit [Fintype V] [DecidableEq V] in
/-- The graph's off-frame edge set is the complement of the indexed edges. -/
theorem coe_offFrame_eq :
    (↑((Finset.univ : Finset E) \ C.edgeSupport) : Set E) =
      {e | ∀ j, C.e j ≠ e} := by
  ext e
  simp [CircularFrame.edgeSupport]

/-- Any terminal positions on the frame must alternate when the prescribed
pairs cannot be weakly linked. -/
noncomputable def toOrderedBoundary {k : ℕ} {T : PairTerminals V k}
    (hT : Function.Injective T) (hMem : ∀ i, T i ∈ C.vertexSupport)
    (hNo : ¬ HasWeakTwoLinks G Finset.univ T)
    (hNI : NonInterlacing (fun i => (G.underlyingOn
        (↑((Finset.univ : Finset E) \ C.edgeSupport) : Set E)).connectedComponentMk (C.v i))) :
    OrderedBoundary G T := by
  classical
  have hPos (i : Fin k × Bool) : ∃ j, C.v j = T i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hMem i)
    exact ⟨j,hj⟩
  choose pos hpos using hPos
  have hinj : Function.Injective pos := fun a b h =>
    hT ((hpos a).symm.trans ((congrArg C.v h).trans (hpos b)))
  have hEq : C.v ∘ pos = T := funext hpos
  refine {
    length := C.n
    vertexAt := C.v
    edgeAt := C.e
    vertexDistinct := C.inj_v
    edgeDistinct := C.inj_e
    step := C.step
    position := pos
    positionDistinct := hinj
    terminalAt := hpos
    alternate := alternating_of_common_circle_no_weakLinks G Finset.univ C.v C.e pos
      C.inj_e hinj (fun _ => Finset.mem_univ _) C.step (hEq ▸ hNo)
    nonInterlacing := ?_
  }
  rw [C.coe_offFrame_eq] at hNI
  exact hNI

end Flow8.DevosSeed.LinkageObstruction.CircularFrame

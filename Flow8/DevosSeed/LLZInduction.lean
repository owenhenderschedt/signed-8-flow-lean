import Flow8.DevosSeed.LLZContraction
import Flow8.DevosSeed.LLZCycle

/-! The maximal partial-contraction step of the multi-pair linkage
argument. The score counts distinct marked vertices, not terminal
indices: the two unplaced terminals can initially share a fiber with
other terminals. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

/-- Add a new final pair without renumbering the existing marked ends. -/
def initialPairs {k : ℕ} (T : PairTerminals V (k + 1)) : PairTerminals V k :=
  fun a => T (a.1.castSucc,a.2)

theorem initialPairs_injective {k : ℕ} {T : PairTerminals V (k + 1)}
    (hT : Function.Injective T) : Function.Injective (initialPairs T) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h' := hT h
  exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h')) (congrArg (fun p : Fin (k + 1) × Bool => p.2) h')

theorem no_initial_weakLinks {A : Finset E} {k : ℕ} {T : PairTerminals V (k + 1)}
    (h : ¬ HasWeakTwoLinks G A T) : ¬ HasWeakTwoLinks G A (initialPairs T) := by
  rintro ⟨i,j,hij,p,q,hp,hq,hA,hB,hDis⟩
  exact h ⟨i.castSucc,j.castSucc,fun eq => hij (Fin.castSucc_injective _ eq),p,q,hp,hq,hA,hB,hDis⟩

/-- Candidate for the induction step. Existing pairs are on the marked
circle at degree-two vertices. Other endpoints of the full terminal
family may not yet have degree two, lie on the circle or be distinct. -/
structure PartialPairMinor (A : Finset E) {k : ℕ} (T : PairTerminals V (k + 1)) where
  vertexCount : ℕ
  owner : V → Fin vertexCount
  ownerOnto : Function.Surjective owner
  retained : Finset E
  contraction : G.SupportContraction A owner retained
  twoConnected : Linkage.TwoConnected (quotientBy G owner retained).underlying
  initialDegree : ∀ a, (quotientBy G owner retained).degree (owner (initialPairs T a)) = 2
  subcubic : ∀ v, (quotientBy G owner retained).degree v ≤ 3
  unmarkedDegree : ∀ v, (∀ a, owner (T a) ≠ v) → (quotientBy G owner retained).degree v = 3
  boundary : OrderedBoundary (quotientBy G owner retained) (owner ∘ initialPairs T)

/-- The induction hypothesis supplies an admissible initial candidate. -/
def PartialPairMinor.ofInitial {A : Finset E} {k : ℕ} {T : PairTerminals V (k + 1)}
    (M : OrderedPairMinor G A (initialPairs T)) : PartialPairMinor G A T where
  vertexCount := M.vertexCount
  owner := M.owner
  ownerOnto := M.ownerOnto
  retained := M.retained
  contraction := ⟨M.retainedSub,M.deletedInternal,M.connectedFiber⟩
  twoConnected := M.twoConnected
  initialDegree := M.terminalDegree
  subcubic := by
    intro v
    by_cases ht : ∃ a, M.owner (initialPairs T a) = v
    · obtain ⟨a,ha⟩ := ht
      rw [← ha,M.terminalDegree]
      omega
    · rw [M.otherDegree v (fun a h => ht ⟨a,h⟩)]
  unmarkedDegree := fun v hv => M.otherDegree v (fun a => hv (a.1.castSucc,a.2))
  boundary := M.boundary

namespace PartialPairMinor

variable {G} {A : Finset E} {k : ℕ} {T : PairTerminals V (k + 1)}
variable (M : PartialPairMinor G A T)

abbrev H := quotientBy G M.owner M.retained

/-- The image of the terminal labels, without multiplicity. -/
def markedImage : Finset (Fin M.vertexCount) :=
  Finset.univ.image (M.owner ∘ T)

/-- The image vertices on the marked circle whose degree is two. This
notion is well-defined even before the full terminal map is injective. -/
noncomputable def goodVertices : Finset (Fin M.vertexCount) := by
  classical
  exact M.markedImage.filter (fun v => M.H.degree v = 2 ∧
    ∃ i : Fin M.boundary.length, M.boundary.vertexAt i = v)

noncomputable def score : ℕ := M.goodVertices.card

theorem score_le : M.score ≤ Fintype.card (Fin (k + 1) × Bool) := by
  classical
  unfold score goodVertices markedImage
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ)

theorem exists_maximal (h : Nonempty (PartialPairMinor G A T)) :
    ∃ M : PartialPairMinor G A T, ∀ N : PartialPairMinor G A T, N.score ≤ M.score := by
  classical
  let P := fun n => ∃ M : PartialPairMinor G A T, M.score = n
  let B := Fintype.card (Fin (k + 1) × Bool)
  letI : DecidablePred P := Classical.decPred _
  obtain ⟨M⟩ := h
  have hM : P M.score := ⟨M,rfl⟩
  obtain ⟨F,hF⟩ : P (Nat.findGreatest P B) := Nat.findGreatest_spec M.score_le hM
  exact ⟨F,fun N => hF ▸ Nat.le_findGreatest N.score_le (show P N.score from ⟨N,rfl⟩)⟩

/-- Claim 6.2 for the entire terminal family, including the last pair. -/
theorem no_vertexDisjointTwoLinks [Fintype V] [DecidableEq V] [DecidableEq E]
    (h : ¬ HasWeakTwoLinks G A T) :
    ¬ HasVertexDisjointTwoLinks M.H Finset.univ (M.owner ∘ T) :=
  fun hf => h (SupportContraction.weakLinks_of_vertexDisjointTwoLinks G M.contraction hf)

theorem all_marked_of_saturated (h : Fintype.card (Fin (k + 1) × Bool) ≤ M.score) :
    Function.Injective (M.owner ∘ T) ∧
    ∀ a, M.H.degree (M.owner (T a)) = 2 ∧
      ∃ i : Fin M.boundary.length, M.boundary.vertexAt i = M.owner (T a) := by
  classical
  have hSub : M.goodVertices ⊆ M.markedImage := Finset.filter_subset _ _
  have hMark : M.markedImage.card ≤ Fintype.card (Fin (k + 1) × Bool) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hCard : M.markedImage.card = Fintype.card (Fin (k + 1) × Bool) :=
    le_antisymm hMark (h.trans (Finset.card_le_card hSub))
  have hEq : M.goodVertices = M.markedImage :=
    Finset.eq_of_subset_of_card_le hSub (hMark.trans h)
  have hInj : Set.InjOn (M.owner ∘ T) (↑(Finset.univ : Finset (Fin (k + 1) × Bool)) : Set _) :=
    Finset.card_image_iff.mp (hCard.trans Finset.card_univ.symm)
  refine ⟨fun a b hab => hInj (Finset.mem_univ a) (Finset.mem_univ b) hab,?_⟩
  intro a
  have hMember : M.owner (T a) ∈ M.markedImage :=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  rw [← hEq] at hMember
  exact (Finset.mem_filter.mp hMember).2

/-- Once the maximal boundary score is saturated, the induction
conclusion follows. The alternation needed for the enlarged family
comes from actual disjoint links on the boundary circle. -/
noncomputable def complete [Fintype V] [DecidableEq V] [DecidableEq E]
    (hNo : ¬ HasWeakTwoLinks G A T)
    (h : Fintype.card (Fin (k + 1) × Bool) ≤ M.score) : OrderedPairMinor G A T := by
  classical
  obtain ⟨hInj,hAll⟩ := M.all_marked_of_saturated h
  choose pos hPos using (fun a => (hAll a).2)
  have hPosInj : Function.Injective pos := fun a b he =>
    hInj ((hPos a).symm.trans ((congrArg M.boundary.vertexAt he).trans (hPos b)))
  have hNoH : ¬ HasWeakTwoLinks M.H Finset.univ (M.owner ∘ T) := by
    intro hWeak
    apply M.no_vertexDisjointTwoLinks hNo
    exact vertexDisjointTwoLinks_of_weakLinks M.H hInj
      (fun v => by rw [M.H.subgraphDegree_univ_structure]; exact M.subcubic v)
      (fun a => by rw [M.H.subgraphDegree_univ_structure]; exact (hAll a).1.le) hWeak
  have hTT : M.boundary.vertexAt ∘ pos = M.owner ∘ T := funext hPos
  refine {
    vertexCount := M.vertexCount
    owner := M.owner
    ownerOnto := M.ownerOnto
    retained := M.retained
    retainedSub := M.contraction.retained_subset
    deletedInternal := M.contraction.deletedInternal
    connectedFiber := M.contraction.connectedFiber
    twoConnected := M.twoConnected
    terminalDegree := fun a => (hAll a).1
    otherDegree := M.unmarkedDegree
    boundary := {
      length := M.boundary.length
      vertexAt := M.boundary.vertexAt
      edgeAt := M.boundary.edgeAt
      vertexDistinct := M.boundary.vertexDistinct
      edgeDistinct := M.boundary.edgeDistinct
      step := M.boundary.step
      position := pos
      positionDistinct := hPosInj
      terminalAt := hPos
      alternate := ?_
      nonInterlacing := M.boundary.nonInterlacing
    }
  }
  exact alternating_of_common_circle_no_weakLinks M.H Finset.univ
    M.boundary.vertexAt M.boundary.edgeAt pos M.boundary.edgeDistinct hPosInj
    (fun _ => Finset.mem_univ _) M.boundary.step (hTT ▸ hNoH)

end PartialPairMinor

universe u

/-- The remaining induction goal: every partial boundary with a maximal
score can be completed. This is left as an explicit proof premise,
not a declared theorem. -/
def AllMaximalPartialMinorsSaturate : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E) (k : ℕ) (T : PairTerminals V (k + 1)),
    2 ≤ k → Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    Function.Injective T → ¬ HasWeakTwoLinks G A T →
    ∀ M : PartialPairMinor G A T, (∀ N : PartialPairMinor G A T, N.score ≤ M.score) →
    Fintype.card (Fin (k + 1) × Bool) ≤ M.score

/-- The reduction to the two-pair base case and the one-step saturation
problem. All maximality and induction bookkeeping is internal to Lean. -/
theorem multiplePairs_of_twoPair_of_saturate (hBase : SeymourThomassenTwoPair.{u})
    (hStep : AllMaximalPartialMinorsSaturate.{u}) : LuLuoZhangMultiplePairs.{u} := by
  classical
  intro V E _ _ _ G A k
  induction k with
  | zero => intro T hk; omega
  | succ k ih =>
    intro T hk hG hT hN
    by_cases h2 : k < 2
    · have he : k = 1 := by omega
      subst k
      exact hBase V E G A T hG hT hN
    · have hK : 2 ≤ k := Nat.le_of_not_gt h2
      obtain ⟨M⟩ := ih (initialPairs T) hK hG (initialPairs_injective hT) (no_initial_weakLinks G hN)
      obtain ⟨N,hNmax⟩ := PartialPairMinor.exists_maximal ⟨PartialPairMinor.ofInitial G M⟩
      exact ⟨N.complete hN (hStep V E G A k T hK hG hT hN N hNmax)⟩

end Flow8.DevosSeed.LinkageObstruction

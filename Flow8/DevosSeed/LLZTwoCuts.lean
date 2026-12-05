import Flow8.DevosSeed.LLZInduction

/-! The two-cut invariant in LLZ Claim 6.3 is a statement about labels:
before Claim 6.4, two different labels can still occupy one vertex.
The cut identity and interval argument below keep that distinction. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

variable {V E W : Type*} [Fintype V] [DecidableEq V] (G : SignedGraph V E)

/-- Each two-edge shore contains two different terminal labels or
consists of just one marked vertex. -/
def TerminalRichTwoCuts (A : Finset E) {k : ℕ} (T : PairTerminals V k) : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → (G.boundaryOn A X).card = 2 →
    (∃ a b, a ≠ b ∧ T a ∈ X ∧ T b ∈ X) ∨ ∃ a, X = {T a}

/-- Pulling back a quotient shore preserves its cut, its marked labels,
and the singleton exception. -/
theorem SupportContraction.terminalRichTwoCuts_quotient [Fintype W] [DecidableEq W]
    {A R : Finset E} {owner : V → W} (h : G.SupportContraction A owner R)
    (hOnto : Function.Surjective owner) {k : ℕ} {T : PairTerminals V k}
    (hRich : TerminalRichTwoCuts G A T) :
    TerminalRichTwoCuts (quotientBy G owner R) Finset.univ (owner ∘ T) := by
  classical
  intro X hX hP hCut
  let Y := SupportContraction.pullbackShore owner X
  have hY (v : V) : v ∈ Y ↔ owner v ∈ X := SupportContraction.mem_pullbackShore owner X v
  have hYN : Y.Nonempty := by
    obtain ⟨x,hx⟩ := hX
    obtain ⟨v,hv⟩ := hOnto x
    exact ⟨v,(hY v).mpr (hv.symm ▸ hx)⟩
  have hYP : Y ≠ Finset.univ := by
    intro hYeq
    apply hP
    apply Finset.eq_univ_of_forall
    intro w
    obtain ⟨v,hv⟩ := hOnto w
    exact hv ▸ (hY v).mp (hYeq.symm ▸ Finset.mem_univ v)
  have hYC : (G.boundaryOn A Y).card = 2 := by
    rw [← h.card_boundary_pullback X]
    exact hCut
  rcases hRich Y hYN hYP hYC with ⟨a,b,hab,ha,hb⟩ | ⟨a,ha⟩
  · exact Or.inl ⟨a,b,hab,(hY _).mp ha,(hY _).mp hb⟩
  · right
    refine ⟨a,?_⟩
    ext w
    obtain ⟨v,rfl⟩ := hOnto w
    constructor
    · intro hw
      have hv := (hY _).mpr hw
      rw [ha] at hv
      exact Finset.mem_singleton.mpr (congrArg owner (Finset.mem_singleton.mp hv))
    · intro hw
      have hz : owner v = owner (T a) := Finset.mem_singleton.mp hw
      have hTA : T a ∈ Y := ha.symm ▸ Finset.mem_singleton_self _
      exact hz.symm ▸ (hY _).mp hTA

section Boundary
variable {G}

variable [Fintype E] [DecidableEq E] {k : ℕ} {T : PairTerminals V k}
variable (B : OrderedBoundary G T)

/-- The component label after removing all perimeter edge IDs. -/
def OrderedBoundary.detourLabel :=
  (G.underlyingOn {e | ∀ i, B.edgeAt i ≠ e}).connectedComponentMk

/-- The shore obtained by saturating a nonwrapping interval using
components after the perimeter is removed. -/
noncomputable def OrderedBoundary.detourShore (a b : Fin B.length) : Finset V :=
  intervalShore B.vertexAt B.detourLabel a b

theorem OrderedBoundary.detourShore_boundary_le {a b : Fin B.length} (hab : a ≤ b)
    (hEq : B.detourLabel (B.vertexAt a) = B.detourLabel (B.vertexAt b))
    (hExt : ∀ i, B.detourLabel (B.vertexAt i) = B.detourLabel (B.vertexAt a) → InArc a b i) :
    (G.boundary (B.detourShore a b)).card ≤ 2 := by
  classical
  have h := G.intervalShore_boundary_subset B.vertexAt B.detourLabel B.edgeAt hab hEq
    hExt B.nonInterlacing B.step ∅ ?_
  · simpa only [OrderedBoundary.detourShore,Finset.card_empty,Nat.add_zero] using
      G.intervalShore_boundary_card_le B.vertexAt B.detourLabel B.edgeAt a b ∅ h
  · intro e _ he
    left
    by_cases heq : G.vertex e false = G.vertex e true
    · exact congrArg B.detourLabel heq
    · apply SimpleGraph.ConnectedComponent.sound
      exact (show (G.underlyingOn {e | ∀ i, B.edgeAt i ≠ e}).Adj
        (G.vertex e false) (G.vertex e true) from ⟨heq,e,he,false,rfl,rfl⟩).reachable

/-- A nontrivial closed boundary interval with extremal component
endpoints cannot saturate to a proper shore containing at most one
terminal label, once the two-cut invariant is known. -/
theorem OrderedBoundary.detourShore_not_one_terminal {m : ℕ} {U : PairTerminals V m}
    (hRich : TerminalRichTwoCuts G Finset.univ U)
    (hCut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ (G.boundary X).card)
    {a b : Fin B.length} (hab : a < b)
    (hEq : B.detourLabel (B.vertexAt a) = B.detourLabel (B.vertexAt b))
    (hExt : ∀ i, B.detourLabel (B.vertexAt i) = B.detourLabel (B.vertexAt a) → InArc a b i)
    (hProper : ∃ i, ¬ InArc a b i)
    (hOne : ∀ a' b', U a' ∈ B.detourShore a b → U b' ∈ B.detourShore a b → a' = b') :
    False := by
  classical
  let X := B.detourShore a b
  have hNon : 2 ≤ X.card :=
    intervalShore_card_ge_two B.vertexAt B.detourLabel hab B.vertexDistinct
  have hN : X.Nonempty := Finset.card_pos.mp (by omega)
  have hP : X ≠ Finset.univ := by
    intro he
    obtain ⟨i,hi⟩ := hProper
    have hiX : B.vertexAt i ∈ X := he.symm ▸ Finset.mem_univ _
    apply hi
    exact (hit_iff_inArc (B.detourLabel ∘ B.vertexAt) hEq hExt B.nonInterlacing).mp
      ((mem_intervalShore B.vertexAt B.detourLabel a b _).mp hiX)
  have hLe := B.detourShore_boundary_le hab.le hEq hExt
  have hGe := hCut X hN hP
  have hCard : (G.boundaryOn Finset.univ X).card = 2 := by
    change (G.boundary X).card = 2
    exact le_antisymm hLe hGe
  rcases hRich X hN hP hCard with ⟨i,j,hij,hi,hj⟩ | ⟨i,hi⟩
  · exact hij (hOne i j hi hj)
  · rw [hi,Finset.card_singleton] at hNon
    omega

end Boundary
end Flow8.DevosSeed.LinkageObstruction

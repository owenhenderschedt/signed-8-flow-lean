import Flow8.DevosSeed.StructureCircuits
import Flow8.DevosSeed.WateringParity
import Flow8.CutPieceParitySeed

/-! The signed parity criterion for balance, with a concrete multigraph
support. This is the bridge from a switching obstruction to a circuit. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} (G : SignedGraph V E)

abbrev ParityWalk (A : Finset E) :=
  CutPiece.Walk (fun e => G.vertex e false) (fun e => G.vertex e true)
    G.negative₂ (fun e => e ∈ A)

theorem parityWalk_of_underlying_walk (A : Finset E) {u v : V}
    (p : (G.underlyingOn (↑A : Set E)).Walk u v) :
    ∃ b : ZMod 2, G.ParityWalk A u v b := by
  induction p with
  | nil => exact ⟨0, .nil _⟩
  | @cons u v w adj p ih =>
    obtain ⟨_, e, he, j, h₁, h₂⟩ := adj
    obtain ⟨b, hb⟩ := ih
    have hstep : G.ParityWalk A u v (G.negative₂ e) := by
      cases j
      · have h₀ : G.ParityWalk A (G.vertex e false) (G.vertex e true) (G.negative₂ e) :=
          .forward e he
        change G.vertex e true = v at h₂
        rwa [h₁, h₂] at h₀
      · have h₀ : G.ParityWalk A (G.vertex e true) (G.vertex e false) (G.negative₂ e) :=
          .backward e he
        change G.vertex e false = v at h₂
        rwa [h₁, h₂] at h₀
    exact ⟨_, hstep.append hb⟩

private theorem compatible_of_vertex_bits (e : E) (p q : ZMod 2)
    (h : q = p + G.negative₂ e) :
    (if p = 0 then (1 : Int) else -1) * G.sign e false +
      (if q = 0 then (1 : Int) else -1) * G.sign e true = 0 := by
  fin_cases p <;> fin_cases q <;>
    cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;>
    simp [negative₂, sign, h₀, h₁] at h ⊢
  all_goals first | exact (one_ne_zero h).elim | exact (zero_ne_one h).elim | decide

private theorem bits_unique_of_no_odd_closed (A : Finset E)
    (hno : ∀ v, ¬ G.ParityWalk A v v 1) {u v : V} {b c : ZMod 2}
    (hb : G.ParityWalk A u v b) (hc : G.ParityWalk A u v c) : b = c := by
  by_contra hne
  have h1 : b + c = 1 := by
    fin_cases b <;> fin_cases c <;> first | contradiction | decide
  have hw := hb.append hc.reverse
  rw [h1] at hw
  exact hno _ hw

/-- A signed graph is switchable to all-positive if every closed walk
has even negative parity. Loops and parallel edges are retained. -/
theorem balancedOn_of_no_odd_closed_walk [DecidableEq V] (A : Finset E)
    (hno : ∀ v, ¬ G.ParityWalk A v v 1) : G.BalancedOn A := by
  classical
  let H := G.underlyingOn (↑A : Set E)
  let r (v : V) := (H.connectedComponentMk v).out
  have hr (v : V) : H.Reachable (r v) v :=
    SimpleGraph.ConnectedComponent.exact (H.connectedComponentMk v).out_eq
  have hp (v : V) : ∃ b, G.ParityWalk A (r v) v b :=
    G.parityWalk_of_underlying_walk A (hr v).some
  let bit (v : V) := (hp v).choose
  let s (v : V) := if bit v = 0 then (1 : Int) else -1
  refine ⟨s, fun v => by unfold s; split <;> simp, ?_⟩
  intro e he
  let u := G.vertex e false
  let v := G.vertex e true
  have hR : r u = r v := by
    by_cases hnn : u = v
    · rw [hnn]
    · have hadj : H.Adj u v := ⟨hnn, e, he, false, rfl, rfl⟩
      exact congrArg (fun c : H.ConnectedComponent => c.out)
        (SimpleGraph.ConnectedComponent.sound hadj.reachable)
  have hU : G.ParityWalk A (r u) u (bit u) := (hp u).choose_spec
  have hV : G.ParityWalk A (r v) v (bit v) := (hp v).choose_spec
  have hE : G.ParityWalk A u v (G.negative₂ e) := .forward e he
  have hPath : G.ParityWalk A (r v) v (bit u + G.negative₂ e) := hR ▸ hU.append hE
  have hB := G.bits_unique_of_no_odd_closed A hno hV hPath
  exact G.compatible_of_vertex_bits e (bit u) (bit v) hB

variable [Fintype E] [DecidableEq V]

/-- A nonzero signed parity vector is the indicator of an even edge
selection with odd negative cardinality. -/
theorem odd_even_support_of_parity_vector (A : Finset E) (x : E → ZMod 2)
    (hout : ∀ e ∉ A, x e = 0)
    (hnet : ∀ v, (∑ e, CutPiece.inc₂ (G.vertex e false) (G.vertex e true) v * x e) = 0)
    (hpar : (∑ e, G.negative₂ e * x e) = 1) :
    ∃ C ⊆ A, (∀ v, Even (G.subgraphDegree C v)) ∧ Odd (G.negCount C) := by
  classical
  let C := Finset.univ.filter (fun e => x e ≠ 0)
  have hx : (fun e => if e ∈ C then (1 : ZMod 2) else 0) = x := by
    funext e
    by_cases hh : x e = 0
    · simp [C, hh]
    · have hu : x e = 1 := two_eq_one_of_ne_zero _ hh
      simp [C, hu]
  have hsub : C ⊆ A := by
    intro e he
    by_contra q
    exact (Finset.mem_filter.mp he).2 (hout e q)
  refine ⟨C, hsub, ?_, ?_⟩
  · intro v
    have h := G.netTwo_indicator C v
    rw [hx, G.supportDegree_eq_subgraphDegree] at h
    have hEq : G.netTwo x v = ∑ e, CutPiece.inc₂ (G.vertex e false) (G.vertex e true) v * x e := by
      unfold netTwo
      apply Finset.sum_congr rfl
      intro e _
      simp [CutPiece.inc₂, add_mul, ite_mul]
    exact ZMod.natCast_eq_zero_iff_even.mp (h.symm.trans (hEq.trans (hnet v)))
  · have hEq : G.negativeParityOn C = ∑ e, G.negative₂ e * x e := by
      rw [G.negativeParityOn_eq_sum]
      unfold C
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hh : x e = 0
      · simp [hh]
      · have hu : x e = 1 := two_eq_one_of_ne_zero _ hh
        simp [hu, negative₂, negative]
    rw [hpar] at hEq
    by_contra hn
    have he := Nat.not_odd_iff_even.mp hn
    have hz : G.negativeParityOn C = 0 := he.natCast_zmod_two
    exact one_ne_zero (hEq.symm.trans hz)

/-- Every switching obstruction contains an even support of odd negative
cardinality, even when the underlying graph is disconnected. -/
theorem exists_odd_even_support_of_unbalanced (A : Finset E) (hA : ¬ G.BalancedOn A) :
    ∃ C ⊆ A, (∀ v, Even (G.subgraphDegree C v)) ∧ Odd (G.negCount C) := by
  classical
  have hW : ∃ v, G.ParityWalk A v v 1 := by
    by_contra h
    exact hA (G.balancedOn_of_no_odd_closed_walk A (fun v hv => h ⟨v, hv⟩))
  obtain ⟨v, hv⟩ := hW
  obtain ⟨x, hout, hnet, hpar⟩ := hv.parity_vector
  have hNet (w : V) :
      (∑ e, CutPiece.inc₂ (G.vertex e false) (G.vertex e true) w * x e) = 0 := by
    rw [hnet]
    unfold CutPiece.inc₂
    split <;> decide
  exact G.odd_even_support_of_parity_vector A x hout hNet hpar

theorem exists_oddCircuit_of_unbalanced [Fintype V] (A : Finset E)
    (hd : ∀ v, G.subgraphDegree A v ≤ 3) (hA : ¬ G.BalancedOn A) :
    ∃ C ⊆ A, ∃ X, G.OddCircuitOn C X := by
  obtain ⟨B, hBA, hBE, hBO⟩ := G.exists_odd_even_support_of_unbalanced A hA
  obtain ⟨C, hCB, X, hC⟩ := G.exists_oddCircuit_of_even_support B
    (fun v => (G.subgraphDegree_mono hBA v).trans (hd v)) hBE hBO
  exact ⟨C, hCB.trans hBA, X, hC⟩

end Flow8.SignedGraph

import Flow8.ConcreteAssembly
import Flow8.TerminalCycles

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

private abbrev QuotientCycle (a : G.QuotientPort hP) :=
  TerminalCycles.TerminalCycle (G.quotientEdgeSwap hP) (G.quotientPieceMate hP) a

private def cycleNext (n i : Nat) : Nat := if i + 1 = n then 0 else 2 * i + 2

private theorem cycleNext_lt {n : Nat} (hn : 0 < n) (i : Fin n) :
    cycleNext n i.val < 2 * n := by
  have hi := i.isLt
  unfold cycleNext
  split <;> omega

private theorem cycleMateStep {a : G.QuotientPort hP} (cycle : G.QuotientCycle hP a)
    (i : Fin cycle.halfLength) :
    cycle.port (cycleNext cycle.halfLength i.val) =
      G.quotientPieceMate hP (cycle.port (2 * i.val + 1)) := by
  by_cases h : i.val + 1 = cycle.halfLength
  · rw [cycleNext, if_pos h, show 2 * i.val + 1 = 2 * cycle.halfLength - 1 by omega]
    exact cycle.closes.symm
  · rw [cycleNext, if_neg h]
    refine (cycle.follows (2 * i.val + 1) (by have := i.isLt; omega)).trans (if_neg ?_)
    omega

private theorem cycle_find_mate_index {n j : Nat} (hn : 0 < n) (hj : j < 2 * n) :
    ∃ i : Fin n, j = 2 * i.val + 1 ∨ j = cycleNext n i.val := by
  by_cases hp : j % 2 = 1
  · refine ⟨⟨j / 2, by omega⟩, Or.inl ?_⟩
    change j = 2 * (j / 2) + 1
    omega
  · by_cases h0 : j = 0
    · refine ⟨⟨n - 1, by omega⟩, Or.inr ?_⟩
      change j = cycleNext n (n - 1)
      rw [cycleNext, if_pos (show n - 1 + 1 = n by omega), h0]
    · refine ⟨⟨(j - 2) / 2, by omega⟩, Or.inr ?_⟩
      change j = cycleNext n ((j - 2) / 2)
      rw [cycleNext, if_neg (show (j - 2) / 2 + 1 ≠ n by omega)]
      omega

private theorem cycle_edge_same_block {a : G.QuotientPort hP}
    (cycle : G.QuotientCycle hP a) (i : Nat) (hi : i < 2 * cycle.halfLength) :
    ∃ j, j < 2 * cycle.halfLength ∧ cycle.port j = G.quotientEdgeSwap hP (cycle.port i) ∧
      j / 2 = i / 2 := by
  by_cases hp : i % 2 = 0
  · have hn : i + 1 < 2 * cycle.halfLength := by omega
    exact ⟨i + 1, hn, (cycle.follows i hn).trans (if_pos hp), by omega⟩
  · let j := i - 1
    have hsucc : j + 1 = i := by dsimp [j]; omega
    have hj : j % 2 = 0 := by dsimp [j]; omega
    have heq := cycle.follows j (by rwa [hsucc])
    rw [hsucc, if_pos hj] at heq
    exact ⟨j, by dsimp [j]; omega, by rw [heq, G.quotientEdgeSwap_involutive],
      by dsimp [j]; omega⟩

/-- If every part is a double, the quotient is one alternating cycle.
The heavy/light closing rule is applied at its cyclic wrap. -/
theorem hasFlow_of_all_double_parts
    (hconn : G.underlying.Connected) (hPn : P.Nonempty)
    (hAll : ∀ i : G.PartIndex P, G.IsDoublePart (P := P) i)
    (hDouble : ∀ a : G.QuotientPort hP, G.IsDoublePart (P := P) (G.portOwner hP a) →
      Assembly.Double (G.realizesPortPair hP a (G.quotientPieceMate hP a))) :
    G.HasFlow 8 := by
  classical
  obtain ⟨s, hs⟩ := hPn
  obtain ⟨q⟩ := G.nonempty_localPort hP ⟨s, hs⟩ hconn (Sum.inl ⟨s, hs⟩)
  have hmate_ne (a : G.QuotientPort hP) : G.quotientPieceMate hP a ≠ a :=
    fun h => (G.quotientPieceMate_fixed_iff hP a).mp h (hAll _)
  obtain ⟨cycle⟩ := TerminalCycles.exists_terminalCycle _ _
    (G.quotientEdgeSwap_involutive hP) (G.quotientPieceMate_involutive hP)
    (G.quotientEdgeSwap_ne hP) hmate_ne q.val
  let n := cycle.halfLength
  have hn : 0 < n := cycle.positive
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : n = 1 := by omega
    have he := cycle.follows 0 (by change 1 < 2 * n; omega)
    have he' : cycle.port 1 = G.quotientEdgeSwap hP (cycle.port 0) := he
    have hc := cycle.closes
    change G.quotientPieceMate hP (cycle.port (2 * n - 1)) = cycle.port 0 at hc
    rw [hn1] at hc
    change G.quotientPieceMate hP (cycle.port 1) = cycle.port 0 at hc
    rw [he'] at hc
    have ho := congrArg (G.portOwner hP) hc
    rw [G.quotientPieceMate_owner] at ho
    exact G.quotientEdgeSwap_owner_ne hP _ ho
  let hit (a : G.QuotientPort hP) : Prop :=
    ∃ j, j < 2 * n ∧ cycle.port j = a
  have hit_edge (a : G.QuotientPort hP) (ha : hit a) : hit (G.quotientEdgeSwap hP a) := by
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, hp, _⟩ := G.cycle_edge_same_block hP cycle i hi
    exact ⟨j, hj, hp⟩
  have hit_mate (a : G.QuotientPort hP) (ha : hit a) : hit (G.quotientPieceMate hP a) := by
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨k, hk | hk⟩ := cycle_find_mate_index hn hi
    · have hm := G.cycleMateStep hP cycle k
      rw [hk]
      exact ⟨cycleNext n k.val, cycleNext_lt hn k, hm⟩
    · have hm := G.cycleMateStep hP cycle k
      rw [hk, hm, G.quotientPieceMate_involutive]
      exact ⟨2 * k.val + 1, by have := k.isLt; omega, rfl⟩
  have allHit : ∀ a, hit a := by
    apply G.all_quotientPorts_of_step_closed hP hconn hit
      ⟨cycle.port 0, 0, by omega, rfl⟩ hit_edge
    intro a b hab ha
    rcases G.doublePort_eq_or_mate hP a (hAll _) b hab with rfl | rfl
    · exact ha
    · exact hit_mate a ha
  let L := List.ofFn (fun i : Fin n =>
    G.realizesPortPair hP (cycle.port (2 * i.val + 1)) (cycle.port (cycleNext n i.val)))
  have alldouble : ∀ A ∈ L, Assembly.Double A := by
    intro A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    rw [G.cycleMateStep hP cycle i]
    exact hDouble _ (hAll _)
  have hL : L.length = n := List.length_ofFn
  have hclosed : ∃ z, Assembly.chain L z z := by
    cases hls : L with
    | nil =>
      rw [hls] at hL
      simp at hL
      omega
    | cons u rest =>
      cases rest with
      | nil =>
        rw [hls] at hL
        simp at hL
        omega
      | cons v rest =>
        exact Assembly.chain_closed u v rest (hls ▸ alldouble)
  obtain ⟨z, hz⟩ := hclosed
  obtain ⟨x, hx0, hxn, hxs⟩ := (Assembly.chain_indexed_iff L z z).mp hz
  have hxN : x n = z := hL ▸ hxn
  have hPiece (k : Fin n) :
      G.realizesPortPair hP (cycle.port (2 * k.val + 1)) (cycle.port (cycleNext n k.val))
        (x k.val) (x (k.val + 1)) := by
    have h := hxs k.val (by rw [hL]; exact k.isLt)
    dsimp only [L] at h
    rw [List.getElem_ofFn] at h
    exact h
  choose ix hIx hPort using allHit
  let label (a : G.QuotientPort hP) := x (ix a / 2)
  have hval (j : Nat) (hj : j < 2 * n) (a : G.QuotientPort hP) (ha : cycle.port j = a) :
      label a = x (j / 2) := by
    have hi := cycle.distinct (ix a) j (hIx a) hj ((hPort a).trans ha.symm)
    simp [label, hi]
  have agree (a : G.QuotientPort hP) : label (G.quotientEdgeSwap hP a) = label a := by
    obtain ⟨j, hj, hb, hblock⟩ := G.cycle_edge_same_block hP cycle (ix a) (hIx a)
    rw [hPort a] at hb
    rw [hval j hj _ hb, hblock]
  apply G.hasFlow_of_port_assignment hP label agree
  intro i
  obtain ⟨r⟩ := G.nonempty_localPort hP ⟨s, hs⟩ hconn i
  obtain ⟨k, hk⟩ := cycle_find_mate_index hn (hIx r.val)
  let a := cycle.port (2 * k.val + 1)
  let b := cycle.port (cycleNext n k.val)
  have hab : b = G.quotientPieceMate hP a := G.cycleMateStep hP cycle k
  have haOwner : G.portOwner hP a = i := by
    rcases hk with hl | hr
    · have hh := hPort r.val
      rw [hl] at hh
      exact (congrArg (G.portOwner hP) hh).trans r.property
    · have hh := hPort r.val
      rw [hr] at hh
      have hB : G.portOwner hP b = i := (congrArg (G.portOwner hP) hh).trans r.property
      rw [hab, G.quotientPieceMate_owner] at hB
      exact hB
  have haVal : label a = x k.val := by
    have h := hval (2 * k.val + 1) (by have := k.isLt; omega) a rfl
    rwa [show (2 * k.val + 1) / 2 = k.val by omega] at h
  have hbVal : label b = x (k.val + 1) := by
    have h := hval (cycleNext n k.val) (cycleNext_lt hn k) b rfl
    by_cases hp : k.val + 1 = n
    · rw [cycleNext, if_pos hp, Nat.zero_div, hx0] at h
      rwa [hp, hxN]
    · rw [cycleNext, if_neg hp, show (2 * k.val + 2) / 2 = k.val + 1 by omega] at h
      exact h
  obtain ⟨f, hf, hfa, hfb⟩ := hPiece k
  refine ⟨f, haOwner ▸ hf, ?_⟩
  intro u hu
  rcases G.doublePort_eq_or_mate hP a (hAll _) u (hu.trans haOwner.symm) with rfl | hq
  · exact hfa.trans haVal.symm
  · rw [hq.trans hab.symm]
    exact hfb.trans hbVal.symm

/-- The case of a partition without any terminal is fully discharged by
the cyclic assembly. -/
theorem hasFlow_of_no_terminal_parts
    (hconn : G.underlying.Connected) (hPn : P.Nonempty)
    (hNoTerminal : ¬ Nonempty (G.TerminalPort hP))
    (hDouble : ∀ a : G.QuotientPort hP, G.IsDoublePart (P := P) (G.portOwner hP a) →
      Assembly.Double (G.realizesPortPair hP a (G.quotientPieceMate hP a))) :
    G.HasFlow 8 :=
  G.hasFlow_of_all_double_parts hP hconn hPn
    (G.all_quotientParts_double_of_no_terminal hP hPn hconn hNoTerminal) hDouble

end Flow8.SignedGraph

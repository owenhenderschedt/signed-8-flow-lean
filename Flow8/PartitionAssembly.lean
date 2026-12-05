import Flow8.CycleAssembly
import Flow8.ForestWiring
import Flow8.Single
import Flow8.DoubleLocal
import Flow8.LightLight

namespace Flow8.SignedGraph

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

/-- Apply the single cut-piece lemma to the corresponding quotient terminal. -/
theorem single_at_quotient_terminal (hconn : G.underlying.Connected) (hC : G.Cubic)
    (hA : G.FlowAdmissible)
    (a : G.TerminalPort hP) (ha : ¬ G.IsRemainderPart (P := P) (G.portOwner hP a.val))
    (s : Int) (hs : Light s) :
    ∃ f, G.LocalFlow (↑(G.part P (G.portOwner hP a.val)) : Set V) 8 f ∧
      f a.val.val.1 = s := by
  classical
  cases h : G.portOwner hP a.val with
  | inr c => exact (ha (h.symm ▸ trivial)).elim
  | inl S =>
    have hn : ¬ G.IsDoublePart (P := P) (G.portOwner hP a.val) :=
      (G.quotientPieceMate_fixed_iff hP a.val).mp a.property
    have hn' : (G.boundary S.val).card ≠ 2 := by
      intro h2
      apply hn
      rw [h]
      exact h2
    have hp := hP.1 S.val S.property
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hp.1.2.2.resolve_right hn')
    let p : G.LocalPort hP (Sum.inl S) := ⟨a.val, h⟩
    have heq : (G.portEquivBoundary hP (Sum.inl S) p).val = a.val.val.1 := rfl
    have hin : a.val.val.1 ∈ G.boundary S.val :=
      heq ▸ (G.portEquivBoundary hP (Sum.inl S) p).property
    have he' : a.val.val.1 = e := by simpa [he] using hin
    have hcut : G.boundary S.val = {a.val.val.1} := he'.symm ▸ he
    exact Flow8.CutPiece.single_extension G S.val hconn hC hA hp _ hcut s hs

/-- The two local double cut-piece lemmas give exactly the two-directional
transfer relation used in the quotient argument. -/
theorem double_at_quotient_pair (hmod : DeVosBalancedSix.{u})
    (hconn : G.underlying.Connected) (hC : G.Cubic)
    (hUnbal : ∀ S ∈ P, ¬ ∃ s, G.SwitchesPositive S s)
    (a : G.QuotientPort hP) (ha : G.IsDoublePart (P := P) (G.portOwner hP a)) :
    Assembly.Double (G.realizesPortPair hP a (G.quotientPieceMate hP a)) := by
  classical
  cases h : G.portOwner hP a with
  | inr c =>
    have ha' : G.IsDoublePart (P := P) (Sum.inr c) := h ▸ ha
    exact ha'.elim
  | inl S =>
    have hsize' : G.IsDoublePart (P := P) (Sum.inl S) := by rwa [← h]
    have hsize : (G.boundary S.val).card = 2 := hsize'
    have hp := hP.1 S.val S.property
    let b := G.quotientPieceMate hP a
    have hb : G.portOwner hP b = Sum.inl S := (G.quotientPieceMate_owner hP a).trans h
    let i : G.LocalPort hP (Sum.inl S) := ⟨a, h⟩
    let j : G.LocalPort hP (Sum.inl S) := ⟨b, hb⟩
    let p := G.portEquivBoundary hP (Sum.inl S) i
    let q := G.portEquivBoundary hP (Sum.inl S) j
    have hneq : p ≠ q := by
      intro he
      have hij := (G.portEquivBoundary hP (Sum.inl S)).injective he
      have hab : a = b := congrArg Subtype.val hij
      exact (G.quotientPieceMate_fixed_iff hP a).mp hab.symm ha
    have hSmall := G.cutPiece_leftShore_connected S.val hconn hp
    have hBorders (X : Finset V) (hX : X.Nonempty) (hXS : X ⊂ S.val) :
        3 ≤ (G.boundary X).card := G.small_shore_strict_boundary_ge_three hconn hp hX hXS
    constructor
    · intro s hs
      obtain ⟨x, hx, hxs, hLt⟩ := G.local_extension_light_light S.val hmod hSmall hBorders
        (G.double_port_equiv S.val hsize p q hneq) s hs
      exact ⟨x b.val.1, hLt, x, h.symm ▸ hx, hxs, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨x, hx, hxt, hLs⟩ := G.local_extension_light_light S.val hmod hSmall hBorders
          (G.double_port_equiv S.val hsize q p hneq.symm) t ht
        exact ⟨x a.val.1, hLs, x, h.symm ▸ hx, rfl, hxt⟩
      · intro s t hs ht
        obtain ⟨x, hx, hxt, hxs⟩ := G.cutPiece_double_mixed S.val hmod hconn hC hp hsize
          (hUnbal S.val S.property) q p hneq.symm t s ht hs
        exact ⟨x, h.symm ▸ hx, hxs, hxt⟩
      · intro s t hs ht
        obtain ⟨x, hx, hxs, hxt⟩ := G.cutPiece_double_mixed S.val hmod hconn hC hp hsize
          (hUnbal S.val S.property) p q hneq s t hs ht
        exact ⟨x, h.symm ▸ hx, hxs, hxt⟩

/-- Assemble all cut-pieces and remainders. The last input is precisely the
construction of the H/L/D wiring and its local extension oracle. -/
theorem hasFlow_assemble_partition (hmod : DeVosBalancedSix.{u})
    (hconn : G.underlying.Connected) (hC : G.Cubic) (hA : G.FlowAdmissible)
    (hPn : P.Nonempty) (hUnbal : ∀ S ∈ P, ¬ ∃ s, G.SwitchesPositive S s)
    (hWiring : ∀ (other : G.TerminalPort hP → G.TerminalPort hP),
      (∀ a, other (other a) = a) → (∀ a, other a ≠ a) →
      ∃ W : G.RemainderWiring hP other, G.RemainderOracle hP W.heavy W.fixedAllowed) :
    G.HasFlow 8 := by
  classical
  have hDouble := G.double_at_quotient_pair hP hmod hconn hC hUnbal
  by_cases ht : Nonempty (G.TerminalPort hP)
  · obtain ⟨other, path, hInv, hNe, hEnd, hCov, hDisj⟩ :=
      G.exists_quotient_terminal_decomposition hP hconn ht
    obtain ⟨W, hOracle⟩ := hWiring other hInv hNe
    exact G.hasFlow_from_remainder_wiring hP other path hInv hNe hEnd hCov hDisj
      W hOracle (G.single_at_quotient_terminal hP hconn hC hA) hDouble
  · exact G.hasFlow_of_no_terminal_parts hP hconn hPn ht hDouble

end Flow8.SignedGraph

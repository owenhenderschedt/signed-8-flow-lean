import Flow8.Partition
import Flow8.TerminalChains
import Flow8.Assembly
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.EquivFin

/-! The quotient of the maximal cut-piece partition at the level of
edge ends. This keeps the original edge identities and the two ends of
every inter-part edge, so the alternating paths remain valid for
multigraphs. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

/-- The unique part that contains a vertex. -/
noncomputable def partLabel (v : V) : G.PartIndex P :=
  Classical.choose (G.part_exists_unique hP v)

theorem partLabel_mem (v : V) : v ∈ G.part P (G.partLabel hP v) :=
  (Classical.choose_spec (G.part_exists_unique hP v)).1

theorem partLabel_eq_iff {i : G.PartIndex P} {v : V} :
    G.partLabel hP v = i ↔ v ∈ G.part P i := by
  constructor
  · intro he
    exact he ▸ G.partLabel_mem hP v
  · intro hv
    exact ((Classical.choose_spec (G.part_exists_unique hP v)).2 i hv).symm

/-- An end of an edge that goes between different parts of the partition. -/
abbrev QuotientPort :=
  {a : Incidence E // G.partLabel hP (G.atVertex a) ≠ G.partLabel hP (G.atVertex (other a))}

noncomputable def portOwner (a : G.QuotientPort hP) : G.PartIndex P :=
  G.partLabel hP (G.atVertex a.val)

def quotientEdgeSwap (a : G.QuotientPort hP) : G.QuotientPort hP :=
  ⟨other a.val, by
    have heq : other (other a.val) = a.val := by simp [other]
    rw [heq]
    exact a.property.symm⟩

theorem quotientEdgeSwap_involutive (a : G.QuotientPort hP) :
    G.quotientEdgeSwap hP (G.quotientEdgeSwap hP a) = a := by
  apply Subtype.ext
  simp [quotientEdgeSwap, other]

theorem quotientEdgeSwap_ne (a : G.QuotientPort hP) :
    G.quotientEdgeSwap hP a ≠ a := by
  intro he
  exact a.property (congrArg (G.portOwner hP) he).symm

theorem quotientEdgeSwap_owner_ne (a : G.QuotientPort hP) :
    G.portOwner hP (G.quotientEdgeSwap hP a) ≠ G.portOwner hP a :=
  a.property.symm

abbrev LocalPort (i : G.PartIndex P) :=
  {a : G.QuotientPort hP // G.portOwner hP a = i}

noncomputable instance localPortFintype (i : G.PartIndex P) :
    Fintype (G.LocalPort hP i) := Fintype.ofFinite _

private theorem mem_boundary_iff_labels (i : G.PartIndex P) (e : E) :
    e ∈ G.boundary (G.part P i) ↔
      (G.partLabel hP (G.vertex e false) = i ∧ G.partLabel hP (G.vertex e true) ≠ i) ∨
      (G.partLabel hP (G.vertex e true) = i ∧ G.partLabel hP (G.vertex e false) ≠ i) := by
  classical
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, ← G.partLabel_eq_iff hP]
  by_cases h₀ : G.partLabel hP (G.vertex e false) = i <;>
    by_cases h₁ : G.partLabel hP (G.vertex e true) = i <;> simp [h₀, h₁]

/-- Each crossing edge has exactly one end in the specified part. -/
noncomputable def portEquivBoundary (i : G.PartIndex P) :
    G.LocalPort hP i ≃ ↥(G.boundary (G.part P i)) := by
  classical
  let f (a : G.LocalPort hP i) : ↥(G.boundary (G.part P i)) :=
    ⟨a.val.val.1, by
      apply (G.mem_boundary_iff_labels hP i a.val.val.1).mpr
      have h := a.property
      have hne := a.val.property
      obtain ⟨⟨⟨e, b⟩, _⟩, _⟩ := a
      cases b
      · exact Or.inl ⟨h, fun he => hne (h.trans he.symm)⟩
      · exact Or.inr ⟨h, fun he => hne (h.trans he.symm)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨⟨e, b⟩, hd⟩, hb⟩ ⟨⟨⟨e', c⟩, _⟩, hc⟩ he
    have he' : e = e' := congrArg Subtype.val he
    subst e'
    apply Subtype.ext
    apply Subtype.ext
    suffices h : b = c from congrArg (fun k => (e, k)) h
    by_contra hn
    apply hd
    have heq : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact hb.trans hc.symm
  · rintro ⟨e, eh⟩
    rcases (G.mem_boundary_iff_labels hP i e).mp eh with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨⟨⟨(e, false), fun h => hb (h.symm.trans ha)⟩, ha⟩, rfl⟩
    · exact ⟨⟨⟨(e, true), fun h => hb (h.symm.trans ha)⟩, ha⟩, rfl⟩

theorem localPort_card (i : G.PartIndex P) :
    Fintype.card (G.LocalPort hP i) = (G.boundary (G.part P i)).card :=
  (Fintype.card_congr (G.portEquivBoundary hP i)).trans (Fintype.card_coe _)

def IsDoublePart : G.PartIndex P → Prop
  | .inl s => (G.boundary s.val).card = 2
  | .inr _ => False

theorem localPort_card_two {i : G.PartIndex P} (h : G.IsDoublePart (P := P) i) :
    Fintype.card (G.LocalPort hP i) = 2 := by
  rw [G.localPort_card hP]
  cases i
  · exact h
  · exact h.elim

private def flipTwo (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

private theorem flipTwo_involutive (x : Fin 2) : flipTwo (flipTwo x) = x := by
  apply Fin.ext
  have h := x.isLt
  change 1 - (1 - x.val) = x.val
  omega

private theorem flipTwo_ne (x : Fin 2) : flipTwo x ≠ x := by
  intro he
  have h := x.isLt
  have he' : 1 - x.val = x.val := congrArg Fin.val he
  omega

private noncomputable def swapLocal {i : G.PartIndex P} (h : G.IsDoublePart (P := P) i)
    (a : G.LocalPort hP i) : G.LocalPort hP i :=
  let eqv := Fintype.equivFinOfCardEq (G.localPort_card_two hP h)
  eqv.symm (flipTwo (eqv a))

private theorem swapLocal_swapLocal {i : G.PartIndex P} (h : G.IsDoublePart (P := P) i)
    (a : G.LocalPort hP i) : G.swapLocal hP h (G.swapLocal hP h a) = a := by
  simp [swapLocal, flipTwo_involutive]

private theorem swapLocal_ne {i : G.PartIndex P} (h : G.IsDoublePart (P := P) i)
    (a : G.LocalPort hP i) : G.swapLocal hP h a ≠ a := by
  unfold swapLocal
  intro he
  let eqv := Fintype.equivFinOfCardEq (G.localPort_card_two hP h)
  have hh := congrArg eqv he
  change eqv (eqv.symm (flipTwo (eqv a))) = eqv a at hh
  simp only [Equiv.apply_symm_apply] at hh
  exact flipTwo_ne (eqv a) hh

/-- A double cut-piece pairs its two ports. Every port on a single
cut-piece or on a remaining component is a terminal and is fixed. -/
noncomputable def quotientPieceMate (a : G.QuotientPort hP) : G.QuotientPort hP := by
  classical
  exact if hd : G.IsDoublePart (P := P) (G.portOwner hP a)
    then (G.swapLocal hP hd ⟨a, rfl⟩).val else a

private theorem quotientPieceMate_at_double {i : G.PartIndex P}
    (h : G.IsDoublePart (P := P) i) (a : G.LocalPort hP i) :
    G.quotientPieceMate hP a.val = (G.swapLocal hP h a).val := by
  classical
  obtain ⟨a, rfl⟩ := a
  simp [quotientPieceMate, h]

theorem quotientPieceMate_fixed_iff (a : G.QuotientPort hP) :
    G.quotientPieceMate hP a = a ↔ ¬ G.IsDoublePart (P := P) (G.portOwner hP a) := by
  classical
  by_cases hd : G.IsDoublePart (P := P) (G.portOwner hP a)
  · simp only [quotientPieceMate, hd, not_true_eq_false, iff_false]
    exact fun he => G.swapLocal_ne hP hd ⟨a, rfl⟩ (Subtype.ext he)
  · simp [quotientPieceMate, hd]

theorem quotientPieceMate_owner (a : G.QuotientPort hP) :
    G.portOwner hP (G.quotientPieceMate hP a) = G.portOwner hP a := by
  classical
  by_cases hd : G.IsDoublePart (P := P) (G.portOwner hP a)
  · unfold quotientPieceMate
    rw [dif_pos hd]
    exact (G.swapLocal hP hd ⟨a, rfl⟩).property
  · rw [(G.quotientPieceMate_fixed_iff hP a).mpr hd]

theorem quotientPieceMate_involutive (a : G.QuotientPort hP) :
    G.quotientPieceMate hP (G.quotientPieceMate hP a) = a := by
  classical
  by_cases hd : G.IsDoublePart (P := P) (G.portOwner hP a)
  · let x : G.LocalPort hP (G.portOwner hP a) := ⟨a, rfl⟩
    change G.quotientPieceMate hP (G.quotientPieceMate hP x.val) = x.val
    rw [G.quotientPieceMate_at_double hP hd x,
        G.quotientPieceMate_at_double hP hd (G.swapLocal hP hd x),
        G.swapLocal_swapLocal hP]
  · have hfix := (G.quotientPieceMate_fixed_iff hP a).mpr hd
    simp only [hfix]

/-- Suppression of the double cut-pieces pairs the terminal ports by
simple paths. An interior mate step joins two ends on one double
cut-piece; an edge step follows an original inter-part edge. -/
theorem exists_quotient_terminal_matching :
    ∃ other : {a // G.quotientPieceMate hP a = a} → {a // G.quotientPieceMate hP a = a},
      (∀ a, other (other a) = a) ∧
      (∀ a, other a ≠ a) ∧
      (∀ a, ∃ p : TerminalChains.TerminalPath (G.quotientEdgeSwap hP) (G.quotientPieceMate hP)
          a.val, p.finish = (other a).val) :=
  TerminalChains.exists_terminal_matching _ _
    (G.quotientEdgeSwap_involutive hP) (G.quotientPieceMate_involutive hP)
    (G.quotientEdgeSwap_ne hP)

abbrev QuotientPath (a : G.QuotientPort hP) :=
  TerminalChains.TerminalPath (G.quotientEdgeSwap hP) (G.quotientPieceMate hP) a

theorem quotientPath_doubleStep {a : G.QuotientPort hP}
    (path : G.QuotientPath hP a) (i : Fin (path.halfLength - 1)) :
    G.IsDoublePart (P := P) (G.portOwner hP (path.port (2 * i.val + 1))) ∧
      path.port (2 * i.val + 2) = G.quotientPieceMate hP (path.port (2 * i.val + 1)) := by
  have hi := i.isLt
  have hpar : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hn := path.interior (2 * i.val + 1) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · by_contra hn'
    exact hn ((G.quotientPieceMate_fixed_iff hP _).mpr hn')
  · exact (path.follows (2 * i.val + 1) (by omega)).trans (if_neg hpar)

/-- Compose the exact local flows along the interior double cut-pieces.
The chain uses equality of original-edge values, not equality of signs at
their two incidences. -/
def quotientPathTransfer {a : G.QuotientPort hP} (path : G.QuotientPath hP a)
    (realizes : G.QuotientPort hP → G.QuotientPort hP → Assembly.Transfer) :
    Assembly.Transfer :=
  Assembly.chain (List.ofFn fun i : Fin (path.halfLength - 1) =>
    realizes (path.port (2 * i.val + 1)) (path.port (2 * i.val + 2)))

theorem quotientPathTransfer_double {a : G.QuotientPort hP} (path : G.QuotientPath hP a)
    (realizes : G.QuotientPort hP → G.QuotientPort hP → Assembly.Transfer)
    (hlocal : ∀ b, G.IsDoublePart (P := P) (G.portOwner hP b) →
      Assembly.Double (realizes b (G.quotientPieceMate hP b)))
    (hlen : 2 ≤ path.halfLength) :
    Assembly.Double (G.quotientPathTransfer hP path realizes) := by
  unfold quotientPathTransfer
  apply Assembly.chain_double
  · intro he
    have he' := congrArg List.length he
    simp only [List.length_ofFn, List.length_nil] at he'
    omega
  · intro R hR
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR
    obtain ⟨hd, hswap⟩ := G.quotientPath_doubleStep hP path i
    rw [hswap]
    exact hlocal _ hd

/-- No original edge joins two distinct remaining components. -/
theorem not_quotientEdge_between_remainders (a : G.QuotientPort hP)
    {C D : (G.induced (remainder P)).ConnectedComponent}
    (hC : G.portOwner hP a = Sum.inr C)
    (hD : G.portOwner hP (G.quotientEdgeSwap hP a) = Sum.inr D) : False := by
  have hCD : C ≠ D := fun he => G.quotientEdgeSwap_owner_ne hP a
    (hD.trans ((congrArg Sum.inr he).symm.trans hC.symm))
  have hu : G.atVertex a.val ∈ G.componentPart (remainder P) C :=
    (G.partLabel_eq_iff hP).mp hC
  have hv : G.atVertex (other a.val) ∈ G.componentPart (remainder P) D :=
    (G.partLabel_eq_iff hP).mp hD
  have hne : G.atVertex a.val ≠ G.atVertex (other a.val) :=
    fun he => a.property (congrArg (G.partLabel hP) he)
  exact G.nonadjacent_componentParts hCD hu hv ⟨hne, a.val.1, a.val.2, rfl, rfl⟩

theorem quotientPath_nonempty_between_remainders {a : G.QuotientPort hP}
    (path : G.QuotientPath hP a)
    {C D : (G.induced (remainder P)).ConnectedComponent}
    (hC : G.portOwner hP a = Sum.inr C)
    (hD : G.portOwner hP path.finish = Sum.inr D) :
    2 ≤ path.halfLength := by
  by_contra hn
  have hp := path.positive
  have h1 : path.halfLength = 1 := by omega
  have hs := path.follows 0 (by omega)
  have hf : path.finish = G.quotientEdgeSwap hP a := by
    simpa [TerminalChains.TerminalPath.finish, h1, path.starts] using hs
  exact G.not_quotientEdge_between_remainders hP a hC (hf ▸ hD)

private theorem swapLocal_exhausts {i : G.PartIndex P} (h : G.IsDoublePart (P := P) i)
    (a b : G.LocalPort hP i) : b = a ∨ b = G.swapLocal hP h a := by
  let eqv := Fintype.equivFinOfCardEq (G.localPort_card_two hP h)
  by_cases heq : eqv b = eqv a
  · exact Or.inl (eqv.injective heq)
  · apply Or.inr
    apply eqv.injective
    change eqv b = eqv (eqv.symm (flipTwo (eqv a)))
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    change (eqv b).val = 1 - (eqv a).val
    have h₁ := (eqv a).isLt
    have h₂ := (eqv b).isLt
    have hne : (eqv a).val ≠ (eqv b).val := fun h => heq (Fin.ext h.symm)
    omega

/-- In the presence of any terminal, connectedness rules out a component
consisting wholly of alternating cycles of double cut-pieces. -/
theorem quotientPort_on_terminal_path (hconn : G.underlying.Connected)
    (hterm : ∃ a : G.QuotientPort hP, G.quotientPieceMate hP a = a)
    (b : G.QuotientPort hP) :
    ∃ a : G.QuotientPort hP, G.quotientPieceMate hP a = a ∧
      ∃ path : G.QuotientPath hP a, path.Visits b := by
  let good (b : G.QuotientPort hP) : Prop :=
    ∃ a : G.QuotientPort hP, G.quotientPieceMate hP a = a ∧
      ∃ path : G.QuotientPath hP a, path.Visits b
  have good_terminal (a : G.QuotientPort hP) (ha : G.quotientPieceMate hP a = a) : good a := by
    obtain ⟨path⟩ := TerminalChains.exists_terminalPath _ _
      (G.quotientEdgeSwap_involutive hP) (G.quotientPieceMate_involutive hP)
      (G.quotientEdgeSwap_ne hP) a ha
    exact ⟨a, ha, path, path.visits_start⟩
  have good_edge (a : G.QuotientPort hP) (ha : good a) : good (G.quotientEdgeSwap hP a) := by
    obtain ⟨t, ht, p, hp⟩ := ha
    exact ⟨t, ht, p, p.visits_edge (G.quotientEdgeSwap_involutive hP) hp⟩
  have good_mate (a : G.QuotientPort hP) (ha : good a) : good (G.quotientPieceMate hP a) := by
    obtain ⟨t, ht, p, hp⟩ := ha
    exact ⟨t, ht, p, p.visits_mate ht (G.quotientPieceMate_involutive hP) hp⟩
  have good_fiber (a : G.QuotientPort hP) (ha : good a) :
      ∀ c : G.QuotientPort hP, G.portOwner hP c = G.portOwner hP a → good c := by
    intro c hc
    classical
    by_cases hd : G.IsDoublePart (P := P) (G.portOwner hP a)
    · let x : G.LocalPort hP (G.portOwner hP a) := ⟨a, rfl⟩
      let y : G.LocalPort hP (G.portOwner hP a) := ⟨c, hc⟩
      rcases G.swapLocal_exhausts hP hd x y with h | h
      · have h' : c = a := congrArg Subtype.val h
        rwa [h']
      · have h' : c = G.quotientPieceMate hP a :=
          (congrArg Subtype.val h).trans (G.quotientPieceMate_at_double hP hd x).symm
        exact h'.symm ▸ good_mate a ha
    · apply good_terminal
      apply (G.quotientPieceMate_fixed_iff hP c).mpr
      rwa [hc]
  let goodAt (v : V) : Prop :=
    ∀ a : G.QuotientPort hP, G.portOwner hP a = G.partLabel hP v → good a
  have good_adj {u v : V} (hadj : G.underlying.Adj u v) (hu : goodAt u) : goodAt v := by
    obtain ⟨_, e, j, he₀, he₁⟩ := hadj
    intro c hc
    classical
    by_cases hne : G.partLabel hP u = G.partLabel hP v
    · exact hu c (hc.trans hne.symm)
    · let a : G.QuotientPort hP := ⟨(e, j), by
        change G.partLabel hP (G.vertex e j) ≠ G.partLabel hP (G.vertex e (!j))
        rwa [he₀, he₁]⟩
      have hown : G.portOwner hP a = G.partLabel hP u := congrArg (G.partLabel hP) he₀
      have hown' : G.portOwner hP (G.quotientEdgeSwap hP a) = G.partLabel hP v :=
        congrArg (G.partLabel hP) he₁
      exact good_fiber _ (good_edge a (hu a hown)) c (hc.trans hown'.symm)
  have good_walk {u v : V} (w : G.underlying.Walk u v) :
      goodAt u → goodAt v := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hgu => ih (good_adj h hgu)
  obtain ⟨a, ha⟩ := hterm
  obtain ⟨w⟩ := hconn.preconnected (G.atVertex a.val) (G.atVertex b.val)
  exact good_walk w (good_fiber a (good_terminal a ha)) b rfl

abbrev TerminalPort :=
  {a // G.quotientPieceMate hP a = a}

/-- The terminal paths partition the inter-part edge ends, up to reversing
a path at its paired terminal. This includes direct single-to-single
paths, as well as paths with one or two exposed ends at remainders. -/
theorem exists_quotient_terminal_decomposition (hconn : G.underlying.Connected)
    (hterm : Nonempty (G.TerminalPort hP)) :
    ∃ (other : G.TerminalPort hP → G.TerminalPort hP)
      (trace : (a : G.TerminalPort hP) → G.QuotientPath hP a.val),
      (∀ a, other (other a) = a) ∧
      (∀ a, other a ≠ a) ∧
      (∀ a, (trace a).finish = (other a).val) ∧
      (∀ b, ∃ a, (trace a).Visits b) ∧
      (∀ a b, a ≠ b → a ≠ other b →
        ∀ c, (trace a).Visits c → ¬ (trace b).Visits c) := by
  classical
  obtain ⟨other, hInv, hNe, hOther⟩ := G.exists_quotient_terminal_matching hP
  choose trace hTrace using hOther
  refine ⟨other, trace, hInv, hNe, hTrace, ?_, ?_⟩
  · intro b
    obtain ⟨t⟩ := hterm
    obtain ⟨a, ha, u, hu⟩ := G.quotientPort_on_terminal_path hP hconn ⟨t.val, t.property⟩ b
    exact ⟨⟨a, ha⟩, (u.same_visits (trace ⟨a, ha⟩) b).mp hu⟩
  · intro a b hab hab' c hc hd
    have hor := (trace a).same_start_or_reverse_of_overlap (trace b) a.property b.property
      (G.quotientEdgeSwap_involutive hP) (G.quotientPieceMate_involutive hP) hc hd
    rcases hor with he | he
    · exact hab (Subtype.ext he)
    · exact hab' (Subtype.ext (he.trans (hTrace b)))

theorem doublePort_eq_or_mate (a : G.QuotientPort hP)
    (hd : G.IsDoublePart (P := P) (G.portOwner hP a)) (b : G.QuotientPort hP)
    (hb : G.portOwner hP b = G.portOwner hP a) :
    b = a ∨ b = G.quotientPieceMate hP a := by
  let x : G.LocalPort hP (G.portOwner hP a) := ⟨a, rfl⟩
  let y : G.LocalPort hP (G.portOwner hP a) := ⟨b, hb⟩
  rcases G.swapLocal_exhausts hP hd x y with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr ((congrArg Subtype.val h).trans (G.quotientPieceMate_at_double hP hd x).symm)

theorem nonempty_terminalPort_of_remaining (hMax : G.MaximalCutPieceFamily P)
    (hPn : P.Nonempty) (hconn : G.underlying.Connected)
    (C : (G.induced (remainder P)).ConnectedComponent) :
    Nonempty (G.TerminalPort hMax.1) := by
  have hc : 3 ≤ (G.boundary (G.componentPart (remainder P) C)).card :=
    G.remaining_component_boundary_ge_three hMax hPn hconn C
      (G.componentPart_nonempty _ C) (Finset.Subset.refl _)
  have hp : 0 < Fintype.card (G.LocalPort hMax.1 (Sum.inr C)) := by
    rw [G.localPort_card]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 3) hc
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨⟨p.val, (G.quotientPieceMate_fixed_iff hMax.1 p.val).mpr (by
    rw [p.property]
    exact id)⟩⟩

include hP in
theorem quotientPart_nonempty (i : G.PartIndex P) : (G.part P i).Nonempty := by
  cases i with
  | inl s => exact (hP.1 s.val s.property).1.1
  | inr c => exact G.componentPart_nonempty _ c

include hP in
theorem quotientPart_proper (hPn : P.Nonempty) (i : G.PartIndex P) :
    G.part P i ≠ Finset.univ := by
  cases i with
  | inl s => exact (hP.1 s.val s.property).1.2.1
  | inr c =>
    intro h
    obtain ⟨s, hs⟩ := hPn
    obtain ⟨v, hv⟩ := (hP.1 s hs).1.1
    have hd := G.cutPiece_componentPart_disjoint hs c
    exact Finset.disjoint_left.mp hd hv (by change v ∈ G.part P (Sum.inr c); simp [h])

theorem nonempty_localPort (hPn : P.Nonempty) (hconn : G.underlying.Connected)
    (i : G.PartIndex P) : Nonempty (G.LocalPort hP i) := by
  apply Fintype.card_pos_iff.mp
  rw [G.localPort_card hP]
  exact G.boundary_card_pos_of_connected hconn (G.quotientPart_nonempty hP i)
    (G.quotientPart_proper hP hPn i)

theorem all_quotientParts_double_of_no_terminal (hPn : P.Nonempty) (hconn : G.underlying.Connected)
    (hnt : ¬ Nonempty (G.TerminalPort hP)) (i : G.PartIndex P) :
    G.IsDoublePart (P := P) i := by
  by_contra hd
  obtain ⟨p⟩ := G.nonempty_localPort hP hPn hconn i
  apply hnt
  refine ⟨⟨p.val, (G.quotientPieceMate_fixed_iff hP p.val).mpr ?_⟩⟩
  rwa [p.property]

theorem all_quotientPorts_of_step_closed (hconn : G.underlying.Connected)
    (good : G.QuotientPort hP → Prop) (hstart : ∃ a, good a)
    (hedge : ∀ a, good a → good (G.quotientEdgeSwap hP a))
    (hfiber : ∀ a b, G.portOwner hP b = G.portOwner hP a → good a → good b) :
    ∀ b, good b := by
  let goodAt (v : V) : Prop :=
    ∀ a : G.QuotientPort hP, G.portOwner hP a = G.partLabel hP v → good a
  have good_adj {u v : V} (hadj : G.underlying.Adj u v) (hu : goodAt u) : goodAt v := by
    obtain ⟨_, e, j, he₀, he₁⟩ := hadj
    intro c hc
    classical
    by_cases hne : G.partLabel hP u = G.partLabel hP v
    · exact hu c (hc.trans hne.symm)
    · let a : G.QuotientPort hP := ⟨(e, j), by
        change G.partLabel hP (G.vertex e j) ≠ G.partLabel hP (G.vertex e (!j))
        rwa [he₀, he₁]⟩
      have hown : G.portOwner hP a = G.partLabel hP u := congrArg (G.partLabel hP) he₀
      have hown' : G.portOwner hP (G.quotientEdgeSwap hP a) = G.partLabel hP v :=
        congrArg (G.partLabel hP) he₁
      exact hfiber _ c (hc.trans hown'.symm) (hedge a (hu a hown))
  have good_walk {u v : V} (w : G.underlying.Walk u v) :
      goodAt u → goodAt v := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hgu => ih (good_adj h hgu)
  intro b
  obtain ⟨a, ha⟩ := hstart
  obtain ⟨w⟩ := hconn.preconnected (G.atVertex a.val) (G.atVertex b.val)
  exact good_walk w (fun c hc => hfiber a c hc ha) b rfl

end Flow8.SignedGraph

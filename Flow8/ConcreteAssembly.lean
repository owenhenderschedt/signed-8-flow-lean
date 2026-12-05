import Flow8.Quotient
import Flow8.Gluing

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

/-- Two exact boundary values realized on a cut-piece. -/
def realizesPortPair (a b : G.QuotientPort hP) (s t : Int) : Prop :=
  ∃ f : E → Int, G.LocalFlow (↑(G.part P (G.portOwner hP a)) : Set V) 8 f ∧
    f a.val.1 = s ∧ f b.val.1 = t

/-- The prescribed terminal values at a nondouble part are realized
by one local flow. For a single there is one port; for a remaining
component this is the local remaining-component oracle. -/
def realizesTerminalValues (tv : G.TerminalPort hP → Int) (i : G.PartIndex P) : Prop :=
  ∃ f : E → Int, G.LocalFlow (↑(G.part P i) : Set V) 8 f ∧
    ∀ a : G.TerminalPort hP, G.portOwner hP a.val = i → f a.val.val.1 = tv a

/-- The literal port assignments in an open path can be read off from
the list of composable two-port transfers. -/
theorem quotientPathTransfer_assignment {a : G.QuotientPort hP}
    (path : G.QuotientPath hP a)
    (realizes : G.QuotientPort hP → G.QuotientPort hP → Assembly.Transfer)
    {s t : Int} (hst : G.quotientPathTransfer hP path realizes s t) :
    ∃ x : Nat → Int, x 0 = s ∧ x (path.halfLength - 1) = t ∧
      ∀ i : Fin (path.halfLength - 1),
        realizes (path.port (2 * i.val + 1)) (path.port (2 * i.val + 2)) (x i.val) (x (i.val + 1)) := by
  unfold quotientPathTransfer at hst
  rw [Assembly.chain_indexed_iff] at hst
  obtain ⟨x, h0, hlast, hstep⟩ := hst
  refine ⟨x, h0, by simpa using hlast, ?_⟩
  intro i
  have hs := hstep i.val (by simp)
  rw [List.getElem_ofFn] at hs
  exact hs

theorem quotientPathTransfer_of_assignment {a : G.QuotientPort hP}
    (path : G.QuotientPath hP a)
    (realizes : G.QuotientPort hP → G.QuotientPort hP → Assembly.Transfer)
    {s t : Int} (x : Nat → Int) (h0 : x 0 = s) (hLast : x (path.halfLength - 1) = t)
    (hStep : ∀ i : Fin (path.halfLength - 1),
      realizes (path.port (2 * i.val + 1)) (path.port (2 * i.val + 2)) (x i.val) (x (i.val + 1))) :
    G.quotientPathTransfer hP path realizes s t := by
  unfold quotientPathTransfer
  rw [Assembly.chain_indexed_iff]
  refine ⟨x, h0, by simpa using hLast, ?_⟩
  intro i hi
  rw [List.getElem_ofFn]
  exact hStep ⟨i, by simpa using hi⟩

theorem realizesPortPair_flip {a b : G.QuotientPort hP} {s t : Int}
    (h : G.portOwner hP a = G.portOwner hP b)
    (hst : G.realizesPortPair hP a b s t) : G.realizesPortPair hP b a t s := by
  obtain ⟨f, hf, ha, hb⟩ := hst
  exact ⟨f, h ▸ hf, hb, ha⟩

/-- Orientation of a path presentation is immaterial for its transfer. -/
theorem quotientPathTransfer_reverse {a b : G.QuotientPort hP}
    (p : G.QuotientPath hP a) (q : G.QuotientPath hP b)
    (ha : G.quotientPieceMate hP a = a) (hEnd : p.finish = b)
    {s t : Int} (hst : G.quotientPathTransfer hP p (G.realizesPortPair hP) s t) :
    G.quotientPathTransfer hP q (G.realizesPortPair hP) t s := by
  subst b
  let rev := p.reverse ha (G.quotientEdgeSwap_involutive hP) (G.quotientPieceMate_involutive hP)
  let n := p.halfLength
  have hn : 0 < n := p.positive
  have hlen : q.halfLength = n := q.length_eq rev
  obtain ⟨x, h0, hLast, hStep⟩ := G.quotientPathTransfer_assignment hP p
    (G.realizesPortPair hP) hst
  let y (j : Nat) := x (n - 1 - j)
  apply G.quotientPathTransfer_of_assignment hP q (G.realizesPortPair hP) y
  · simpa [y] using hLast
  · simpa [y, hlen] using h0
  · intro j
    have hj : j.val < n - 1 := hlen ▸ j.isLt
    let k : Fin (p.halfLength - 1) :=
      ⟨n - 2 - j.val, by change n - 2 - j.val < n - 1; omega⟩
    have hk : k.val = n - 2 - j.val := rfl
    have h1 := q.same_prefix rev (2 * j.val + 1) (by omega) (by change 2*j.val+1 < 2*n; omega)
    have h2 := q.same_prefix rev (2 * j.val + 2) (by omega) (by change 2*j.val+2 < 2*n; omega)
    change q.port (2 * j.val + 1) = p.port (2 * n - 1 - (2 * j.val + 1)) at h1
    change q.port (2 * j.val + 2) = p.port (2 * n - 1 - (2 * j.val + 2)) at h2
    rw [show 2 * n - 1 - (2 * j.val + 1) = 2 * k.val + 2 by omega] at h1
    rw [show 2 * n - 1 - (2 * j.val + 2) = 2 * k.val + 1 by omega] at h2
    rw [h1, h2]
    change G.realizesPortPair hP _ _ (x (n - 1 - j.val)) (x (n - 1 - (j.val + 1)))
    rw [show n - 1 - j.val = k.val + 1 by omega,
      show n - 1 - (j.val + 1) = k.val by omega]
    apply G.realizesPortPair_flip hP _ (hStep k)
    rw [(G.quotientPath_doubleStep hP p k).2, G.quotientPieceMate_owner]

theorem hasFlow_of_port_assignment (pval : G.QuotientPort hP → Int)
    (hAgree : ∀ a, pval (G.quotientEdgeSwap hP a) = pval a)
    (hLocal : ∀ i : G.PartIndex P, ∃ f : E → Int,
      G.LocalFlow (↑(G.part P i) : Set V) 8 f ∧
        ∀ a : G.QuotientPort hP, G.portOwner hP a = i → f a.val.1 = pval a) :
    G.HasFlow 8 := by
  classical
  choose f hf hport using hLocal
  apply G.glue_partition (G.partLabel hP) 8 f
  · intro i
    have heq : {v | G.partLabel hP v = i} = (↑(G.part P i) : Set V) := by
      ext v
      exact G.partLabel_eq_iff hP
    rw [heq]
    exact hf i
  · intro e
    by_cases h : G.partLabel hP (G.vertex e false) = G.partLabel hP (G.vertex e true)
    · rw [h]
    · let a : G.QuotientPort hP := ⟨(e, false), h⟩
      let b := G.quotientEdgeSwap hP a
      calc
        _ = pval a := hport _ a rfl
        _ = pval b := (hAgree a).symm
        _ = _ := (hport _ b rfl).symm

/-- The remaining global assembly obligation reduces to choosing the
terminal values. It suffices to realize those values at all nondouble
parts and along each selected path of double pieces. The choices then
produce one literal integer flow on the original graph. -/
theorem hasFlow_of_compatible_terminal_values
    (other : G.TerminalPort hP → G.TerminalPort hP)
    (path : (a : G.TerminalPort hP) → G.QuotientPath hP a.val)
    (hInv : ∀ a, other (other a) = a)
    (hEnd : ∀ a, (path a).finish = (other a).val)
    (hCov : ∀ b, ∃ a, (path a).Visits b)
    (hDisj : ∀ a b, a ≠ b → a ≠ other b → ∀ c, (path a).Visits c → ¬ (path b).Visits c)
    (tv : G.TerminalPort hP → Int)
    (hNT : ∀ i, ¬ G.IsDoublePart (P := P) i → G.realizesTerminalValues hP tv i)
    (hMatch : ∀ a, G.quotientPathTransfer hP (path a) (G.realizesPortPair hP)
      (tv a) (tv (other a))) : G.HasFlow 8 := by
  classical
  obtain ⟨anchor, hAnc, hAncInv⟩ := TerminalChains.exists_pair_anchor other hInv
  have hStable (a : G.TerminalPort hP) : anchor (anchor a) = anchor a := by
    rcases hAnc a with h | h
    · exact congrArg anchor h
    · exact (congrArg anchor h).trans (hAncInv a)
  have hCovChosen (b : G.QuotientPort hP) : ∃ a, anchor a = a ∧ (path a).Visits b := by
    obtain ⟨a, ha⟩ := hCov b
    refine ⟨anchor a, hStable a, ?_⟩
    rcases hAnc a with h | h
    · exact h.symm ▸ ha
    · rw [h]
      exact ((path a).visits_of_end_path (path (other a)) (hEnd a) a.property
        (G.quotientEdgeSwap_involutive hP) (G.quotientPieceMate_involutive hP)).mp ha
  choose row hRow hHits using hCovChosen
  choose ix hIx hPort using hHits
  have hx (a : G.TerminalPort hP) :=
    G.quotientPathTransfer_assignment hP (path a) (G.realizesPortPair hP) (hMatch a)
  choose x hStart hFinish hStep using hx
  let label (b : G.QuotientPort hP) := x (row b) (ix b / 2)
  have hLabel (a : G.TerminalPort hP) (ha : anchor a = a)
      (i : Nat) (hi : i < 2 * (path a).halfLength) (b : G.QuotientPort hP)
      (hb : (path a).port i = b) : label b = x a (i / 2) := by
    have hRowEq : row b = a := by
      by_contra hre
      have h' : row b ≠ other a := by
        intro he
        exact hre ((hRow b).symm.trans ((congrArg anchor he).trans ((hAncInv a).trans ha)))
      exact hDisj (row b) a hre h' b ⟨ix b, hIx b, hPort b⟩ ⟨i, hi, hb⟩
    have hb' := hPort b
    have hi' := hIx b
    rw [hRowEq] at hb' hi'
    have hh := (path a).distinct (ix b) i hi' hi (hb'.trans hb.symm)
    simp [label, hRowEq, hh]
  have hAgreement (b : G.QuotientPort hP) : label (G.quotientEdgeSwap hP b) = label b := by
    obtain ⟨j, hj, hb, hblock⟩ := (path (row b)).edge_same_block
      (G.quotientEdgeSwap_involutive hP) (ix b) (hIx b)
    rw [hPort b] at hb
    rw [hLabel (row b) (hRow b) j hj _ hb, hblock]
  have hTermLabel (b : G.TerminalPort hP) : label b.val = tv b := by
    let a := row b.val
    let j := ix b.val
    have hj : j < 2 * (path a).halfLength := hIx b.val
    have hq : (path a).port j = b.val := hPort b.val
    by_cases hs : j = 0
    · have hbe : b = a := Subtype.ext (hq.symm.trans (hs ▸ (path a).starts))
      change x a (j / 2) = tv b
      rw [hs, Nat.zero_div, hStart, hbe]
    · have hjend : j = 2 * (path a).halfLength - 1 := by
        by_contra hn
        have hp := (path a).positive
        exact (path a).interior j (by omega) (by omega) (hq.symm ▸ b.property)
      have hbe : b = other a := Subtype.ext (hq.symm.trans (hjend.symm ▸ hEnd a))
      have hd : j / 2 = (path a).halfLength - 1 := by
        have hp := (path a).positive
        omega
      change x a (j / 2) = tv b
      rw [hd, hFinish, hbe]
  apply G.hasFlow_of_port_assignment hP label hAgreement
  intro i
  by_cases hd : G.IsDoublePart (P := P) i
  · have hn : 0 < Fintype.card (G.LocalPort hP i) := by
      rw [G.localPort_card_two hP hd]
      decide
    obtain ⟨q⟩ := Fintype.card_pos_iff.mp hn
    let a := row q.val
    let p := path a
    let j := ix q.val
    have hj : j < 2 * p.halfLength := hIx q.val
    have hq : p.port j = q.val := hPort q.val
    have hj0 : j ≠ 0 := by
      intro he
      have ht : q.val = a.val := hq.symm.trans (he ▸ p.starts)
      have hnt := (G.quotientPieceMate_fixed_iff hP q.val).mp (ht.symm ▸ a.property)
      exact hnt (q.property.symm ▸ hd)
    have hjlast : j ≠ 2 * p.halfLength - 1 := by
      intro he
      have ht : q.val = p.finish := hq.symm.trans (he ▸ rfl)
      have hnt := (G.quotientPieceMate_fixed_iff hP q.val).mp (ht.symm ▸ p.ends)
      exact hnt (q.property.symm ▸ hd)
    let l : Fin (p.halfLength - 1) := ⟨(j - 1) / 2, by have := p.positive; omega⟩
    let a₁ := p.port (2 * l.val + 1)
    let a₂ := p.port (2 * l.val + 2)
    have h12 : a₂ = G.quotientPieceMate hP a₁ :=
      (G.quotientPath_doubleStep hP p l).2
    have ha₁ : G.portOwner hP a₁ = i := by
      have hl : j = 2 * l.val + 1 ∨ j = 2 * l.val + 2 := by dsimp [l]; omega
      rcases hl with h | h
      · have hq' : a₁ = q.val := by
          change p.port (2 * l.val + 1) = q.val
          rwa [← h]
        exact (congrArg (G.portOwner hP) hq').trans q.property
      · have hq' : a₂ = q.val := by
          change p.port (2 * l.val + 2) = q.val
          rwa [← h]
        have h' : G.portOwner hP a₂ = i :=
          (congrArg (G.portOwner hP) hq').trans q.property
        rw [h12, G.quotientPieceMate_owner] at h'
        exact h'
    obtain ⟨f, hf, h₁, h₂⟩ := hStep a l
    refine ⟨f, ha₁ ▸ hf, ?_⟩
    intro b hb
    have hb' := G.doublePort_eq_or_mate hP a₁ (ha₁.symm ▸ hd) b (hb.trans ha₁.symm)
    rcases hb' with rfl | he
    · have hh := hLabel a (hRow q.val) (2 * l.val + 1) (by
        change 2 * l.val + 1 < 2 * p.halfLength
        have hl := l.isLt
        omega) a₁ rfl
      rw [show (2 * l.val + 1) / 2 = l.val by omega] at hh
      exact h₁.trans hh.symm
    · have hh := hLabel a (hRow q.val) (2 * l.val + 2) (by
        change 2 * l.val + 2 < 2 * p.halfLength
        have hl := l.isLt
        omega) a₂ rfl
      rw [show (2 * l.val + 2) / 2 = l.val + 1 by omega] at hh
      rw [he.trans h12.symm]
      exact h₂.trans hh.symm
  · obtain ⟨f, hf, ht⟩ := hNT i hd
    refine ⟨f, hf, ?_⟩
    intro q hq
    let a : G.TerminalPort hP := ⟨q, (G.quotientPieceMate_fixed_iff hP q).mpr (hq.symm ▸ hd)⟩
    exact (ht a hq).trans (hTermLabel a).symm

def IsRemainderPart : G.PartIndex P → Prop
  | .inl _ => False
  | .inr _ => True

theorem quotientPath_light_forward {a : G.QuotientPort hP} (path : G.QuotientPath hP a)
    (hDouble : ∀ a : G.QuotientPort hP, G.IsDoublePart (P := P) (G.portOwner hP a) →
       Assembly.Double (G.realizesPortPair hP a (G.quotientPieceMate hP a)))
    {s : Int} (hs : Light s) :
    ∃ t, Light t ∧ G.quotientPathTransfer hP path (G.realizesPortPair hP) s t := by
  unfold quotientPathTransfer
  apply Assembly.chain_light_forward _ _ hs
  intro T hT
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
  obtain ⟨hd, he⟩ := G.quotientPath_doubleStep hP path i
  rw [he]
  exact hDouble _ hd

/-- Once the remainder values are chosen, fill every path having a single
as one or both endpoints. No global coherence assumption on single-port
values is needed. A remainder-to-single path needs only a light value at
its already assigned remainder end. -/
theorem hasFlow_from_remainder_values
    (other : G.TerminalPort hP → G.TerminalPort hP)
    (path : (a : G.TerminalPort hP) → G.QuotientPath hP a.val)
    (hInv : ∀ a, other (other a) = a)
    (hNe : ∀ a, other a ≠ a)
    (hEnd : ∀ a, (path a).finish = (other a).val)
    (hCov : ∀ b, ∃ a, (path a).Visits b)
    (hDisj : ∀ a b, a ≠ b → a ≠ other b → ∀ c, (path a).Visits c → ¬ (path b).Visits c)
    (rval : G.TerminalPort hP → Int)
    (hR : ∀ i, G.IsRemainderPart (P := P) i → G.realizesTerminalValues hP rval i)
    (hRtoR : ∀ a, G.IsRemainderPart (P := P) (G.portOwner hP a.val) →
      G.IsRemainderPart (P := P) (G.portOwner hP (other a).val) →
      G.quotientPathTransfer hP (path a) (G.realizesPortPair hP) (rval a) (rval (other a)))
    (hRtoS : ∀ a, G.IsRemainderPart (P := P) (G.portOwner hP a.val) →
      ¬ G.IsRemainderPart (P := P) (G.portOwner hP (other a).val) → Light (rval a))
    (hSingle : ∀ a : G.TerminalPort hP, ¬ G.IsRemainderPart (P := P) (G.portOwner hP a.val) →
      ∀ s, Light s → ∃ f, G.LocalFlow (↑(G.part P (G.portOwner hP a.val)) : Set V) 8 f ∧
        f a.val.val.1 = s)
    (hDouble : ∀ a : G.QuotientPort hP, G.IsDoublePart (P := P) (G.portOwner hP a) →
      Assembly.Double (G.realizesPortPair hP a (G.quotientPieceMate hP a))) :
    G.HasFlow 8 := by
  classical
  let rem (a : G.TerminalPort hP) := G.IsRemainderPart (P := P) (G.portOwner hP a.val)
  have pairExt (a : G.TerminalPort hP) :
      ∃ s t, G.quotientPathTransfer hP (path a) (G.realizesPortPair hP) s t ∧
        (rem a → s = rval a) ∧ (rem (other a) → t = rval (other a)) ∧
        (¬ rem a → Light s) ∧ (¬ rem (other a) → Light t) := by
    by_cases ha : rem a <;> by_cases hb : rem (other a)
    · exact ⟨rval a, rval (other a), hRtoR a ha hb, by simp [ha, hb]⟩
    · obtain ⟨t, ht, hpath⟩ := G.quotientPath_light_forward hP (path a) hDouble (hRtoS a ha hb)
      exact ⟨rval a, t, hpath, by simp [ha, hb, ht]⟩
    · have hnon : ¬ rem (other (other a)) := by simpa [hInv] using ha
      obtain ⟨s, hs, hpath⟩ := G.quotientPath_light_forward hP (path (other a)) hDouble
        (hRtoS (other a) hb hnon)
      have hf : (path (other a)).finish = a.val := by rw [hEnd, hInv]
      have hpath' := G.quotientPathTransfer_reverse hP (path (other a)) (path a)
        (other a).property hf hpath
      exact ⟨s, rval (other a), hpath', by simp [ha, hb, hs]⟩
    · have htwo : Light (2 : Int) := Or.inl rfl
      obtain ⟨t, ht, hpath⟩ := G.quotientPath_light_forward hP (path a) hDouble htwo
      exact ⟨2, t, hpath, by simp [ha, hb, htwo, ht]⟩
  choose x y hPath hxR hyR hxS hyS using pairExt
  obtain ⟨anchor, hAnc, hAncInv⟩ := TerminalChains.exists_pair_anchor other hInv
  let tv (a : G.TerminalPort hP) := if anchor a = a then x a else y (other a)
  have tvPair (a : G.TerminalPort hP) (ha : anchor a = a) :
      tv a = x a ∧ tv (other a) = y a := by
    have hne : a ≠ other a := (hNe a).symm
    simp [tv, ha, hAncInv, hInv, hne]
  have tvRem (a : G.TerminalPort hP) (ha : rem a) : tv a = rval a := by
    by_cases h : anchor a = a
    · exact (tvPair a h).1.trans (hxR a ha)
    · obtain h' := (hAnc a).resolve_left h
      have h'' : anchor (other a) = other a := (hAncInv a).trans h'
      have ha' : rem (other (other a)) := by simpa [hInv] using ha
      simpa [hInv] using ((tvPair (other a) h'').2.trans (hyR (other a) ha'))
  have tvSingle (a : G.TerminalPort hP) (ha : ¬ rem a) : Light (tv a) := by
    by_cases h : anchor a = a
    · rw [(tvPair a h).1]
      exact hxS a ha
    · obtain h' := (hAnc a).resolve_left h
      have h'' : anchor (other a) = other a := (hAncInv a).trans h'
      have ha' : ¬ rem (other (other a)) := by simpa [hInv] using ha
      simpa [hInv] using (show Light (tv (other (other a))) by
        rw [(tvPair (other a) h'').2]
        exact hyS (other a) ha')
  apply G.hasFlow_of_compatible_terminal_values hP other path hInv hEnd hCov hDisj tv
  · intro i hd
    cases i with
    | inr C =>
      obtain ⟨f, hf, hval⟩ := hR (Sum.inr C) trivial
      refine ⟨f, hf, ?_⟩
      intro a ha
      have hr : rem a := by dsimp [rem]; rw [ha]; trivial
      exact (hval a ha).trans (tvRem a hr).symm
    | inl S =>
      have hcut : (G.boundary S.val).card = 1 :=
        ((hP.1 S.val S.property).1.2.2).resolve_right hd
      have hcard : Fintype.card (G.LocalPort hP (Sum.inl S)) = 1 := by
        rw [G.localPort_card]
        exact hcut
      obtain ⟨q, hq⟩ := Fintype.card_eq_one_iff.mp hcard
      have hfix : G.quotientPieceMate hP q.val = q.val :=
        (G.quotientPieceMate_fixed_iff hP q.val).mpr (q.property.symm ▸ hd)
      let a : G.TerminalPort hP := ⟨q.val, hfix⟩
      have ha : ¬ rem a := by
        change ¬ G.IsRemainderPart (P := P) (G.portOwner hP q.val)
        rw [q.property]
        exact id
      obtain ⟨f, hf, hx⟩ := hSingle a ha (tv a) (tvSingle a ha)
      refine ⟨f, q.property ▸ hf, ?_⟩
      intro b hb
      let r : G.LocalPort hP (Sum.inl S) := ⟨b.val, hb⟩
      have hEq : b = a := Subtype.ext
        (congrArg (fun r : G.LocalPort hP (Sum.inl S) => r.val) (hq r))
      rwa [hEq]
  · intro a
    by_cases h : anchor a = a
    · rw [(tvPair a h).1, (tvPair a h).2]
      exact hPath a
    · obtain h' := (hAnc a).resolve_left h
      have h'' : anchor (other a) = other a := (hAncInv a).trans h'
      have hp := hPath (other a)
      rw [← (tvPair (other a) h'').1, ← (tvPair (other a) h'').2, hInv] at hp
      apply G.quotientPathTransfer_reverse hP (path (other a)) (path a) (other a).property _ hp
      rw [hEnd, hInv]

end Flow8.SignedGraph

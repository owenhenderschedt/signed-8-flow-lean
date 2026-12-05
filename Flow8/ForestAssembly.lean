import Flow8.ConcreteAssembly

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

abbrev RemainderPart := {i : G.PartIndex P // G.IsRemainderPart (P := P) i}

abbrev RemainderPort (i : G.RemainderPart (P := P)) :=
  {a : G.TerminalPort hP // G.portOwner hP a.val = i.val}

def ValidRemainder (heavy : G.TerminalPort hP → Prop)
    (i : G.RemainderPart (P := P)) (f : G.RemainderPort hP i → Int) : Prop :=
  (∃ x : E → Int, G.LocalFlow (↑(G.part P i.val) : Set V) 8 x ∧
    ∀ a : G.RemainderPort hP i, x a.val.val.val.1 = f a) ∧
  ∀ a : G.RemainderPort hP i,
    (heavy a.val → Heavy (f a)) ∧ (¬ heavy a.val → Light (f a))

/-- Local extension at a remainder with the H/L classes specified by
`heavy`. The optional prescribed light port is D. -/
def RemainderOracle (heavy fixedAllowed : G.TerminalPort hP → Prop) : Prop :=
  ∀ i : G.RemainderPart (P := P), ∀ d : Option (G.RemainderPort hP i × Int),
    (∀ a t, d = some (a, t) → fixedAllowed a.val ∧ ¬ heavy a.val ∧ Light t) →
    ∃ f, G.ValidRemainder hP heavy i f ∧
      ∀ a t, d = some (a, t) → f a = t

/-- The finite wiring needed by the flow assembly. Paired terminal paths
joining remainders are either nonforest mixed links or forest links
oriented towards their child. -/
structure RemainderWiring (other : G.TerminalPort hP → G.TerminalPort hP) where
  depth : G.RemainderPart (P := P) → Nat
  inlet : (i : G.RemainderPart (P := P)) → Option (Assembly.Inlet (G.RemainderPort hP) i)
  heavy : G.TerminalPort hP → Prop
  fixedAllowed : G.TerminalPort hP → Prop
  parentDepth : ∀ i d, inlet i = some d → depth d.parent < depth i
  sourceLight : ∀ i d, inlet i = some d → ¬ heavy d.source.val
  targetLight : ∀ i d, inlet i = some d → ¬ heavy d.target.val
  targetAllowed : ∀ i d, inlet i = some d → fixedAllowed d.target.val
  heavyHasRemainderPartner : ∀ a, heavy a → G.IsRemainderPart (P := P) (G.portOwner hP (other a).val)
  linkCovered : ∀ a, G.IsRemainderPart (P := P) (G.portOwner hP a.val) →
    G.IsRemainderPart (P := P) (G.portOwner hP (other a).val) →
    (heavy a ∧ ¬ heavy (other a)) ∨ (¬ heavy a ∧ heavy (other a)) ∨
    (∃ i d, inlet i = some d ∧ d.source.val = a ∧ d.target.val = other a) ∨
    (∃ i d, inlet i = some d ∧ d.source.val = other a ∧ d.target.val = a)

theorem hasFlow_from_remainder_wiring
    (other : G.TerminalPort hP → G.TerminalPort hP)
    (path : (a : G.TerminalPort hP) → G.QuotientPath hP a.val)
    (hInv : ∀ a, other (other a) = a)
    (hNe : ∀ a, other a ≠ a)
    (hEnd : ∀ a, (path a).finish = (other a).val)
    (hCov : ∀ b, ∃ a, (path a).Visits b)
    (hDisj : ∀ a b, a ≠ b → a ≠ other b → ∀ c, (path a).Visits c → ¬ (path b).Visits c)
    (W : G.RemainderWiring hP other)
    (hR : G.RemainderOracle hP W.heavy W.fixedAllowed)
    (hSingle : ∀ a : G.TerminalPort hP, ¬ G.IsRemainderPart (P := P) (G.portOwner hP a.val) →
      ∀ s, Light s → ∃ f, G.LocalFlow (↑(G.part P (G.portOwner hP a.val)) : Set V) 8 f ∧
        f a.val.val.1 = s)
    (hDouble : ∀ a : G.QuotientPort hP, G.IsDoublePart (P := P) (G.portOwner hP a) →
      Assembly.Double (G.realizesPortPair hP a (G.quotientPieceMate hP a))) :
    G.HasFlow 8 := by
  classical
  let valid := G.ValidRemainder hP W.heavy
  let trans (i : G.RemainderPart (P := P)) (d : Assembly.Inlet (G.RemainderPort hP) i) :=
    G.quotientPathTransfer hP (path d.source.val) (G.realizesPortPair hP)
  have hRoot (i : G.RemainderPart (P := P)) : W.inlet i = none → ∃ f, valid i f := by
    intro _
    obtain ⟨f, hf, _⟩ := hR i none (by simp)
    exact ⟨f, hf⟩
  have hSource (i : G.RemainderPart (P := P)) (d : Assembly.Inlet (G.RemainderPort hP) i)
      (hd : W.inlet i = some d) (f) (hf : valid d.parent f) : Light (f d.source) :=
    (hf.2 d.source).2 (W.sourceLight i d hd)
  have hTrans (i : G.RemainderPart (P := P)) (d : Assembly.Inlet (G.RemainderPort hP) i)
      (_ : W.inlet i = some d) (s : Int) (hs : Light s) :
      ∃ t, Light t ∧ trans i d s t :=
    G.quotientPath_light_forward hP (path d.source.val) hDouble hs
  have hTarget (i : G.RemainderPart (P := P)) (d : Assembly.Inlet (G.RemainderPort hP) i)
      (hd : W.inlet i = some d) (t : Int) (ht : Light t) :
      ∃ f, valid i f ∧ f d.target = t := by
    obtain ⟨f, hf, hval⟩ := hR i (some (d.target, t)) (by
      intro a s he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨W.targetAllowed i d hd, W.targetLight i d hd, ht⟩)
    exact ⟨f, hf, hval _ _ rfl⟩
  obtain ⟨f, hf, hforest⟩ := Assembly.exists_light_forest_assignment
    W.depth W.inlet valid trans W.parentDepth hRoot hSource hTrans hTarget
  let rval (a : G.TerminalPort hP) :=
    if h : G.IsRemainderPart (P := P) (G.portOwner hP a.val) then
      f ⟨G.portOwner hP a.val, h⟩ ⟨a, rfl⟩ else 0
  have hRval (r : G.RemainderPart (P := P)) (p : G.RemainderPort hP r) : rval p.val = f r p := by
    obtain ⟨r, hr⟩ := r
    obtain ⟨a, (he : G.portOwner hP a.val = r)⟩ := p
    subst r
    simp [rval, hr]
  have hClass (a : G.TerminalPort hP)
      (ha : G.IsRemainderPart (P := P) (G.portOwner hP a.val)) :
      (W.heavy a → Heavy (rval a)) ∧ (¬ W.heavy a → Light (rval a)) := by
    let r : G.RemainderPart (P := P) := ⟨G.portOwner hP a.val, ha⟩
    let p : G.RemainderPort hP r := ⟨a, rfl⟩
    rw [hRval r p]
    exact (hf r).2 p
  have hDoub (a : G.TerminalPort hP)
      (ha : G.IsRemainderPart (P := P) (G.portOwner hP a.val))
      (hb : G.IsRemainderPart (P := P) (G.portOwner hP (other a).val)) :
      Assembly.Double (G.quotientPathTransfer hP (path a) (G.realizesPortPair hP)) := by
    have hlen : 2 ≤ (path a).halfLength := by
      cases hC : G.portOwner hP a.val with
      | inl c =>
        have h : G.IsRemainderPart (P := P) (Sum.inl c) := by rwa [← hC]
        exact h.elim
      | inr C =>
        cases hD : G.portOwner hP (other a).val with
        | inl c =>
          have h : G.IsRemainderPart (P := P) (Sum.inl c) := by rwa [← hD]
          exact h.elim
        | inr D =>
          exact G.quotientPath_nonempty_between_remainders hP (path a) hC
            ((hEnd a) ▸ hD)
    exact G.quotientPathTransfer_double hP (path a) (G.realizesPortPair hP) hDouble hlen
  have hForestVal (i : G.RemainderPart (P := P)) (d : Assembly.Inlet (G.RemainderPort hP) i)
      (hd : W.inlet i = some d) :
      G.quotientPathTransfer hP (path d.source.val) (G.realizesPortPair hP)
        (rval d.source.val) (rval d.target.val) := by
    rw [hRval _ d.source, hRval _ d.target]
    exact hforest i d hd
  apply G.hasFlow_from_remainder_values hP other path hInv hNe hEnd hCov hDisj rval
    _ _ _ hSingle hDouble
  · intro i hi
    let r : G.RemainderPart (P := P) := ⟨i, hi⟩
    obtain ⟨x, hx, hval⟩ := (hf r).1
    refine ⟨x, hx, ?_⟩
    intro a ha
    let p : G.RemainderPort hP r := ⟨a, ha⟩
    exact (hval p).trans (hRval r p).symm
  · intro a ha hb
    rcases W.linkCovered a ha hb with h | h | h | h
    · exact (hDoub a ha hb).2.2.1 _ _ ((hClass a ha).1 h.1) ((hClass (other a) hb).2 h.2)
    · exact (hDoub a ha hb).2.2.2 _ _ ((hClass a ha).2 h.1) ((hClass (other a) hb).1 h.2)
    · obtain ⟨i, d, hd, hs, ht⟩ := h
      have hrv := hForestVal i d hd
      rwa [hs, ht] at hrv
    · obtain ⟨i, d, hd, hs, ht⟩ := h
      have hrv := hForestVal i d hd
      rw [hs, ht] at hrv
      apply G.quotientPathTransfer_reverse hP (path (other a)) (path a) (other a).property _ hrv
      rw [hEnd, hInv]
  · intro a ha hb
    exact (hClass a ha).2 (fun h => hb (W.heavyHasRemainderPartner a h))

end Flow8.SignedGraph

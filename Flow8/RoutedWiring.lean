import Flow8.RemainderOracle
import Flow8.ForestWiring

namespace Flow8.SignedGraph

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

/-- Produce both the global forest wiring and its local extension oracle from
the same heavy/light labels on the same active port set. -/
theorem exists_remainder_wiring_and_oracle
    (hmax : G.MaximalCutPieceFamily P) (hn : P.Nonempty) (hc : G.underlying.Connected)
    (hDevos : DeVosBalancedSix.{u})
    (other : G.TerminalPort hP → G.TerminalPort hP)
    (hInv : ∀ a, other (other a) = a) (hNe : ∀ a, other a ≠ a) :
    ∃ W : G.RemainderWiring hP other, G.RemainderOracle hP W.heavy W.fixedAllowed := by
  classical
  let m := G.remainderLinkMate hP other hInv
  let own := G.remainderLinkOwner hP other
  obtain ⟨F⟩ := paired_port_forest m own
    (G.remainderLinkMate_involutive hP other hInv)
    (G.remainderLinkMate_ne hP other hInv hNe)
  let A := G.ActiveLinkPort hP other hInv F
  let R := G.RemainderPart (P := P)
  let owner (a : A) : R := own a.val
  let flip (a : A) : A := ⟨m a.val, (F.active_mate a.val).mpr a.property⟩
  have hflipInv (a : A) : flip (flip a) = a :=
    Subtype.ext (G.remainderLinkMate_involutive hP other hInv a.val)
  have hflipNe (a : A) : flip a ≠ a :=
    fun he => G.remainderLinkMate_ne hP other hInv hNe a.val (congrArg Subtype.val he)
  let Fibre (r : R) := {a : A // owner a = r}
  letI fintypes : ∀ r : R, Fintype (Fibre r) := fun r => Fintype.ofFinite _
  have hEven (r : R) : Even (Fintype.card (Fibre r)) := by
    let e : Fibre r ≃ {p : G.RemainderLinkPort hP other // F.active p ∧ own p = r} :=
      { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
        invFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact F.even_active r
  let incl (r : R) : Fibre r ↪ G.RemainderPort hP r :=
    { toFun := fun a => ⟨a.val.val.val, congrArg Subtype.val a.property⟩
      inj' := by
        intro a b he
        have h : a.val.val.val = b.val.val.val :=
          congrArg (fun p : G.RemainderPort hP r => p.val) he
        exact Subtype.ext (Subtype.ext (Subtype.ext h)) }
  let base (r : R) := G.leftShoreGraph (G.part P r.val)
  let atPort (r : R) := G.remainderPortAt hP r ∘ incl r
  have hconn (r : R) : (base r).underlying.Preconnected :=
    (G.remainderShore_connected hP hc r).preconnected
  obtain ⟨label, hLabel, hLocal⟩ :=
    exists_labelled_local_routes owner flip hflipInv hflipNe base atPort hconn hEven
  choose swap hinv hpaths hfp using hLocal
  let W := G.makeRemainderWiring hP other hInv F label hLabel
  refine ⟨W, ?_⟩
  apply G.remainderOracle_of_routed_labels hP hmax hn hc hDevos
    (G.activeTerminalHeavy hP other hInv F label)
    (G.activeTerminalUnused hP other hInv F)
    Fibre incl (fun _ a => label a.val) swap hinv hfp hpaths
  · intro r p
    constructor
    · rintro ⟨a, ha, hb⟩
      have hr : owner a = r := by
        apply Subtype.ext
        change G.portOwner hP a.val.val.val = r.val
        rw [ha]
        exact p.property
      exact ⟨⟨a, hr⟩, hb, Subtype.ext ha⟩
    · rintro ⟨a, ha, hb⟩
      exact ⟨a.val, congrArg Subtype.val hb, ha⟩
  · intro r a hn
    exact hn a.val rfl

end Flow8.SignedGraph

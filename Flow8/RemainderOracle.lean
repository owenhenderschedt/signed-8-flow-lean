import Flow8.RemainderPorts
import Flow8.RemainingLocal
import Flow8.PortRouting

namespace Flow8.SignedGraph

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

theorem portAtLocal_equiv_remainder (i : G.RemainderPart (P := P))
    (a : G.RemainderPort hP i) :
    G.portAtLocal (G.part P i.val) (G.remainderPortEquivBoundary hP i a) =
      G.remainderPortAt hP i a := by
  apply Subtype.ext
  let e := a.val.val.val.1
  let b := a.val.val.val.2
  let S := G.part P i.val
  let p := G.remainderPortEquivBoundary hP i a
  have hp : p.val = e := rfl
  have ha : G.vertex e b ∈ S := (G.remainderPortAt hP i a).property
  have hb : (G.vertex e false ∈ S) ≠ (G.vertex e true ∈ S) :=
    (G.mem_boundary_iff).mp (hp ▸ p.property)
  change G.vertex p.val (G.portEndIndex S p) = G.vertex e b
  unfold portEndIndex
  rw [hp]
  cases h : b
  · rw [h] at ha
    simp [ha]
  · rw [h] at ha
    have hf : G.vertex e false ∉ S := fun hm =>
      hb (propext ⟨fun _ => ha, fun _ => hm⟩)
    simp [hf]

/-- The local extension is available at every remainder when its active ports
have paired routes, and the optionally prescribed port is inactive. -/
theorem remainderOracle_of_routed_labels
    (hmax : G.MaximalCutPieceFamily P) (hn : P.Nonempty) (hc : G.underlying.Connected)
    (hDevos : DeVosBalancedSix.{u})
    (heavy fixedAllowed : G.TerminalPort hP → Prop)
    (A : G.RemainderPart (P := P) → Type u)
    (incl : ∀ i, A i ↪ G.RemainderPort hP i)
    (label : ∀ i, A i → Bool)
    (swap : ∀ i, A i → A i)
    (hinv : ∀ i a, swap i (swap i a) = a)
    (hflip : ∀ i a, label i (swap i a) = !(label i a))
    (hpaths : ∀ i, (G.leftShoreGraph (G.part P i.val)).PairedRoutes
      (G.remainderPortAt hP i ∘ incl i) (swap i))
    (hclass : ∀ i (p : G.RemainderPort hP i),
      heavy p.val ↔ ∃ a : A i, label i a = true ∧ incl i a = p)
    (hInactive : ∀ i (a : A i), ¬ fixedAllowed (incl i a).val) :
    G.RemainderOracle hP heavy fixedAllowed := by
  classical
  intro i req hreq
  let S := G.part P i.val
  let LP := G.RemainderPort hP i
  let X : PortLabels (A i) LP := {
    includePort := incl i
    label := label i
    fixed := fun p => ∃ t, req = some (p, t)
    fixed_disjoint := by
      intro a h
      obtain ⟨t, ht⟩ := h
      exact hInactive i a (hreq _ _ ht).1
  }
  haveI : Finite (A i) := Finite.of_injective (incl i) (incl i).injective
  haveI : Subsingleton X.D := X.fixed_subsingleton (by
    intro p q hp hq
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact congrArg Prod.fst (Option.some.inj (hs.symm.trans ht)))
  let dval (q : X.D) : ℤ := q.property.choose
  have hdval (q : X.D) : req = some (q.val, dval q) := q.property.choose_spec
  have hvalues (q : X.D) : Light (dval q) := (hreq _ _ (hdval q)).2.2
  let eqBoundary := G.remainderPortEquivBoundary hP i
  let π := X.portEquiv.trans eqBoundary
  let base := G.leftShoreGraph S
  let Y := G.remainingData S π dval (fun _ => 0) (fun _ => false)
  have hre : Nonempty Y.Routes :=
    X.remaining_routes base (G.remainderPortAt hP i) Y rfl
      (fun h => (G.portAtLocal_equiv_remainder hP i (X.includePort h.val)).symm)
      (fun l => (G.portAtLocal_equiv_remainder hP i l.val).symm)
      (swap i) (hinv i) (hflip i) (hpaths i)
  let paths := Classical.choice hre
  have hconn := G.remainderShore_connected hP hc i
  have hSn : S.Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    exact ⟨v.val, v.property⟩
  have hcut : ∀ U : Finset V, U.Nonempty → U ⊆ S → 3 ≤ (G.boundary U).card :=
    G.remainderShore_boundary_ge_three hmax hn hc i
  have htotal := Fintype.card_congr π
  rw [Fintype.card_sum, Fintype.card_sum] at htotal
  change Fintype.card X.H + (Fintype.card X.L + Fintype.card X.D) =
    Fintype.card (G.Ports S) at htotal
  have hPorts : 3 ≤ Fintype.card (G.Ports S) := by
    rw [Fintype.card_coe]
    exact hcut S hSn (Finset.Subset.refl _)
  have hPair : Fintype.card X.H ≤ Fintype.card X.L :=
    Fintype.card_le_of_injective _ (X.pairedLight_injective (swap i) (hflip i) (hinv i))
  have hD : Fintype.card X.D ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hsize : 2 ≤ Fintype.card X.L + Fintype.card X.D := by omega
  have hL : 0 < Fintype.card X.L := by omega
  haveI : Nonempty X.L := Fintype.card_pos_iff.mp hL
  obtain ⟨x, hx, hH, hL', hD'⟩ := G.local_remaining_extension S π dval hDevos
    hconn (fun _ hU hUs => hcut _ hU hUs.le) hsize hvalues paths
  let f (p : LP) : ℤ := x (eqBoundary p).val
  have hxf (p : LP) : x p.val.val.val.1 = f p := rfl
  have hfx (p : LP) : f p = x p.val.val.val.1 := rfl
  have valD (q : X.D) : f q.val = dval q := hD' q
  refine ⟨f, ⟨⟨x, hx, hxf⟩, ?_⟩, ?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨a, ha, he⟩ := (hclass i p).mp hp
      have hf : Heavy (f (incl i a)) := hH ⟨a, ha⟩
      exact he ▸ hf
    · intro hp
      by_cases hfix : X.fixed p
      · let q : X.D := ⟨p, hfix⟩
        change Light (f q.val)
        rw [valD q]
        exact hvalues q
      · let l : X.L := ⟨p, hfix, fun a ha he => hp ((hclass i p).mpr ⟨a,ha,he⟩)⟩
        exact hL' l
  · intro a t h
    let q : X.D := ⟨a, ⟨t,h⟩⟩
    have heq : dval q = t := congrArg Prod.snd (Option.some.inj ((hdval q).symm.trans h))
    exact (valD q).trans heq

end Flow8.SignedGraph

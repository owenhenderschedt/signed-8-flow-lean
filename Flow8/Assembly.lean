import Flow8.Basic

namespace Flow8.Assembly

abbrev Transfer := Int → Int → Prop

/-- A two-port cut-piece allows light-to-light propagation in both directions,
and allows every mixed heavy/light pair. A transfer means that local witnesses
exist with those exact values in the fixed bidirection. -/
def Double (A : Transfer) : Prop :=
  (∀ s, Light s → ∃ t, Light t ∧ A s t) ∧
  (∀ t, Light t → ∃ s, Light s ∧ A s t) ∧
  (∀ s t, Heavy s → Light t → A s t) ∧
  (∀ s t, Light s → Heavy t → A s t)

/-- A one-port cut-piece permits any light value at its port. -/
def Single (A : Int → Prop) : Prop := ∀ s, Light s → A s

def comp (A B : Transfer) : Transfer := fun s t => ∃ u, A s u ∧ B u t

/-- A zero-length chain identifies the two edge values. Each nonempty step
assigns the *same* value to the two uses of the shared joining edge. -/
def chain : List Transfer → Transfer
  | [], s, t => s = t
  | A :: rest, s, t => comp A (chain rest) s t

theorem Double.comp {A B : Transfer} (ha : Double A) (hb : Double B) :
    Double (Assembly.comp A B) := by
  rcases ha with ⟨haf, har, hahl, halh⟩
  rcases hb with ⟨hbf, hbr, hbhl, hblh⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨u, hu, hsu⟩ := haf s hs
    obtain ⟨t, ht, hut⟩ := hbf u hu
    exact ⟨t, ht, u, hsu, hut⟩
  · intro t ht
    obtain ⟨u, hu, hut⟩ := hbr t ht
    obtain ⟨s, hs, hsu⟩ := har u hu
    exact ⟨s, hs, u, hsu, hut⟩
  · intro s t hs ht
    obtain ⟨u, hu, hut⟩ := hbr t ht
    exact ⟨u, hahl s u hs hu, hut⟩
  · intro s t hs ht
    obtain ⟨u, hu, hsu⟩ := haf s hs
    exact ⟨u, hsu, hblh u t hu ht⟩

@[simp] theorem chain_nil (s t : Int) : chain [] s t ↔ s = t := Iff.rfl

@[simp] theorem chain_singleton (A : Transfer) (s t : Int) :
    chain [A] s t ↔ A s t := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro h
    exact ⟨t, h, rfl⟩

theorem chain_double (As : List Transfer) (hn : As ≠ [])
    (hAs : ∀ A ∈ As, Double A) : Double (chain As) := by
  induction As with
  | nil => exact (hn rfl).elim
  | cons A rest ih =>
    have ha : Double A := hAs A (by simp)
    cases rest with
    | nil =>
      have heq : chain [A] = A := by
        funext s t
        exact propext (chain_singleton A s t)
      rwa [heq]
    | cons B Bs =>
      refine ha.comp (ih (by simp) ?_)
      intro C hC
      exact hAs C (List.mem_cons_of_mem _ hC)

theorem chain_light_forward (As : List Transfer) (hAs : ∀ A ∈ As, Double A)
    {s : Int} (hs : Light s) : ∃ t, Light t ∧ chain As s t := by
  by_cases hn : As = []
  · subst As
    exact ⟨s, hs, rfl⟩
  · exact (chain_double As hn hAs).1 s hs

theorem chain_end_single (As : List Transfer) (hAs : ∀ A ∈ As, Double A)
    {B : Int → Prop} (hb : Single B) {s : Int} (hs : Light s) :
    ∃ t, chain As s t ∧ B t := by
  obtain ⟨t, ht, hst⟩ := chain_light_forward As hAs hs
  exact ⟨t, hst, hb t ht⟩

theorem chain_between_singles (As : List Transfer) (hAs : ∀ A ∈ As, Double A)
    {A B : Int → Prop} (ha : Single A) (hb : Single B) :
    ∃ s t, A s ∧ chain As s t ∧ B t := by
  have htwo : Light 2 := Or.inl rfl
  obtain ⟨t, hst, ht⟩ := chain_end_single As hAs hb htwo
  exact ⟨2, t, ha 2 htwo, hst, ht⟩

theorem chain_closed (A B : Transfer) (rest : List Transfer)
    (hAs : ∀ C ∈ A :: B :: rest, Double C) :
    ∃ z, chain (A :: B :: rest) z z := by
  have ha : Double A := hAs A (by simp)
  have hb : Double (chain (B :: rest)) := by
    refine chain_double (B :: rest) (by simp) ?_
    intro C hC
    exact hAs C (List.mem_cons_of_mem _ hC)
  have htwo : Light 2 := Or.inl rfl
  have hsix : Heavy 6 := rfl
  exact ⟨6, 2, ha.2.2.1 6 2 hsix htwo, hb.2.2.2 2 6 htwo hsix⟩

theorem chain_indexed_iff (As : List Transfer) (s t : Int) :
    chain As s t ↔ ∃ x : Nat → Int, x 0 = s ∧ x As.length = t ∧
      ∀ (i : Nat) (hi : i < As.length), As[i] (x i) (x (i + 1)) := by
  induction As generalizing s t with
  | nil =>
    constructor
    · intro h
      refine ⟨fun _ => s, rfl, h, ?_⟩
      exact fun i hi => (Nat.not_lt_zero i hi).elim
    · rintro ⟨x, hx, ht, _⟩
      exact hx.symm.trans ht
  | cons A As ih =>
    constructor
    · rintro ⟨u, hA, hAs⟩
      obtain ⟨y, hy, hz, hel⟩ := (ih u t).mp hAs
      let x : Nat → Int
        | 0 => s
        | j + 1 => y j
      refine ⟨x, rfl, hz, ?_⟩
      intro i hi
      cases i with
      | zero =>
        change A s (y 0)
        rw [hy]
        exact hA
      | succ j =>
        have h : j < As.length := by simpa using hi
        exact hel j h
    · rintro ⟨x, hx, ht, hel⟩
      refine ⟨x 1, ?_, (ih (x 1) t).mpr ?_⟩
      · have h := hel 0 (by simp)
        simpa [hx] using h
      · refine ⟨fun j => x (j + 1), rfl, ht, ?_⟩
        intro j hj
        exact hel (j + 1) (by simpa using hj)

universe u v

/-- The entering forest path at a nonroot. Its ends are ports of the parent
and child, respectively. The indices prevent confusing the two local graphs,
even if the original graph had parallel edges. -/
structure Inlet {R : Type u} (Port : R → Type v) (r : R) where
  parent : R
  source : Port parent
  target : Port r

/-- Given a strictly smaller depth at each parent, independent root choices,
and the ability to extend across the parent link with any valid parent
assignment, all the local choices can be made consistently. -/
theorem exists_forest_assignment {R : Type u} {Port : R → Type v}
    (depth : R → Nat) (inlet : (r : R) → Option (Inlet Port r))
    (valid : (r : R) → (Port r → Int) → Prop)
    (transfer : (r : R) → Inlet Port r → Transfer)
    (hdepth : ∀ r i, inlet r = some i → depth i.parent < depth r)
    (hroot : ∀ r, inlet r = none → ∃ f, valid r f)
    (hstep : ∀ r i, inlet r = some i → ∀ p, valid i.parent p →
      ∃ f, valid r f ∧ transfer r i (p i.source) (f i.target)) :
    ∃ f : (r : R) → Port r → Int,
      (∀ r, valid r (f r)) ∧
      (∀ r i, inlet r = some i → transfer r i (f i.parent i.source) (f r i.target)) := by
  classical
  let localFlow (r : R) := {f : Port r → Int // valid r f}
  let rel (p r : R) : Prop := depth p < depth r
  have hwf : WellFounded rel := InvImage.wf depth Nat.lt_wfRel.wf
  let build (r : R) (rec : (p : R) → rel p r → localFlow p) : localFlow r :=
    match he : inlet r with
    | none => ⟨(hroot r he).choose, (hroot r he).choose_spec⟩
    | some i =>
        let p := rec i.parent (hdepth r i he)
        let hex := hstep r i he p.val p.property
        ⟨hex.choose, hex.choose_spec.1⟩
  let sol : (r : R) → localFlow r := hwf.fix build
  have hsol (r : R) : sol r = build r (fun p _ => sol p) := hwf.fix_eq build r
  refine ⟨fun r => (sol r).val, fun r => (sol r).property, ?_⟩
  intro r i hr
  change transfer r i ((sol i.parent).val i.source) ((sol r).val i.target)
  conv => rhs; rw [hsol r]
  simp only [build]
  split
  · rename_i hn
    rw [hr] at hn
    contradiction
  · rename_i j hj
    have hij : i = j := Option.some.inj (hr.symm.trans hj)
    subst j
    exact (hstep r i hr _ (sol i.parent).property).choose_spec.2

/-- Root availability is the unconstrained case of the remaining-component
extension. At a nonroot, the parent supplies a light value and the path
can transfer it to some light value, which the local extension can prescribe. -/
theorem exists_light_forest_assignment {R : Type u} {Port : R → Type v}
    (depth : R → Nat) (inlet : (r : R) → Option (Inlet Port r))
    (valid : (r : R) → (Port r → Int) → Prop)
    (transfer : (r : R) → Inlet Port r → Transfer)
    (hdepth : ∀ r i, inlet r = some i → depth i.parent < depth r)
    (hroot : ∀ r, inlet r = none → ∃ f, valid r f)
    (hsource : ∀ r i, inlet r = some i → ∀ p, valid i.parent p → Light (p i.source))
    (htransfer : ∀ r i, inlet r = some i → ∀ s, Light s →
      ∃ t, Light t ∧ transfer r i s t)
    (htarget : ∀ r i, inlet r = some i → ∀ t, Light t →
      ∃ f, valid r f ∧ f i.target = t) :
    ∃ f : (r : R) → Port r → Int,
      (∀ r, valid r (f r)) ∧
      (∀ r i, inlet r = some i → transfer r i (f i.parent i.source) (f r i.target)) := by
  refine exists_forest_assignment depth inlet valid transfer hdepth hroot ?_
  intro r i hr p hp
  obtain ⟨t, ht, hpt⟩ := htransfer r i hr _ (hsource r i hr p hp)
  obtain ⟨f, hf, hft⟩ := htarget r i hr t ht
  exact ⟨f, hf, hft ▸ hpt⟩

universe w x

/-- Two exposed ports of a nonempty cut-piece path. They may belong to
the same remaining component, in which case this link represents a loop. -/
structure Link {R : Type u} (Port : R → Type v) where
  left : R
  right : R
  leftPort : Port left
  rightPort : Port right
  realizes : Transfer

/-- The exposed port of a cut-piece path whose far end is a single. -/
structure Tail {R : Type u} (Port : R → Type v) where
  root : R
  rootPort : Port root
  realizes : Int → Prop

/-- Glueable boundary data for the whole assembly. A forest link is
processed at its child. The nonforest links are checked independently
because their ends are prescribed opposite magnitude classes. -/
theorem exists_full_path_assignment
    {R : Type u} {O : Type w} {U : Type x} {Port : R → Type v}
    (depth : R → Nat) (inlet : (r : R) → Option (Inlet Port r))
    (valid : (r : R) → (Port r → Int) → Prop)
    (transfer : (r : R) → Inlet Port r → Transfer)
    (other : O → Link Port) (tail : U → Tail Port)
    (hdepth : ∀ r i, inlet r = some i → depth i.parent < depth r)
    (hroot : ∀ r, inlet r = none → ∃ f, valid r f)
    (hsource : ∀ r i, inlet r = some i → ∀ p, valid i.parent p → Light (p i.source))
    (htransfer : ∀ r i, inlet r = some i → ∀ s, Light s →
      ∃ t, Light t ∧ transfer r i s t)
    (htarget : ∀ r i, inlet r = some i → ∀ t, Light t →
      ∃ f, valid r f ∧ f i.target = t)
    (hOther : ∀ o, Double (other o).realizes)
    (hOtherClasses : ∀ o f g, valid (other o).left f → valid (other o).right g →
      (Heavy (f (other o).leftPort) ∧ Light (g (other o).rightPort)) ∨
      (Light (f (other o).leftPort) ∧ Heavy (g (other o).rightPort)))
    (hTail : ∀ i, Single (tail i).realizes)
    (hTailLight : ∀ i f, valid (tail i).root f → Light (f (tail i).rootPort)) :
    ∃ f : (r : R) → Port r → Int,
      (∀ r, valid r (f r)) ∧
      (∀ r i, inlet r = some i → transfer r i (f i.parent i.source) (f r i.target)) ∧
      (∀ o, (other o).realizes (f (other o).left (other o).leftPort)
                              (f (other o).right (other o).rightPort)) ∧
      (∀ i, (tail i).realizes (f (tail i).root (tail i).rootPort)) := by
  obtain ⟨f, hv, hf⟩ := exists_light_forest_assignment depth inlet valid transfer
    hdepth hroot hsource htransfer htarget
  refine ⟨f, hv, hf, ?_, ?_⟩
  · intro o
    rcases hOtherClasses o _ _ (hv _) (hv _) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hOther o).2.2.1 _ _ h1 h2
    · exact (hOther o).2.2.2 _ _ h1 h2
  · intro i
    exact hTail i _ (hTailLight i _ (hv _))

end Flow8.Assembly

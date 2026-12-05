import Flow8.Factor
import Flow8.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Flow8

/-! The all-outward auxiliary multigraph in the remaining-component argument.
An edge is represented by its two indexed ends, including when it is a loop. -/

namespace Remaining

universe u v w x

structure Data (R : Type u) (E : Type v) (H : Type w) (L : Type x) where
  ends : E → Bool → R
  positive : E → Bool
  heavyAt : H → R
  lightAt : L → R
  fixedPort : Option (R × ℤ)
  /-- A residue at end zero, written using indices for the nonzero residues 1 through 5. -/
  seed : E → Fin 5
  /-- The nonzero even residue at each light port. -/
  lightSeed : L → Bool

namespace Data

variable {R : Type u} {E : Type v} {H : Type w} {L : Type x}
variable (A : Data R E H L)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Positive := {e : E // A.positive e = true}

abbrev Vertex := Option (R ⊕ A.Positive)
abbrev Edge (n : ℕ) := E ⊕ (A.Positive ⊕ (H ⊕ (L ⊕ Fin n)))

def original (r : R) : A.Vertex := some (.inl r)
def middle (e : A.Positive) : A.Vertex := some (.inr e)
def terminal : A.Vertex := none

def base {n : ℕ} (e : E) : A.Edge n := .inl e
def sub {n : ℕ} (e : A.Positive) : A.Edge n := .inr (.inl e)
def heavy {n : ℕ} (h : H) : A.Edge n := .inr (.inr (.inl h))
def light {n : ℕ} (l : L) : A.Edge n := .inr (.inr (.inr (.inl l)))
def slack {n : ℕ} (i : Fin n) : A.Edge n := .inr (.inr (.inr (.inr i)))

def auxEnds {n : ℕ} : A.Edge n → Bool → A.Vertex
  | .inl e, false => A.original (A.ends e false)
  | .inl e, true => if h : A.positive e = true then
      A.middle ⟨e, h⟩ else A.original (A.ends e true)
  | .inr (.inl e), false => A.middle e
  | .inr (.inl e), true => A.original (A.ends e true)
  | .inr (.inr (.inl h)), _ => A.original (A.heavyAt h)
  | .inr (.inr (.inr (.inl l))), false => A.original (A.lightAt l)
  | .inr (.inr (.inr (.inl _))), true => A.terminal
  | .inr (.inr (.inr (.inr _))), _ => A.terminal

@[simp] theorem aux_base_false {n : ℕ} (e : E) :
    A.auxEnds (A.base (n := n) e) false = A.original (A.ends e false) := rfl

@[simp] theorem aux_base_true_positive {n : ℕ} (e : A.Positive) :
    A.auxEnds (A.base (n := n) e) true = A.middle e := dif_pos e.property

@[simp] theorem aux_base_true_negative {n : ℕ} (e : E) (h : A.positive e = false) :
    A.auxEnds (A.base (n := n) e) true = A.original (A.ends e true) :=
  dif_neg (by simp [h])

@[simp] theorem aux_sub_false {n : ℕ} (e : A.Positive) :
    A.auxEnds (A.sub (n := n) e) false = A.middle e := rfl

@[simp] theorem aux_sub_true {n : ℕ} (e : A.Positive) :
    A.auxEnds (A.sub (n := n) e) true = A.original (A.ends e true) := rfl

@[simp] theorem aux_heavy {n : ℕ} (h : H) (b : Bool) :
    A.auxEnds (A.heavy (n := n) h) b = A.original (A.heavyAt h) := by cases b <;> rfl

@[simp] theorem aux_light_false {n : ℕ} (l : L) :
    A.auxEnds (A.light (n := n) l) false = A.original (A.lightAt l) := rfl

@[simp] theorem aux_light_true {n : ℕ} (l : L) :
    A.auxEnds (A.light (n := n) l) true = A.terminal := rfl

@[simp] theorem aux_slack {n : ℕ} (i : Fin n) (b : Bool) :
    A.auxEnds (A.slack i) b = A.terminal := by cases b <;> rfl

def lightResidue (b : Bool) : Fin 5 := if b then 3 else 1

def auxResidue {n : ℕ} : A.Edge n → Fin 5
  | .inl e => A.seed e
  | .inr (.inl e) => (A.seed e).rev
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl l))) => lightResidue (A.lightSeed l)
  | .inr (.inr (.inr (.inr _))) => 2

def fixedAt [DecidableEq R] (r : R) : ℤ :=
  match A.fixedPort with
  | none => 0
  | some (s, x) => if r = s then x else 0

/-- An ordinary edge-walk over an incidence representation, retaining concrete edges. -/
inductive Walk {V : Type*} {I : Type*} (ends : I → Bool → V) : V → V → Type _ where
  | nil (v : V) : Walk ends v v
  | cons (e : I) (b : Bool) {w : V} (tail : Walk ends (ends e (!b)) w) :
      Walk ends (ends e b) w

namespace Walk

variable {V I : Type*} {ends : I → Bool → V}

def edges {a b : V} : Walk ends a b → List I
  | .nil _ => []
  | .cons e _ t => e :: t.edges

def append {a b c : V} (p : Walk ends a b) (q : Walk ends b c) : Walk ends a c :=
  match p with
  | .nil _ => q
  | .cons e h t => .cons e h (t.append q)

@[simp] theorem edges_append {a b c : V} (p : Walk ends a b) (q : Walk ends b c) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons e h t ih => simp [append, edges, ih]

theorem findsCrossing {a b : V} (P : V → Prop) (p : Walk ends a b)
    (na : ¬ P a) (yb : P b) :
    ∃ e ∈ p.edges, ∃ h : Bool, ¬ P (ends e h) ∧ P (ends e (!h)) := by
  classical
  induction p with
  | nil => exact (na yb).elim
  | cons e h t ih =>
    by_cases hy : P (ends e (!h))
    · exact ⟨e, by simp [edges], h, na, hy⟩
    · obtain ⟨e', he', h', hna, hyb⟩  := ih hy yb
      exact ⟨e', by simp [edges, he'], h', hna, hyb⟩

end Walk

def Walk.cast {V I : Type*} {ends : I → Bool → V} {a b c d : V}
    (p : Walk ends a b) (ha : a = c) (hb : b = d) : Walk ends c d := by
  subst c
  subst d
  exact p

@[simp] theorem Walk.edges_cast {V I : Type*} {ends : I → Bool → V} {a b c d : V}
    (p : Walk ends a b) (ha : a = c) (hb : b = d) :
    (p.cast ha hb).edges = p.edges := by
  subst c
  subst d
  rfl

private def baseStep {n : ℕ} (e : A.Edge n) (b : Bool) :
    Walk (A.auxEnds (n := n)) (A.auxEnds e b) (A.auxEnds e (!b)) := .cons e b (.nil _)

@[simp] private theorem edges_baseStep {n : ℕ} (e : A.Edge n) (b : Bool) :
    (A.baseStep e b).edges = [e] := rfl

def liftStep {n : ℕ} (e : E) (b : Bool) :
    Walk (A.auxEnds (n := n)) (A.original (A.ends e b)) (A.original (A.ends e (!b))) :=
  if h : A.positive e = true then
    let ep : A.Positive := ⟨e, h⟩
    match b with
    | false =>
      ((A.baseStep (A.base e) false).cast rfl (dif_pos h)).append (A.baseStep (A.sub ep) false)
    | true =>
      (A.baseStep (A.sub ep) true).append ((A.baseStep (A.base e) true).cast (dif_pos h) rfl)
  else
    (A.baseStep (A.base e) b).cast
      (by cases b <;> simp [auxEnds, base, h]) (by cases b <;> simp [auxEnds, base, h])

def liftWalk {n : ℕ} {r s : R} (p : Walk A.ends r s) :
    Walk (A.auxEnds (n := n)) (A.original r) (A.original s) :=
  match p with
  | .nil _ => .nil _
  | .cons e b t => (A.liftStep e b).append (liftWalk t)

def origin {n : ℕ} : A.Edge n → (E ⊕ (H ⊕ (L ⊕ Fin n)))
  | .inl e => .inl e
  | .inr (.inl e) => .inl e
  | .inr (.inr q) => .inr q

theorem origin_liftStep {n : ℕ} (e : E) (b : Bool)
    {q : A.Edge n} (hq : q ∈ (A.liftStep (n := n) e b).edges) :
    A.origin q = .inl e := by
  by_cases hp : A.positive e = true
  · cases b
    · rw [liftStep, dif_pos hp] at hq
      erw [Walk.edges_append, Walk.edges_cast, edges_baseStep, edges_baseStep,
        List.mem_append, List.mem_singleton, List.mem_singleton] at hq
      rcases hq with rfl|rfl <;> rfl
    · rw [liftStep, dif_pos hp] at hq
      erw [Walk.edges_append, Walk.edges_cast, edges_baseStep, edges_baseStep,
        List.mem_append, List.mem_singleton, List.mem_singleton] at hq
      rcases hq with rfl|rfl <;> rfl
  · rw [liftStep, dif_neg hp, Walk.edges_cast, edges_baseStep, List.mem_singleton] at hq
    subst q
    rfl

theorem origin_liftWalk {n : ℕ} {r s : R} (p : Walk A.ends r s)
    {q : A.Edge n} (hq : q ∈ (A.liftWalk (n := n) p).edges) :
    ∃ e ∈ p.edges, A.origin q = .inl e := by
  induction p with
  | nil r => simp [liftWalk, Walk.edges] at hq
  | cons e b t ih =>
    simp only [liftWalk, Walk.edges_append, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨e, by simp [Walk.edges], A.origin_liftStep e b hq⟩
    · obtain ⟨f, hf, ho⟩ := ih hq
      exact ⟨f, by simp [Walk.edges, hf], ho⟩

def portWalk {n : ℕ} {r : R} (l : L) (p : Walk A.ends r (A.lightAt l)) :
    Walk (A.auxEnds (n := n)) (A.original r) A.terminal :=
  (A.liftWalk p).append (A.baseStep (A.light l) false)

theorem origin_portWalk {n : ℕ} {r : R} (l : L) (p : Walk A.ends r (A.lightAt l))
    {q : A.Edge n} (hq : q ∈ (A.portWalk (n := n) l p).edges) :
    (∃ e ∈ p.edges, A.origin q = .inl e) ∨ q = A.light l := by
  erw [portWalk, Walk.edges_append, edges_baseStep, List.mem_append, List.mem_singleton] at hq
  exact hq.imp (A.origin_liftWalk p) id

/-- Edge-disjoint routes pair heavy ports with distinct light ports. -/
structure Routes where
  pair : H → L
  pair_injective : Function.Injective pair
  path (h : H) : Walk A.ends (A.heavyAt h) (A.lightAt (pair h))
  disjoint {h g : H} (hneq : h ≠ g) {e : E} :
    e ∈ (path h).edges → e ∉ (path g).edges

theorem Routes.lift_disjoint {n : ℕ} (P : A.Routes) {h g : H} (hneq : h ≠ g)
    {q : A.Edge n} (hh : q ∈ (A.portWalk (P.pair h) (P.path h)).edges)
    (hg : q ∈ (A.portWalk (P.pair g) (P.path g)).edges) : False := by
  rcases A.origin_portWalk (P.pair h) (P.path h) hh with ⟨e, he, hq⟩ | hq <;>
    rcases A.origin_portWalk (P.pair g) (P.path g) hg with ⟨f, hf, hq'⟩ | hq'
  · have : e = f := Sum.inl.inj (hq.symm.trans hq')
    subst f
    exact P.disjoint hneq he hf
  · subst q
    cases hq
  · subst q
    cases hq'
  · exact hneq (P.pair_injective (by simpa [light] using hq.symm.trans hq'))

/-- The concrete edge crosses a vertex predicate. The chosen end lies outside. -/
def Crosses {V I : Type*} (ends : I → Bool → V) (P : V → Prop) (e : I) : Prop :=
  ∃ b : Bool, ¬ P (ends e b) ∧ P (ends e (!b))

/-- Splitting positive edges does not reduce any cut between retained vertices. -/
theorem original_cut_injects {n : ℕ} (P : A.Vertex → Prop) :
    ∃ f : {e : E // Crosses A.ends (P ∘ A.original) e} →
      {q : A.Edge n // Crosses A.auxEnds P q}, Function.Injective f := by
  classical
  let X := {e : E // Crosses A.ends (P ∘ A.original) e}
  have h : ∀ e : X, ∃ q : {q : A.Edge n // Crosses A.auxEnds P q}, A.origin (n := n) q.val = .inl e.1 := by
    intro e
    obtain ⟨b, hb, hb'⟩ := e.2
    obtain ⟨q, hq, hcross⟩ := (A.liftStep (n := n) e.1 b).findsCrossing P hb hb'
    exact ⟨⟨q, hcross⟩, A.origin_liftStep e.1 b hq⟩
  refine ⟨fun e => Classical.choose (h e), ?_⟩
  intro e e' he
  apply Subtype.ext
  apply Sum.inl.inj (β := H ⊕ (L ⊕ Fin n))
  calc
    Sum.inl e.1 = A.origin (Classical.choose (h e)).1 := (Classical.choose_spec (h e)).symm
    _ = A.origin (Classical.choose (h e')).1 := congrArg (fun q : {q : A.Edge n // Crosses A.auxEnds P q} => A.origin (n := n) q.val) he
    _ = Sum.inl e'.1 := Classical.choose_spec (h e')

/-- Charge each heavy port outside the terminal component to a distinct edge
entering the terminal component. Restricting the ports to any subset preserves
the injection, in particular to the counted components in the factor proof. -/
theorem Routes.heavy_cut_injects {n : ℕ} (P : A.Routes) (C : A.Vertex → Prop)
    (hz : C A.terminal) (Q : H → Prop)
    (hq : ∀ h, Q h → ¬ C (A.original (A.heavyAt h))) :
    ∃ f : {h : H // Q h} → {q : A.Edge n // Crosses A.auxEnds C q},
      Function.Injective f := by
  classical
  have h : ∀ i : {h : H // Q h}, ∃ q : {q : A.Edge n // Crosses A.auxEnds C q},
      q.1 ∈ (A.portWalk (P.pair i.1) (P.path i.1)).edges := by
    intro i
    obtain ⟨q, hm, hc⟩ :=
      (A.portWalk (n := n) (P.pair i.1) (P.path i.1)).findsCrossing C (hq i.1 i.2) hz
    exact ⟨⟨q, hc⟩, hm⟩
  refine ⟨fun i => Classical.choose (h i), ?_⟩
  intro i j hij
  apply Subtype.ext
  by_cases hn : i.val = j.val
  · exact hn
  · exfalso
    have hi := Classical.choose_spec (h i)
    have hj := Classical.choose_spec (h j)
    change Classical.choose (h i) = Classical.choose (h j) at hij
    rw [← hij] at hj
    exact Routes.lift_disjoint A P hn hi hj

section Finite

open scoped BigOperators

variable [Fintype R] [Fintype E] [Fintype H] [Fintype L]
variable [DecidableEq R] [DecidableEq E]

def network (n : ℕ) : FactorNetwork A.Vertex (A.Edge n) where
  ends := A.auxEnds
  mult := fun e => representativeCapacity (A.auxResidue e)
  start := fun e => lowerRepresentative (A.auxResidue e)
  fixed
  | some (.inl r) => A.fixedAt r
  | some (.inr _) => 0
  | none => -(∑ l : L, lowerRepresentative (lightResidue (A.lightSeed l)))

theorem start_le (n : ℕ) (e : A.Edge n) : (A.network n).start e ≤ -2 :=
  lowerRepresentative_le _

theorem upper_ge (n : ℕ) (e : A.Edge n) : 2 ≤ (A.network n).upper e :=
  upperRepresentative_ge _

theorem mult_pos (n : ℕ) (e : A.Edge n) : 0 < (A.network n).mult e :=
  representativeCapacity_pos _

def remainderNet (r : R) (f : E → ℤ) (g : H → ℤ) (l : L → ℤ) : ℤ :=
  A.fixedAt r +
    (∑ e, ((if A.ends e false = r then f e else 0) +
      (if A.ends e true = r then (if A.positive e then -f e else f e) else 0))) +
    (∑ h, if A.heavyAt h = r then g h else 0) +
    ∑ j, if A.lightAt j = r then l j else 0

theorem net_middle {n : ℕ} (e : A.Positive) (f : A.Edge n → ℤ) :
    (A.network n).net (A.middle e) f = f (A.base e) + f (A.sub e) := by
  classical
  have hb (q : E) :
      (if (if hp : A.positive q = true then
        A.middle ⟨q, hp⟩ else A.original (A.ends q true)) = A.middle e
      then f (A.base q) else 0) = if q = e.val then f (A.base q) else 0 := by
    by_cases hq : q = e.val
    · subst q
      simp [e.property]
    · by_cases hp : A.positive q = true <;>
        simp [hp, hq, original, middle, Subtype.ext_iff]
  simp only [FactorNetwork.net, FactorNetwork.incidenceSum, network, middle, original, terminal,
    Fintype.sum_sum_type, Fintype.sum_bool, auxEnds, Option.some.injEq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, ite_false, zero_add, add_zero, Finset.sum_const_zero]
  change
    (∑ q : E, if (if hp : A.positive q = true then
       A.middle ⟨q,hp⟩ else A.original (A.ends q true)) = A.middle e then f (A.base q) else 0) +
    (∑ q : A.Positive, if q = e then f (A.sub q) else 0) = _
  simp [hb]

theorem net_original {n : ℕ} (r : R) (f : A.Edge n → ℤ)
    (hm : ∀ e : A.Positive, f (A.base e) + f (A.sub e) = 0) :
    (A.network n).net (A.original r) f =
      A.remainderNet r (fun e => f (A.base e)) (fun h => 2 * f (A.heavy h))
        (fun l => f (A.light l)) := by
  classical
  have hb (e : E) :
      (if (if hp : A.positive e = true then A.middle ⟨e,hp⟩
        else A.original (A.ends e true)) = A.original r then f (A.base e) else 0) =
        if A.positive e = true then 0 else if A.ends e true = r then f (A.base e) else 0 := by
    by_cases hp : A.positive e = true <;> simp [hp, original, middle]
  have hsub (e : A.Positive) : f (A.sub e) = -f (A.base e) := by
    have := hm e
    omega
  simp only [FactorNetwork.net, FactorNetwork.incidenceSum, network, Fintype.sum_sum_type,
    Fintype.sum_bool, auxEnds, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    ite_false, zero_add, add_zero, Finset.sum_const_zero, original, middle, terminal]
  change
    A.fixedAt r + ((∑ e, ((if (if hp : A.positive e = true then A.middle ⟨e,hp⟩
        else A.original (A.ends e true)) = A.original r then f (A.base e) else 0) +
      (if A.ends e false = r then f (A.base e) else 0))) +
      ((∑ e : A.Positive, if A.ends e true = r then f (A.sub e) else 0) +
       ((∑ h, ((if A.heavyAt h = r then f (A.heavy h) else 0) +
          (if A.heavyAt h = r then f (A.heavy h) else 0))) +
         ∑ l, if A.lightAt l = r then f (A.light l) else 0))) = _
  simp only [remainderNet, hb, hsub, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  have hheavy (h : H) :
      ((if A.heavyAt h = r then f (A.heavy h) else 0) +
       (if A.heavyAt h = r then f (A.heavy h) else 0)) =
      if A.heavyAt h = r then 2 * f (A.heavy h) else 0 := by split <;> omega
  simp only [hheavy]
  have hs' : (∑ e : A.Positive, if A.ends e true = r then -f (A.base e) else 0) =
      ∑ e : E, if A.positive e = true then (if A.ends e true = r then -f (A.base e) else 0) else 0 := by
    let q (e : E) : ℤ := if A.ends e true = r then -f (A.base e) else 0
    change (∑ e : A.Positive, q e) = ∑ e : E, if A.positive e = true then q e else 0
    have hq := Finset.sum_subtype (p := fun e : E => A.positive e = true) (F := inferInstance) (Finset.univ.filter fun e : E => A.positive e = true)
      (fun e => by simp) q
    simpa only [Finset.sum_filter] using hq.symm
  rw [hs']
  have hinternal (e : E) :
      ((if A.ends e false = r then f (A.base e) else 0) +
       (if A.positive e = true then 0 else if A.ends e true = r then f (A.base e) else 0)) +
       (if A.positive e = true then if A.ends e true = r then -f (A.base e) else 0 else 0) =
       (if A.ends e false = r then f (A.base e) else 0) +
        (if A.ends e true = r then (if A.positive e then -f (A.base e) else f (A.base e)) else 0) := by
    by_cases hp : A.positive e = true <;> simp [hp]
  have hsum := congrArg (fun g : E → ℤ => ∑ e, g e) (funext hinternal)
  simp only [Finset.sum_add_distrib] at hsum ⊢
  omega

/-- Restore internal edges and ports from an integral lift on the auxiliary graph. -/
theorem restores_from_factor (n : ℕ) (d : A.Vertex → ℤ) (j : A.Edge n → ℕ)
    (hf : (A.network n).IsFactor d j)
    (hb : ∀ v, (A.network n).net v (A.network n).start + 6 * d v = 0) :
    ∃ (f : E → ℤ) (g : H → ℤ) (l : L → ℤ),
      (∀ e, InRange 8 (f e)) ∧ (∀ h, Heavy (g h)) ∧ (∀ e, Light (l e)) ∧
      ∀ r, A.remainderNet r f g l = 0 := by
  classical
  obtain ⟨u, hnet, hub⟩ := (A.network n).lift_representatives d j hf hb A.auxResidue rfl rfl
  refine ⟨fun e => u (A.base e), fun h => 2 * u (A.heavy h), fun l => u (A.light l),
    ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨h0,h1,hne,_⟩ := hub (A.base e)
    change 0 < (u (A.base e)).natAbs ∧ (u (A.base e)).natAbs < 8
    by_cases hp : 0 ≤ u (A.base e)
    · have := Int.natAbs_of_nonneg hp
      omega
    · have := Int.ofNat_natAbs_of_nonpos (show u (A.base e) ≤ 0 by omega)
      omega
  · intro h
    obtain ⟨h0,h1,_,hmod⟩ := hub (A.heavy h)
    have he : u (A.heavy h) % 6 = 3 := hmod
    have : u (A.heavy h) = -3 ∨ u (A.heavy h) = 3 := by omega
    rcases this with hh | hh <;> simp [Heavy, hh]
  · intro l
    obtain ⟨h0,h1,_,hmod⟩ := hub (A.light l)
    have he : u (A.light l) % 6 = 2 ∨ u (A.light l) % 6 = 4 := by
      change u (A.light l) % 6 = ((lightResidue (A.lightSeed l)).val : ℤ) + 1 at hmod
      have hv : ((lightResidue (A.lightSeed l)).val : ℤ) + 1 = 2 ∨
          ((lightResidue (A.lightSeed l)).val : ℤ) + 1 = 4 := by
        cases A.lightSeed l <;> decide
      omega
    have hx : u (A.light l) = -4 ∨ u (A.light l) = -2 ∨ u (A.light l) = 2 ∨ u (A.light l) = 4 :=
      by omega
    rcases hx with hx | hx | hx | hx <;> simp [Light, hx]
  · intro r
    have hm (e : A.Positive) : u (A.base e) + u (A.sub e) = 0 :=
      (A.net_middle e u).symm.trans (hnet (A.middle e))
    rw [← A.net_original r u hm]
    exact hnet _

def positiveRepresentative (r : Fin 5) : ℤ := (r.val : ℤ) + 1

def seedInteger {n : ℕ} : A.Edge n → ℤ
  | .inl e => positiveRepresentative (A.seed e)
  | .inr (.inl e) => -positiveRepresentative (A.seed e)
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr (.inl l))) => positiveRepresentative (lightResidue (A.lightSeed l))
  | .inr (.inr (.inr (.inr _))) => 3

theorem lower_mod_seed {n : ℕ} (e : A.Edge n) :
    (A.network n).start e ≡ A.seedInteger e [ZMOD 6] := by
  rcases e with e|e
  · change lowerRepresentative (A.seed e) ≡ positiveRepresentative (A.seed e) [ZMOD 6]
    generalize A.seed e = r
    fin_cases r <;> decide
  rcases e with e|e
  · change lowerRepresentative (A.seed e).rev ≡ -positiveRepresentative (A.seed e) [ZMOD 6]
    generalize A.seed e = r
    fin_cases r <;> decide
  rcases e with h|e
  · change lowerRepresentative 2 ≡ 3 [ZMOD 6]
    decide
  rcases e with l|i
  · change lowerRepresentative (lightResidue (A.lightSeed l)) ≡
      positiveRepresentative (lightResidue (A.lightSeed l)) [ZMOD 6]
    cases (A.lightSeed l) <;> decide
  · change lowerRepresentative 2 ≡ 3 [ZMOD 6]
    decide

/-- The seed residues already give conservation at original vertices modulo six.
Heavy port contributions need not be present in the seed because their residue is zero. -/
def SeedConserved : Prop :=
  ∀ r, A.remainderNet r (fun e => positiveRepresentative (A.seed e))
    (fun _ => 0) (fun l => positiveRepresentative (lightResidue (A.lightSeed l))) % 6 = 0

private theorem sum_intModEq {I : Type*} (S : Finset I) {f g : I → ℤ}
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD 6]) :
    (∑ i ∈ S, f i) ≡ (∑ i ∈ S, g i) [ZMOD 6] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi IH =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (IH (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem lower_net_mod_seed {n : ℕ} (v : A.Vertex) :
    (A.network n).net v (A.network n).start ≡ (A.network n).net v A.seedInteger [ZMOD 6] := by
  unfold FactorNetwork.net FactorNetwork.incidenceSum
  refine Int.ModEq.add (Int.ModEq.refl _) (sum_intModEq _ fun e _ => sum_intModEq _ fun b _ => ?_)
  split
  · exact A.lower_mod_seed e
  · rfl

theorem lower_net_mod {n : ℕ} (hmod : A.SeedConserved) (v : A.Vertex) (hv : v ≠ A.terminal) :
    ((A.network n).net v (A.network n).start) % 6 = 0 := by
  have h := A.lower_net_mod_seed (n := n) v
  change _ % 6 = _ % 6 at h
  rw [h]
  cases v with
  | none => exact (hv rfl).elim
  | some v =>
    cases v with
    | inl r =>
      change ((A.network n).net (A.original r) A.seedInteger) % 6 = 0
      rw [A.net_original]
      · have hf : ∀ r, A.remainderNet r (fun e => A.seedInteger (A.base (n := n) e))
          (fun h => 2 * A.seedInteger (A.heavy (n := n) h))
          (fun l => A.seedInteger (A.light (n := n) l)) ≡
            A.remainderNet r (fun e => positiveRepresentative (A.seed e))
              (fun _ => 0) (fun l => positiveRepresentative (lightResidue (A.lightSeed l)))
            [ZMOD 6] := by
          intro r
          unfold remainderNet
          refine Int.ModEq.add (Int.ModEq.add (Int.ModEq.add (Int.ModEq.refl _)
            (Int.ModEq.refl _)) (sum_intModEq _ fun h _ => ?_)) (Int.ModEq.refl _)
          split
          · change (6 : ℤ) ≡ 0 [ZMOD 6]
            decide
          · rfl
        have hm : A.remainderNet r (fun e => positiveRepresentative (A.seed e))
            (fun _ => 0) (fun l => positiveRepresentative (lightResidue (A.lightSeed l))) ≡ 0 [ZMOD 6] :=
          hmod r
        exact (hf r).trans hm
      · intro e
        change positiveRepresentative (A.seed e.val) + -positiveRepresentative (A.seed e.val) = 0
        omega
    | inr e =>
      change ((A.network n).net (A.middle e) A.seedInteger) % 6 = 0
      rw [A.net_middle]
      change (positiveRepresentative (A.seed e.val) + -positiveRepresentative (A.seed e.val)) % 6 = 0
      omega

theorem lower_incidence_nonpos {n : ℕ} (v : A.Vertex) :
    (A.network n).incidenceSum v (A.network n).start ≤ 0 := by
  apply Finset.sum_nonpos
  intro e _
  apply Finset.sum_nonpos
  intro b _
  split
  · have := A.start_le n e
    omega
  · omega

theorem lower_net_nonpos {n : ℕ}
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x)
    (hmod : A.SeedConserved) (v : A.Vertex) (hv : v ≠ A.terminal) :
    (A.network n).net v (A.network n).start ≤ 0 := by
  have hmodv := A.lower_net_mod (n := n) hmod v hv
  have hsum := A.lower_incidence_nonpos (n := n) v
  have hfixed : (A.network n).fixed v ≤ 4 := by
    cases v with
    | none => exact (hv rfl).elim
    | some a =>
      cases a with
      | inr e => simp [network]
      | inl r =>
        change A.fixedAt r ≤ 4
        unfold fixedAt
        cases h : A.fixedPort with
        | none => change (0 : ℤ) ≤ 4; decide
        | some a =>
          obtain ⟨s,x⟩ := a
          change (if r = s then x else 0) ≤ 4
          have ht : |x| ≤ 4 := by
            rw [Int.abs_eq_natAbs]
            have hl := hlight s x h
            unfold Light at hl
            omega
          have hle := le_abs_self x
          split <;> omega
  unfold FactorNetwork.net at hmodv ⊢
  omega

theorem lower_net_terminal (n : ℕ) :
    (A.network n).net A.terminal (A.network n).start = -6 * (n : ℤ) := by
  classical
  have hb (e : E) :
      (if hp : A.positive e = true then A.middle ⟨e,hp⟩ else A.original (A.ends e true)) ≠
        A.terminal := by
    by_cases hp : A.positive e = true <;> simp [hp, original, middle, terminal]
  simp only [FactorNetwork.net, FactorNetwork.incidenceSum, network, Fintype.sum_sum_type,
    Fintype.sum_bool, auxEnds, original, middle, terminal, reduceCtorEq, ite_false, if_true,
    zero_add, add_zero, Finset.sum_const_zero]
  have hnorm (e : E) :
      (if hp : A.positive e = true then some (Sum.inr ⟨e,hp⟩)
        else some (Sum.inl (A.ends e true))) ≠ (none : A.Vertex) := hb e
  have ht : lowerRepresentative (2 : Fin 5) = -3 := rfl
  simp [hnorm, auxResidue, ht, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Required factor degree away from the free terminal, independent of the slack loops. -/
def requiredCore (v : A.Vertex) : ℤ :=
  if v = A.terminal then 0 else -(A.network 0).net v (A.network 0).start / 6

def required (n : ℕ) (v : A.Vertex) : ℤ :=
  if v = A.terminal then n else A.requiredCore v

theorem lower_net_core {n : ℕ} (v : A.Vertex) (hv : v ≠ A.terminal) :
    (A.network n).net v (A.network n).start = (A.network 0).net v (A.network 0).start := by
  classical
  simp [FactorNetwork.net, FactorNetwork.incidenceSum, network, Fintype.sum_sum_type,
    Fintype.sum_bool, auxEnds, auxResidue, hv.symm] <;> rfl

theorem required_balance (n : ℕ) (hmod : A.SeedConserved) (v : A.Vertex) :
    (A.network n).net v (A.network n).start + 6 * A.required n v = 0 := by
  by_cases hv : v = A.terminal
  · subst v
    rw [A.lower_net_terminal]
    simp [required]
  · rw [A.lower_net_core v hv]
    have := A.lower_net_mod (n := 0) hmod v hv
    simp only [required, requiredCore, if_neg hv]
    omega

theorem required_nonneg (n : ℕ) (hmod : A.SeedConserved)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) (v : A.Vertex) : 0 ≤ A.required n v := by
  by_cases hv : v = A.terminal
  · simp [required, hv]
  · have := A.lower_net_nonpos (n := 0) hlight hmod v hv
    simp only [required, requiredCore, if_neg hv]
    omega

section Weighted

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {n : ℕ} (p : A.Vertex → FactorNetwork.Part C)

/-- There is no auxiliary edge between distinct remainder components. -/
def Coherent : Prop :=
  ∀ (e : A.Edge n) (b : Bool) (c c' : C),
    p (A.auxEnds e b) = .inr c → p (A.auxEnds e (!b)) = .inr c' → c = c'

noncomputable def auxCutSize (P : A.Vertex → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (Crosses (A.auxEnds (n := n)) P)).card

noncomputable def internalCutSize (P : R → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (Crosses A.ends P)).card

noncomputable def heavyCount (P : R → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun h : H => P (A.heavyAt h)).card

noncomputable def lightCount (P : R → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun l : L => P (A.lightAt l)).card

noncomputable def fixedCount (P : R → Prop) : ℕ := by
  classical
  exact match A.fixedPort with
    | none => 0
    | some (r, _) => if P r then 1 else 0

def originalCell (c : C) (r : R) := p (A.original r) = .inr c

def IsLargeCut : Prop :=
  ∀ P : R → Prop, (∃ r, P r) → (∃ r, ¬ P r) →
    3 ≤ A.internalCutSize P + A.heavyCount P + A.lightCount P + A.fixedCount P

theorem internalCutSize_le_auxCutSize (P : A.Vertex → Prop) :
    A.internalCutSize (P ∘ A.original) ≤ A.auxCutSize (n := n) P := by
  classical
  obtain ⟨f, hf⟩ := A.original_cut_injects (n := n) P
  simpa only [Fintype.card_subtype, auxCutSize, internalCutSize] using
    Fintype.card_le_of_injective f hf

theorem heavy_cut_bound (paths : A.Routes) (P : A.Vertex → Prop) (hz : P A.terminal)
    (Q : H → Prop) [DecidablePred Q] (hq : ∀ h, Q h → ¬ P (A.original (A.heavyAt h))) :
    (Finset.univ.filter Q).card ≤ A.auxCutSize (n := n) P := by
  classical
  obtain ⟨f, hf⟩ := paths.heavy_cut_injects A P hz Q hq
  simpa only [Fintype.card_subtype, auxCutSize] using Fintype.card_le_of_injective f hf

theorem weight_ge_cut (hcoh : A.Coherent (n := n) p) (c : C) :
    2 * (A.auxCutSize (n := n) (fun v => p v = .inr c) : ℤ) ≤ (A.network n).weight p c := by
  classical
  let cross := Crosses (A.auxEnds (n := n)) (fun v => p v = .inr c)
  let W (e : A.Edge n) (b : Bool) : ℤ := if p (A.auxEnds e b) = .inr c then
    if p (A.auxEnds e (!b)) = .inl false then -(A.network n).start e else
     if p (A.auxEnds e (!b)) = .inl true then (A.network n).upper e else 0 else 0
  have hw0 (e : A.Edge n) (b : Bool) : 0 ≤ W e b := by
    have hs := A.start_le n e
    have hu := A.upper_ge n e
    unfold W
    split
    · split
      · omega
      · split <;> omega
    · omega
  have hcard : 2 * (A.auxCutSize (n := n) (fun v => p v = .inr c) : ℤ) =
      ∑ e : A.Edge n, if cross e then (2 : ℤ) else 0 := by
    unfold auxCutSize
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero, cross]
  rw [hcard]
  change (∑ e : A.Edge n, if cross e then (2 : ℤ) else 0) ≤ ∑ e, ∑ b : Bool, W e b
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : cross e
  · rw [if_pos he]
    obtain ⟨b, hb, hnb⟩ := he
    have hpart : ∃ s : Bool, p (A.auxEnds e b) = .inl s := by
      cases hp : p (A.auxEnds e b) with
      | inl s => exact ⟨s, rfl⟩
      | inr c' =>
        have hc : c' = c := hcoh e b c' c hp hnb
        exact False.elim (hb (hc ▸ hp))
    obtain ⟨s, hs⟩ := hpart
    have hnb' : p (A.auxEnds e (!(!b))) = .inl s := by simpa using hs
    have hw : 2 ≤ W e (!b) := by
      cases s
      · simpa [W, hnb, hs] using neg_le_neg (A.start_le n e)
      · simpa [W, hnb, hs] using A.upper_ge n e
    exact hw.trans (Finset.single_le_sum (fun j _ => hw0 e j) (Finset.mem_univ (!b)))
  · simp only [if_neg he]
    exact Finset.sum_nonneg fun b _ => hw0 e b

theorem light_outside_cell (hcoh : A.Coherent (n := n) p) {c z : C} (hcz : c ≠ z)
    (hz : p A.terminal = .inr z) (l : L) : ¬ A.originalCell p c (A.lightAt l) := by
  intro h
  exact hcz (hcoh (A.light l) false c z h hz)

theorem lightCount_eq_zero (hcoh : A.Coherent (n := n) p) {c z : C} (hcz : c ≠ z)
    (hz : p A.terminal = .inr z) : A.lightCount (A.originalCell p c) = 0 := by
  classical
  unfold lightCount
  simp [A.light_outside_cell p hcoh hcz hz]

theorem budget_ge_fixedCount (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) (c : C) :
    2 * (A.fixedCount (A.originalCell p c) : ℤ) ≤
      FactorNetwork.partSum p (.inr c) (A.network n).budget := by
  classical
  have hp0 (v : A.Vertex) :
      0 ≤ (if p v = .inr c then (A.network n).budget v else 0) := by
    split <;> simp [FactorNetwork.budget, abs_nonneg]
  have hb0 : 0 ≤ FactorNetwork.partSum p (.inr c) (A.network n).budget :=
    Finset.sum_nonneg fun v _ => hp0 v
  cases h : A.fixedPort with
  | none => simpa [fixedCount, h] using hb0
  | some a =>
    obtain ⟨r,x⟩ := a
    by_cases hpc : A.originalCell p c r
    · have hx : 2 ≤ |x| := by
        have := hlight r x h
        unfold Light at this
        rw [Int.abs_eq_natAbs]
        omega
      have hm : (if p (A.original r) = .inr c then
          (A.network n).budget (A.original r) else 0) = |x| := by
        have hpc' : p (A.original r) = .inr c := hpc
        rw [if_pos hpc']
        simp [FactorNetwork.budget, network, original, fixedAt, h]
      simp only [fixedCount, h, hpc, if_true, Nat.cast_one, mul_one]
      unfold FactorNetwork.partSum
      have hk := Finset.single_le_sum (fun v _ => hp0 v) (Finset.mem_univ (A.original r))
      rw [hm] at hk
      exact hx.trans hk
    · simpa [fixedCount, h, hpc] using hb0

/-- Cut lower bound for a component containing at least one original vertex
and not containing the terminal. The missing heavy-port contributions are
accounted for by the separate routing inequality. -/
theorem component_weight_with_original [Nonempty L]
    (hlarge : A.IsLargeCut) (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x)
    (hcoh : A.Coherent (n := n) p) {c z : C} (hcz : c ≠ z)
    (hz : p A.terminal = .inr z) (hex : ∃ r, A.originalCell p c r) :
    6 ≤ (A.network n).weight p c + FactorNetwork.partSum p (.inr c) (A.network n).budget +
      2 * (A.heavyCount (A.originalCell p c) : ℤ) := by
  classical
  let l : L := Classical.choice ‹Nonempty L›
  have hproper : ∃ r, ¬ A.originalCell p c r :=
    ⟨A.lightAt l, A.light_outside_cell p hcoh hcz hz l⟩
  have hN := hlarge (A.originalCell p c) hex hproper
  rw [A.lightCount_eq_zero p hcoh hcz hz] at hN
  have h₁ := A.weight_ge_cut p hcoh c
  have h₂ := A.budget_ge_fixedCount (n := n) p hlight c
  have h₃ := A.internalCutSize_le_auxCutSize (n := n) (fun v => p v = .inr c)
  change A.internalCutSize (A.originalCell p c) ≤ _ at h₃
  omega

/-- Evaluate the two incidences at a subdivision vertex. The test on the
opposite endpoint can be used to read either a count or a cut weight. -/
theorem subdivision_incidences (e : A.Positive) (f : A.Edge n → A.Vertex → ℤ) :
    (∑ q : A.Edge n, ∑ b : Bool, if A.auxEnds q b = A.middle e
      then f q (A.auxEnds q (!b)) else 0) =
    f (A.base e) (A.original (A.ends e false)) +
      f (A.sub e) (A.original (A.ends e true)) := by
  classical
  have hbase (q : E) :
      (if (if hp : A.positive q = true then A.middle ⟨q,hp⟩
        else A.original (A.ends q true)) = A.middle e then
          f (A.base q) (A.original (A.ends q false)) else 0) =
      if q = e.val then f (A.base q) (A.original (A.ends q false)) else 0 := by
    by_cases hq : q = e.val
    · subst q
      simp [e.property]
    · by_cases hp : A.positive q = true <;> simp [hp, hq, original, middle, Subtype.ext_iff]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, auxEnds, middle, original, terminal,
    Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    ite_false, zero_add, add_zero, Finset.sum_const_zero]
  change (∑ q : E, if (if hp : A.positive q = true then A.middle ⟨q,hp⟩
      else A.original (A.ends q true)) = A.middle e then
        f (A.base q) (A.original (A.ends q false)) else 0) +
    (∑ q : A.Positive, if q = e then f (A.sub q) (A.original (A.ends q true)) else 0) = _
  simp only [hbase]
  simp [original]

theorem subdivision_stats (e : A.Positive) :
    let m := ((A.network n).mult (A.base e) : ℤ)
    ((A.network n).mult (A.sub e) : ℤ) = m ∧
    (A.network n).start (A.base e) + (A.network n).start (A.sub e) = -6 * m ∧
    (A.network n).upper (A.base e) + (A.network n).upper (A.sub e) = 6 * m := by
  change ((representativeCapacity (A.seed e.val).rev : ℕ) : ℤ) =
      representativeCapacity (A.seed e.val) ∧
    lowerRepresentative (A.seed e.val) + lowerRepresentative (A.seed e.val).rev =
      -6 * (representativeCapacity (A.seed e.val) : ℤ) ∧
    (lowerRepresentative (A.seed e.val) + 6 * representativeCapacity (A.seed e.val)) +
      (lowerRepresentative (A.seed e.val).rev + 6 * representativeCapacity (A.seed e.val).rev) =
      6 * (representativeCapacity (A.seed e.val) : ℤ)
  generalize A.seed e.val = r
  fin_cases r <;> decide

theorem component_weight_subdivision (d : A.Vertex → ℤ) (e : A.Positive) (c : C)
    (hc : ∀ v, p v = .inr c ↔ v = A.middle e)
    (hpaired : ∀ b : Bool, ∃ s : Bool, p (A.original (A.ends e b)) = .inl s)
    (hbal : (A.network n).net (A.middle e) (A.network n).start + 6 * d (A.middle e) = 0)
    (hcounted : c ∈ (A.network n).counted p d) :
    6 ≤ (A.network n).weight p c := by
  classical
  let G := A.network n
  have hs := A.subdivision_stats (n := n) e
  let m : ℤ := G.mult (A.base e)
  change ((G.mult (A.sub e) : ℕ) : ℤ) = m ∧
    G.start (A.base e) + G.start (A.sub e) = -6 * m ∧
    G.upper (A.base e) + G.upper (A.sub e) = 6 * m at hs
  have hmp : 1 ≤ m := by
    have := A.mult_pos n (A.base e)
    unfold m G
    omega
  rw [A.net_middle] at hbal
  have hd : d (A.middle e) = m := by
    change G.start (A.base e) + G.start (A.sub e) + 6 * d (A.middle e) = 0 at hbal
    have hsum := hs.2.1
    omega
  have hdC : FactorNetwork.partSum p (.inr c) d = d (A.middle e) := by
    simp [FactorNetwork.partSum, hc]
  obtain ⟨s, hs'⟩ := hpaired false
  obtain ⟨t, ht'⟩ := hpaired true
  have htC : G.toSecond p c = (if s then m else 0) + (if t then m else 0) := by
    unfold FactorNetwork.toSecond
    simp only [hc, ite_and]
    change (∑ q : A.Edge n, ∑ b : Bool, if A.auxEnds q b = A.middle e then
      if p (A.auxEnds q (!b)) = .inl true then (G.mult q : ℤ) else 0 else 0) = _
    rw [A.subdivision_incidences (n := n) e (fun q v =>
      if p v = .inl true then (G.mult q : ℤ) else 0)]
    simp [hs', ht', hs.1, m]
  have hwC : G.weight p c =
      (if s then G.upper (A.base e) else -G.start (A.base e)) +
      (if t then G.upper (A.sub e) else -G.start (A.sub e)) := by
    unfold FactorNetwork.weight
    simp only [hc]
    change (∑ q : A.Edge n, ∑ b : Bool, if A.auxEnds q b = A.middle e then
      if p (A.auxEnds q (!b)) = .inl false then -G.start q else
        if p (A.auxEnds q (!b)) = .inl true then G.upper q else 0 else 0) = _
    rw [A.subdivision_incidences (n := n) e (fun q v =>
      if p v = .inl false then -G.start q else if p v = .inl true then G.upper q else 0)]
    cases s <;> cases t <;> simp [hs', ht']
  have hodd := (Finset.mem_filter.mp hcounted).2
  change (FactorNetwork.partSum p (.inr c) d + G.toSecond p c) % 2 = 1 at hodd
  rw [hdC, hd, htC] at hodd
  change 6 ≤ G.weight p c
  rw [hwC]
  cases s <;> cases t <;> simp at hodd ⊢ <;> omega

def coreBudget : A.Vertex → ℤ := fun v =>
  if v = A.terminal then 0 else (A.network n).budget v

theorem coreBudget_nonneg (v : A.Vertex) : 0 ≤ A.coreBudget (n := n) v := by
  unfold coreBudget FactorNetwork.budget
  split <;> simp

theorem coreBudget_total (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) :
    ∑ v, A.coreBudget (n := n) v ≤ 4 := by
  classical
  simp only [Fintype.sum_option, Fintype.sum_sum_type, coreBudget, terminal, Option.some_ne_none,
    if_false, if_true, FactorNetwork.budget, network, abs_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  change (∑ r : R, |A.fixedAt r|) ≤ 4
  cases h : A.fixedPort with
  | none => simp [fixedAt, h]
  | some a =>
    obtain ⟨r,x⟩ := a
    have hx := hlight r x h
    have habs : |x| ≤ 4 := by
      unfold Light at hx
      rw [Int.abs_eq_natAbs]
      omega
    simpa [fixedAt, h, apply_ite, abs_zero] using habs

theorem part_coreBudget (c : FactorNetwork.Part C) (hc : p A.terminal ≠ c) :
    FactorNetwork.partSum p c (A.coreBudget (n := n)) = FactorNetwork.partSum p c (A.network n).budget := by
  classical
  unfold FactorNetwork.partSum
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = A.terminal
  · subst v
    simp [hc]
  · simp [coreBudget, hv]

theorem heavy_count_sum_le (C' : Finset C) (z : C) (hz : z ∉ C') :
    (∑ c ∈ C', A.heavyCount (A.originalCell p c)) ≤
      (by
      classical
      exact (Finset.univ.filter fun h : H => ¬ A.originalCell p z (A.heavyAt h)).card) := by
  classical
  unfold heavyCount originalCell
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun h _ => ?_
  cases hp : p (A.original (A.heavyAt h)) with
  | inl s => simp [hp]
  | inr c =>
    by_cases hc : c = z
    · subst c
      simp [hp, eq_comm, hz]
    · simp [hp, eq_comm, hc, Ne.symm hc]
      split <;> decide

/-- Arithmetic reduction for all partitions in which the terminal remains
in a component. hcomponent is the local six-unit estimate, including the
cost of each heavy port. The disjoint routes pay this cost at the terminal. -/
theorem delta_nonneg_terminal_inside (d : A.Vertex → ℤ) (z : C)
    (hz : p A.terminal = .inr z)
    (hcoh : A.Coherent (n := n) p)
    (hpaths : A.Routes)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x)
    (hbal : ∀ v, (A.network n).net v (A.network n).start + 6 * d v = 0)
    (heven : Even (∑ v, d v))
    (hcomponent : ∀ c ∈ (A.network n).counted p d, c ≠ z →
      6 ≤ (A.network n).weight p c + FactorNetwork.partSum p (.inr c) (A.network n).budget +
        2 * (A.heavyCount (A.originalCell p c) : ℤ)) :
    0 ≤ (A.network n).delta p d := by
  classical
  let G := A.network n
  let bs := A.coreBudget (n := n)
  let I := (G.counted p d).erase z
  have hzI : z ∉ I := Finset.notMem_erase _ _
  have hpS : p A.terminal ≠ .inl false := by simp [hz]
  have hpT : p A.terminal ≠ .inl true := by simp [hz]
  have hS := A.part_coreBudget (n := n) p (.inl false) hpS
  have hT := A.part_coreBudget (n := n) p (.inl true) hpT
  have hB : (∑ c ∈ I, FactorNetwork.partSum p (.inr c) G.budget) =
      ∑ c ∈ I, FactorNetwork.partSum p (.inr c) bs := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcz := (Finset.mem_erase.mp hc).1
    exact (A.part_coreBudget (n := n) p (.inr c) (by simp [hz, Ne.symm hcz])).symm
  have hbb : (∑ c ∈ I, FactorNetwork.partSum p (.inr c) bs) ≤
      ∑ c, FactorNetwork.partSum p (.inr c) bs :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
      Finset.sum_nonneg fun v _ => by split <;> simp [bs, A.coreBudget_nonneg]
  have hbTot := FactorNetwork.total_degrees p bs
  have hbBound := A.coreBudget_total (n := n) hlight
  have hcomponent' : ∀ c ∈ I,
      6 ≤ G.weight p c + FactorNetwork.partSum p (.inr c) G.budget +
        2 * (A.heavyCount (A.originalCell p c) : ℤ) := by
    intro c hc
    exact hcomponent c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1
  have hsum := Finset.sum_le_sum hcomponent'
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hroute := A.heavy_cut_bound (n := n) hpaths (fun v => p v = .inr z) hz
    (fun h => ¬ A.originalCell p z (A.heavyAt h)) (fun _ h => h)
  have hheavy := A.heavy_count_sum_le p I z hzI
  have hcharge : 2 * (∑ c ∈ I, (A.heavyCount (A.originalCell p c) : ℤ)) ≤ G.weight p z := by
    have hw := A.weight_ge_cut p hcoh z
    change 2 * (A.auxCutSize (n := n) (fun v => p v = .inr z) : ℤ) ≤ G.weight p z at hw
    have hcast : ((∑ c ∈ I, A.heavyCount (A.originalCell p c) : ℕ) : ℤ) ≤
        (A.auxCutSize (n := n) (fun v => p v = .inr z) : ℤ) := by
      exact_mod_cast (hheavy.trans hroute)
    rw [← Nat.cast_sum]
    omega
  have h0 := fun e => le_trans (A.start_le n e) (by decide : (-2 : ℤ) ≤ 0)
  have h1 := fun e => le_trans (by decide : (0 : ℤ) ≤ 2) (A.upper_ge n e)
  have hwTot : G.weight p z + (∑ c ∈ I, G.weight p c) ≤ ∑ c, G.weight p c := by
    rw [← Finset.sum_insert hzI]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
      G.weight_nonneg p h0 h1 c
  have hq : G.q p d ≤ (I.card : ℤ) + 1 := by
    rw [G.q_eq_card_counted]
    have hc := Finset.card_le_card (show G.counted p d ⊆ insert z I by
      intro c hc
      by_cases he : c = z <;> simp [I, he, hc])
    rw [Finset.card_insert_of_notMem hzI] at hc
    omega
  apply G.delta_nonneg_from_ten p d heven
  have hfinal := G.weighted_delta p d hbal h0 h1
  change (∑ v, bs v) ≤ 4 at hbBound
  change FactorNetwork.partSum p (.inl false) bs = FactorNetwork.partSum p (.inl false) G.budget at hS
  change FactorNetwork.partSum p (.inl true) bs = FactorNetwork.partSum p (.inl true) G.budget at hT
  rw [← hS, ← hT] at hfinal
  omega

theorem coreRequired_nonneg (hmod : A.SeedConserved)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) (v : A.Vertex) :
    0 ≤ A.requiredCore v := by
  by_cases hv : v = A.terminal
  · simp [requiredCore, hv]
  · have := A.lower_net_nonpos (n := 0) hlight hmod v hv
    simp only [requiredCore, if_neg hv]
    omega

theorem required_sum (n : ℕ) :
    (∑ v, A.required n v) = (n : ℤ) + ∑ v, A.requiredCore v := by
  classical
  simp [Fintype.sum_option, required, requiredCore, terminal]

theorem choose_slack (hmod : A.SeedConserved)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) :
    ∃ n : ℕ, (∑ v, A.requiredCore v) + Fintype.card A.Vertex < (n : ℤ) ∧
      Even (∑ v, A.required n v) := by
  classical
  let total := ∑ v, A.requiredCore v
  have ht : 0 ≤ total := Finset.sum_nonneg fun v _ => A.coreRequired_nonneg hmod hlight v
  let q : ℕ := (total + (Fintype.card A.Vertex : ℤ) + 1).toNat
  have hq : (q : ℤ) = total + Fintype.card A.Vertex + 1 := by
    unfold q
    omega
  refine ⟨2 * q + (total % 2).toNat, ?_, ?_⟩
  · change total + (Fintype.card A.Vertex : ℤ) < _
    omega
  · rw [A.required_sum, show (∑ v, A.requiredCore v) = total by rfl]
    refine ⟨(q : ℤ) + total / 2 + total % 2, ?_⟩
    omega

theorem sideDegree_ge_slack (hzt : p A.terminal = .inl true) :
    2 * (n : ℤ) ≤ (A.network n).sideDegree p := by
  classical
  let f (e : A.Edge n) : ℤ := ∑ b : Bool, if p (A.auxEnds e b) = .inl true ∧
    p (A.auxEnds e (!b)) ≠ .inl false then ((A.network n).mult e : ℤ) else 0
  have hf0 (e : A.Edge n) : 0 ≤ f e := by
    unfold f
    exact Finset.sum_nonneg fun b _ => by split <;> positivity
  have hfSlack (i : Fin n) : f (A.slack i) = 2 := by
    have h : (A.network n).mult (A.slack i) = 1 := rfl
    simp [f, hzt, h, Fintype.sum_bool]
  change 2 * (n : ℤ) ≤ ∑ e, f e
  simp only [Fintype.sum_sum_type]
  change 2 * (n : ℤ) ≤ (∑ e, f (A.base e)) +
    ((∑ e, f (A.sub e)) + ((∑ h, f (A.heavy h)) +
      ((∑ l, f (A.light l)) + ∑ i, f (A.slack i))))
  have hsl : (∑ i : Fin n, f (A.slack i)) = 2 * (n : ℤ) := by
    simp [hfSlack, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsl]
  have hb : 0 ≤ ∑ e : E, f (A.base e) := Finset.sum_nonneg fun e _ => hf0 _
  have hs : 0 ≤ ∑ e : A.Positive, f (A.sub e) := Finset.sum_nonneg fun e _ => hf0 _
  have hh : 0 ≤ ∑ h : H, f (A.heavy h) := Finset.sum_nonneg fun h _ => hf0 _
  have hl : 0 ≤ ∑ l : L, f (A.light l) := Finset.sum_nonneg fun l _ => hf0 _
  omega

theorem delta_nonneg_terminal_outside
    (hmod : A.SeedConserved) (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x)
    (hsize : (∑ v, A.requiredCore v) + Fintype.card A.Vertex < (n : ℤ))
    (hcard : Fintype.card C ≤ Fintype.card A.Vertex)
    (s : Bool) (hs : p A.terminal = .inl s) :
    0 ≤ (A.network n).delta p (A.required n) := by
  classical
  let G := A.network n
  let d := A.required n
  let d0 := A.requiredCore
  let D := ∑ v, d0 v
  have hd (v : A.Vertex) :
      d v = (if v = A.terminal then (n : ℤ) else 0) + d0 v := by
    by_cases hv : v = A.terminal <;> simp [d, d0, required, requiredCore, hv]
  have hd0 := A.coreRequired_nonneg hmod hlight
  have hparts (l : FactorNetwork.Part C) :
      FactorNetwork.partSum p l d =
        (if p A.terminal = l then (n : ℤ) else 0) +
        FactorNetwork.partSum p l d0 := by
    unfold FactorNetwork.partSum
    have hh (v : A.Vertex) :
        (if p v = l then d v else 0) =
          (if v = A.terminal then (if p A.terminal = l then (n : ℤ) else 0) else 0) +
          (if p v = l then d0 v else 0) := by
      by_cases hv : v = A.terminal
      · subst v
        by_cases hp : p A.terminal = l <;> simp [hd, hp]
      · simp [hd, hv]
    simp [hh, Finset.sum_add_distrib]
  have hcore0 (l : FactorNetwork.Part C) :
      0 ≤ FactorNetwork.partSum p l d0 := by
    unfold FactorNetwork.partSum
    exact Finset.sum_nonneg fun v _ => by split <;> simp [d0, hd0]
  have hcore1 (l : FactorNetwork.Part C) :
      FactorNetwork.partSum p l d0 ≤ D := by
    unfold FactorNetwork.partSum D
    exact Finset.sum_le_sum fun v _ => by split <;> simp [d0, hd0]
  have hside0 : 0 ≤ G.sideDegree p := by
    unfold FactorNetwork.sideDegree
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hq : G.q p d ≤ Fintype.card A.Vertex := by
    rw [G.q_eq_card_counted]
    have hc := (G.counted p d).card_le_univ
    omega
  unfold FactorNetwork.delta
  change 0 ≤ FactorNetwork.partSum p (.inl false) d - FactorNetwork.partSum p (.inl true) d +
    G.sideDegree p - G.q p d
  rw [hparts, hparts]
  cases s
  · simp [hs]
    have hS := hcore0 (.inl false)
    have hT := hcore1 (.inl true)
    change D + (Fintype.card A.Vertex : ℤ) < (n : ℤ) at hsize
    omega
  · simp [hs]
    have hS := hcore0 (.inl false)
    have hT := hcore1 (.inl true)
    have hside := A.sideDegree_ge_slack (n := n) p hs
    change 2 * (n : ℤ) ≤ G.sideDegree p at hside
    change D + (Fintype.card A.Vertex : ℤ) < (n : ℤ) at hsize
    omega

end Weighted

end Finite

end Data
end Remaining
end Flow8

import Flow8.Remaining
import Flow8.Statements

namespace Flow8.Remaining.Data

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {R E H L : Type*} (A : Data R E H L)

/-- Exactly one possible fixed port, included only when present. -/
abbrev FixedIndex := {_u : Unit // A.fixedPort.isSome = true}
abbrev SeedPort := L ⊕ A.FixedIndex
abbrev SeedVertex := R ⊕ A.SeedPort
abbrev SeedEdge := E ⊕ (A.SeedPort ⊕ A.SeedPort)

def seedPortAt : A.SeedPort → R
  | .inl l => A.lightAt l
  | .inr d => (A.fixedPort.get d.property).1

def edgeForPort (p : A.SeedPort) : A.SeedEdge := .inr (.inl p)
def loopForPort (p : A.SeedPort) : A.SeedEdge := .inr (.inr p)

/-- The graph with heavy ports deleted and a new negative loop attached
to the outer endpoint of every other boundary edge. -/
def seedGraph : SignedGraph A.SeedVertex A.SeedEdge where
  vertex
    | .inl e, b => .inl (A.ends e b)
    | .inr (.inl p), false => .inl (A.seedPortAt p)
    | .inr (.inl p), true => .inr p
    | .inr (.inr p), _ => .inr p
  outward
    | .inl e, b => !(A.positive e && b)
    | .inr _, _ => true

def withSeeds (s : E → Fin 5) (t : L → Bool) : Data R E H L :=
  {A with seed := s, lightSeed := t}

section Seed

variable [Fintype R] [Fintype E] [Fintype H] [Fintype L] [DecidableEq R] [DecidableEq E] [DecidableEq L]

theorem seedGraph_net_port (f : A.SeedEdge → ℤ) (p : A.SeedPort) :
    A.seedGraph.net f (.inr p) = f (A.edgeForPort p) + 2 * f (A.loopForPort p) := by
  classical
  unfold SignedGraph.net
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [SignedGraph.contrib, SignedGraph.sign, seedGraph,
    reduceCtorEq, ite_false, zero_add, add_zero, if_true, one_mul, Sum.inr.injEq,
    Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    edgeForPort, loopForPort, two_mul]

theorem seedGraph_net_original (f : A.SeedEdge → ℤ) (r : R) :
    A.seedGraph.net f (.inl r) =
      (∑ e : E, ((if A.ends e false = r then f (.inl e) else 0) +
        (if A.ends e true = r then (if A.positive e then -f (.inl e) else f (.inl e)) else 0))) +
      ∑ p : A.SeedPort, if A.seedPortAt p = r then f (A.edgeForPort p) else 0 := by
  classical
  simp only [SignedGraph.net, SignedGraph.contrib, SignedGraph.sign, seedGraph,
    Fintype.sum_sum_type, edgeForPort, Sum.inl.injEq, reduceCtorEq, Bool.and_false,
    Bool.not_false, if_true, Bool.and_true, one_mul, ite_false, add_zero, zero_add,
    Finset.sum_const_zero]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : A.positive e <;> simp [h]

theorem modSix_port (f : A.SeedEdge → ℤ)
    (hnz : ∀ e, f e % 6 ≠ 0)
    (hmod : ∀ v, A.seedGraph.net f v % 6 = 0)
    (p : A.SeedPort) :
    f (A.edgeForPort p) % 6 = 2 ∨ f (A.edgeForPort p) % 6 = 4 := by
  have h := hmod (.inr p)
  rw [A.seedGraph_net_port] at h
  have h' := hnz (A.edgeForPort p)
  omega

def seedIndex (x : ℤ) (_h : x % 6 ≠ 0) : Fin 5 :=
  ⟨(x % 6 - 1).toNat, by omega⟩

theorem seedIndex_mod (x : ℤ) (h : x % 6 ≠ 0) :
    positiveRepresentative (seedIndex x h) ≡ x [ZMOD 6] := by
  change (((x % 6 - 1).toNat : ℤ) + 1) % 6 = x % 6
  omega

theorem fixedPort_mod_light (x : ℤ) (hx : Light x) : x % 6 = 2 ∨ x % 6 = 4 := by
  unfold Light at hx
  by_cases hp : 0 ≤ x
  · have := Int.natAbs_of_nonneg hp
    omega
  · have := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    omega

private theorem modSum {I : Type*} (s : Finset I) {f g : I → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD 6]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD 6] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem fixedAt_mod (f : A.SeedEdge → ℤ)
    (hfix : ∀ (d : A.FixedIndex), f (A.edgeForPort (.inr d)) ≡
      (A.fixedPort.get d.property).2 [ZMOD 6]) (r : R) :
    A.fixedAt r ≡
      (∑ d : A.FixedIndex, if A.seedPortAt (.inr d) = r then f (A.edgeForPort (.inr d)) else 0)
      [ZMOD 6] := by
  classical
  by_cases hp : A.fixedPort.isSome = true
  · let d : A.FixedIndex := ⟨(), hp⟩
    letI : Unique A.FixedIndex := ⟨⟨d⟩, fun _ => Subsingleton.elim _ _⟩
    let a := A.fixedPort.get hp
    have ha : A.fixedPort = some a := (Option.some_get hp).symm
    have hAt : A.fixedAt r = if r = a.1 then a.2 else 0 := by
      conv_lhs => unfold fixedAt; rw [ha]
    have hv : A.seedPortAt (.inr d) = a.1 := rfl
    have hm : f (A.edgeForPort (.inr d)) ≡ a.2 [ZMOD 6] := hfix d
    rw [Fintype.sum_unique]
    change A.fixedAt r ≡ (if A.seedPortAt (.inr d) = r then f (A.edgeForPort (.inr d)) else 0) [ZMOD 6]
    rw [hAt, hv]
    by_cases he : r = a.1 <;> simp [he, eq_comm, hm.symm]
  · letI : IsEmpty A.FixedIndex := ⟨fun d => hp d.property⟩
    have hn : A.fixedPort = none := Option.not_isSome_iff_eq_none.mp hp
    simp [fixedAt, hn]

theorem normalize_seed_values (f : A.SeedEdge → ℤ) (hnz : ∀ e, f e % 6 ≠ 0)
    (hmod : ∀ v, A.seedGraph.net f v % 6 = 0)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) :
    ∃ g : A.SeedEdge → ℤ, (∀ e, g e % 6 ≠ 0) ∧
      (∀ v, A.seedGraph.net g v % 6 = 0) ∧
      (∀ d : A.FixedIndex, g (A.edgeForPort (.inr d)) ≡
        (A.fixedPort.get d.property).2 [ZMOD 6]) := by
  classical
  by_cases hp : A.fixedPort.isSome = true
  · let d : A.FixedIndex := ⟨(), hp⟩
    let b := A.edgeForPort (.inr d)
    let x := (A.fixedPort.get hp).2
    have hl : Light x := by
      let a := A.fixedPort.get hp
      have ha : A.fixedPort = some a := (Option.some_get hp).symm
      have hh : A.fixedPort = some (a.1, a.2) := ha
      exact hlight _ _ hh
    have hx := fixedPort_mod_light x hl
    have hf := A.modSix_port f hnz hmod (.inr d)
    by_cases hs : f b ≡ x [ZMOD 6]
    · refine ⟨f, hnz, hmod, fun j => ?_⟩
      have he : j = d := Subsingleton.elim _ _
      subst j
      exact hs
    · refine ⟨fun e => -f e, fun e => ?_, fun v => ?_, fun j => ?_⟩
      · change (-f e) % 6 ≠ 0
        have hne := hnz e
        omega
      · have hn : A.seedGraph.net (fun e => -f e) v = -A.seedGraph.net f v := by
          unfold SignedGraph.net SignedGraph.contrib
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split <;> split <;> simp [mul_neg] <;> omega
        rw [hn]
        have := hmod v
        omega
      · have he : j = d := Subsingleton.elim _ _
        subst j
        change (-f b) % 6 = x % 6
        change f b % 6 ≠ x % 6 at hs
        change f b % 6 = 2 ∨ f b % 6 = 4 at hf
        omega
  · exact ⟨f, hnz, hmod, fun d => (hp d.property).elim⟩

/-- Extract the normalized modular residue data from the modular flow on
the graph with negative-loop leaves. -/
theorem extract_seed (f : A.SeedEdge → ℤ) (hnz : ∀ e, f e % 6 ≠ 0)
    (hmod : ∀ v, A.seedGraph.net f v % 6 = 0)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) :
    ∃ (s : E → Fin 5) (t : L → Bool), (A.withSeeds s t).SeedConserved := by
  classical
  obtain ⟨g, hgz, hgm, hfix⟩ := A.normalize_seed_values f hnz hmod hlight
  let s (e : E) := seedIndex (g (.inl e)) (hgz _)
  let t (l : L) : Bool := decide (g (A.edgeForPort (.inl l)) % 6 = 4)
  refine ⟨s, t, ?_⟩
  intro r
  let gg (e : E) := g (.inl e)
  let ll (l : L) := g (A.edgeForPort (.inl l))
  let vS (e : E) := positiveRepresentative (s e)
  let vT (l : L) := positiveRepresentative (lightResidue (t l))
  let internal (u : E → ℤ) : ℤ := ∑ e : E,
    ((if A.ends e false = r then u e else 0) +
    (if A.ends e true = r then (if A.positive e then -u e else u e) else 0))
  let lights (u : L → ℤ) : ℤ := ∑ l : L, if A.lightAt l = r then u l else 0
  let fixSum := ∑ d : A.FixedIndex, if A.seedPortAt (.inr d) = r
      then g (A.edgeForPort (.inr d)) else 0
  have hss (e : E) : vS e ≡ gg e [ZMOD 6] := seedIndex_mod _ _
  have htt (l : L) : vT l ≡ ll l [ZMOD 6] := by
    rcases A.modSix_port g hgz hgm (.inl l) with hl|hl
    · change ll l % 6 = 2 at hl
      have htl : t l = false := by simp [t, ← show ll l = g (A.edgeForPort (.inl l)) by rfl, hl]
      change positiveRepresentative (lightResidue (t l)) % 6 = ll l % 6
      rw [htl, hl]
      decide
    · change ll l % 6 = 4 at hl
      have htl : t l = true := by simp [t, ← show ll l = g (A.edgeForPort (.inl l)) by rfl, hl]
      change positiveRepresentative (lightResidue (t l)) % 6 = ll l % 6
      rw [htl, hl]
      decide
  have hInternal : internal vS ≡ internal gg [ZMOD 6] := by
    unfold internal
    refine modSum _ fun e _ => Int.ModEq.add ?_ ?_
    · split
      · exact hss e
      · rfl
    · split
      · split
        · exact (hss e).neg
        · exact hss e
      · rfl
  have hLights : lights vT ≡ lights ll [ZMOD 6] := by
    unfold lights
    refine modSum _ fun l _ => ?_
    split
    · exact htt l
    · rfl
  have hFixed : A.fixedAt r ≡ fixSum [ZMOD 6] := A.fixedAt_mod g hfix r
  have hSeed := (hFixed.add hInternal).add hLights
  have hnet := hgm (.inl r)
  rw [A.seedGraph_net_original, Fintype.sum_sum_type] at hnet
  change (internal gg + (lights ll + fixSum)) % 6 = 0 at hnet
  have hzero : fixSum + internal gg + lights ll ≡ 0 [ZMOD 6] := by
    change (fixSum + internal gg + lights ll) % 6 = 0
    simpa only [add_assoc, add_left_comm, add_comm] using hnet
  have hfinal := hSeed.trans hzero
  change (A.fixedAt r + internal vS +
    (∑ h : H, if A.heavyAt h = r then (0 : ℤ) else 0) + lights vT) % 6 = 0
  change (A.fixedAt r + internal vS + lights vT) % 6 = 0 at hfinal
  simpa using hfinal

end Seed
end Flow8.Remaining.Data

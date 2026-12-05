import Flow8.Euler
import Flow8.BinaryWeights
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

namespace Flow8
namespace SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- A mod-2 circulation is orientation-independent, also at loops. -/
def IsModTwoFlow (f : E → ZMod 2) : Prop := ∀ v,
  ∑ (e : E), ((if G.vertex e false = v then f e else 0) +
    (if G.vertex e true = v then f e else 0)) = 0

def IsTripleCover (f : E → Fin 3 → ZMod 2) : Prop :=
  (∀ i, G.IsModTwoFlow (fun e => f e i)) ∧ ∀ e, f e ≠ 0

lemma two_val_bounds (a : ZMod 2) : a.val = 0 ∨ a.val = 1 := by
  have h := ZMod.val_lt a
  omega

lemma two_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  rcases two_val_bounds a with h | h
  · exact (ha ((ZMod.val_eq_zero a).mp h)).elim
  · simpa [h] using (ZMod.natCast_zmod_val a).symm

/-- Rebase a triple over `𝔽₂` to give any desired nonzero vector at the
    pinned edge. The elementary transformations preserve all three
    circulation equations and remain invertible. -/
theorem rebase_triple {f : E → Fin 3 → ZMod 2} (hf : G.IsTripleCover f)
    (h : E) (d : Fin 3 → ZMod 2) (hd : d ≠ 0) :
    ∃ g : E → Fin 3 → ZMod 2, G.IsTripleCover g ∧ g h = d := by
  classical
  have hex {u : Fin 3 → ZMod 2} (hu : u ≠ 0) : ∃ i, u i ≠ 0 := by
    by_contra h
    apply hu
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex (hf.2 h)
  obtain ⟨j, hj⟩ := hex hd
  let p := Equiv.swap i j
  let q (e : E) (k : Fin 3) : ZMod 2 := f e (p k)
  let m (k : Fin 3) : ZMod 2 := if k = j then 0 else d k - q h k
  let g (e : E) (k : Fin 3) : ZMod 2 := q e k + m k * q e j
  have hq : q h j = 1 := by simpa [q, p] using two_eq_one_of_ne_zero _ hi
  have hdj : d j = 1 := two_eq_one_of_ne_zero _ hj
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro k v
    have h₁ := hf.1 (p k) v
    have h₂ := hf.1 (p j) v
    have hcalc : (∑ e, ((if G.vertex e false = v then g e k else 0) +
          (if G.vertex e true = v then g e k else 0))) =
        (∑ e, ((if G.vertex e false = v then q e k else 0) +
          (if G.vertex e true = v then q e k else 0))) +
        m k * (∑ e, ((if G.vertex e false = v then q e j else 0) +
          (if G.vertex e true = v then q e j else 0))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split <;> split <;> simp [g, mul_add] <;> ac_rfl
    rw [hcalc]
    change (∑ e, ((if G.vertex e false = v then f e (p k) else 0) +
        (if G.vertex e true = v then f e (p k) else 0))) +
        m k * (∑ e, ((if G.vertex e false = v then f e (p j) else 0) +
        (if G.vertex e true = v then f e (p j) else 0))) = 0
    simp [h₁, h₂]
  · intro e hz
    have hqj : q e j = 0 := by
      have h' := congrFun hz j
      simpa [g, m] using h'
    apply hf.2 e
    funext k
    obtain ⟨l, rfl⟩ := p.surjective k
    have h' := congrFun hz l
    simpa [g, q, hqj] using h'
  · funext k
    by_cases hkj : k = j
    · subst k
      simp [g, m, hq, hdj]
    · simp [g, m, hq, hkj]

lemma modTwo_evenSupport (f : E → ZMod 2) (hf : G.IsModTwoFlow f) :
    G.EvenSupport (Finset.univ.filter fun e => f e ≠ 0) := by
  classical
  intro v
  let S : Finset (E × Bool) := Finset.univ.filter
    (fun a => a.1 ∈ Finset.univ.filter (fun e => f e ≠ 0) ∧ G.vertex a.1 a.2 = v)
  have ht : (S.card : ZMod 2) =
      ∑ e, ((if G.vertex e false = v then f e else 0) +
        (if G.vertex e true = v then f e else 0)) := by
    simp only [S, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Fintype.sum_bool, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f e = 0
    · simp [h]
    · simp [two_eq_one_of_ne_zero _ h, add_comm]
  have hS : Even S.card := ZMod.natCast_eq_zero_iff_even.mp (ht.trans (hf v))
  exact Eq.mp (congrArg (fun s : Finset (E × Bool) => Even s.card)
    (Finset.filter_congr (fun _ _ => Iff.rfl))) hS

lemma binary_digits (n : ℕ) (hn : 0 < n ∧ n < 8) :
    ∃ d : Fin 3 → ZMod 2, d ≠ 0 ∧ (d 0).val + 2 * (d 1).val + 4 * (d 2).val = n := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(fun i => if i = 0 then 1 else if i = 1 then 0 else 0), by decide, by decide⟩
  · exact ⟨(fun i => if i = 0 then 0 else if i = 1 then 1 else 0), by decide, by decide⟩
  · exact ⟨(fun i => if i = 0 then 1 else if i = 1 then 1 else 0), by decide, by decide⟩
  · exact ⟨(fun i => if i = 0 then 0 else if i = 1 then 0 else 1), by decide, by decide⟩
  · exact ⟨(fun i => if i = 0 then 1 else if i = 1 then 0 else 1), by decide, by decide⟩
  · exact ⟨(fun i => if i = 0 then 0 else if i = 1 then 1 else 1), by decide, by decide⟩
  · exact ⟨(fun i => if i = 0 then 1 else if i = 1 then 1 else 1), by decide, by decide⟩

/-- Pinned integer 8-flow from a nowhere-zero `𝔽₂³`-flow on a positive
    signed graph. Only the existence of the triple cover is assumed here. -/
theorem pinned_eight_of_triple (hpositive : ∀ e, ¬ G.negative e)
    {f : E → Fin 3 → ZMod 2} (hf : G.IsTripleCover f) (h : E) (t : ℤ)
    (ht : InRange 8 t) : ∃ x, G.IsFlow x ∧ (∀ e, InRange 8 (x e)) ∧ x h = t := by
  classical
  obtain ⟨target, htargetNZ, htarget⟩ := binary_digits t.natAbs ht
  obtain ⟨g, hg, hgh⟩ := G.rebase_triple hf h target htargetNZ
  let s : ℤ := if t < 0 then -1 else 1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have hsign : s * (t.natAbs : ℤ) = t := by
    unfold s
    split <;> omega
  have hcircs (i : Fin 3) : ∃ x : E → ℤ, G.IsFlow x ∧
      (∀ e, if g e i = 0 then x e = 0 else x e = 1 ∨ x e = -1) ∧
      x h = s * ((target i).val : ℤ) := by
    let S := Finset.univ.filter fun e => g e i ≠ 0
    obtain ⟨x, hx, hxNZ, hxZ⟩ := G.euler_circulation S (G.modTwo_evenSupport _ (hg.1 i))
      (fun e _ => hpositive e)
    have hr (e : E) : if g e i = 0 then x e = 0 else x e = 1 ∨ x e = -1 := by
      by_cases he : g e i = 0
      · simpa [he] using hxZ e (by simp [S, he])
      · simpa [he] using hxNZ e (by simp [S, he])
    by_cases hi : g h i = 0
    · exact ⟨x, hx, hr, by have hz := hr h; simp [hi] at hz; simp [← hgh, hi, hz]⟩
    · have hval : (target i).val = 1 := by
        rw [← hgh, two_eq_one_of_ne_zero _ hi]
        decide
      have hh := hr h
      simp only [hi, if_false] at hh
      by_cases he : x h = s
      · exact ⟨x, hx, hr, by simpa [hval] using he⟩
      · refine ⟨fun e => -x e, ?_, ?_, ?_⟩
        · intro v
          have heq : (fun e => -x e) = (fun e => (0 : ℤ) + (-1) * x e) := by
            funext e
            simp
          rw [heq, G.net_add_smul, hx v]
          simp [net, contrib]
        · intro e
          have h' := hr e
          by_cases hz : g e i = 0 <;> simp [hz] at h' ⊢ <;> omega
        · rcases hs with hs | hs <;> rcases hh with h₁ | h₁ <;> simp_all
  choose x hx hxUnit hxPinned using hcircs
  have hu (i : Fin 3) (e : E) : -1 ≤ x i e ∧ x i e ≤ 1 := by
    have h' := hxUnit i e
    split at h' <;> omega
  have hnz (e : E) : x 0 e ≠ 0 ∨ x 1 e ≠ 0 ∨ x 2 e ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hg.2 e
    funext i
    have h' := hxUnit i e
    fin_cases i <;> split at h' <;> simp_all
  obtain ⟨flow, bounds⟩ := G.binary_flow (x 0) (x 1) (x 2) (hx _) (hx _) (hx _)
    (hu _) (hu _) (hu _) hnz
  refine ⟨_, flow, bounds, ?_⟩
  rw [hxPinned, hxPinned, hxPinned, ← hsign]
  have htargetZ := congrArg (fun n : ℕ => (n : ℤ)) htarget
  push_cast at htargetZ
  rcases hs with hs | hs <;> rw [hs] <;> omega

end SignedGraph
end Flow8

namespace Flow8

universe u

/-- The Jaeger–Kilpatrick triple-cover theorem on bridgeless ordinary
    multigraphs, represented using all-positive signed bidirections. -/
def JaegerTripleCover : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    (∀ e, ¬ G.negative e) → (∀ S, (G.boundary S).card ≠ 1) →
    ∃ f, G.IsTripleCover f

end Flow8

import Flow8.FactorProfile
import Flow8.FactorKit.Count
import Mathlib.Tactic.Convert

namespace Flow8.FactorNetwork

open Finset MFFactor Classical
open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : FactorNetwork V E)

private def copyDartEquiv : (G.Copies × Bool) ≃ G.copyGraph.Dart where
  toFun p := G.copyGraph.dart p.1 p.2
  invFun a := (a.id, a.bit)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_copy_darts {A : Type*} [AddCommMonoid A] (f : G.copyGraph.Dart → A) :
    (∑ a, f a) = ∑ e, ∑ b : Bool, ∑ i : Fin (G.mult e), f (G.copyGraph.dart ⟨e,i⟩ b) := by
  rw [← (G.copyDartEquiv).sum_comp f, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  rfl

/-- Cardinality of any collection of copies specified at their distinguished ends. -/
private theorem count_darts (P : E → Bool → Prop) :
    (#{a : G.copyGraph.Dart | P a.id.1 a.bit} : ℤ) =
      ∑ e, ∑ b : Bool, if P e b then (G.mult e : ℤ) else 0 := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [G.sum_copy_darts]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : P e b <;> simp [h, MultiGraph.dart]

private theorem cast_outsideSet (S : Finset V) (v : V) :
    (outsideSet G.copyGraph S v : ℤ) =
      ∑ e, ∑ b : Bool, if G.ends e b = v ∧ G.ends e (!b) ∉ S then (G.mult e : ℤ) else 0 := by
  classical
  unfold outsideSet
  have heq :
      #{a : G.copyGraph.Dart | a.fst ∉ S ∧ a.snd = v} =
      #{a : G.copyGraph.Dart | a.fst = v ∧ a.snd ∉ S} := by
    apply Finset.card_bij (fun a _ => a.symm)
    · intro a ha; simpa [and_comm] using ha
    · intro a _ a' _ h; simpa using congrArg MultiGraph.Dart.symm h
    · intro a ha
      exact ⟨a.symm, by simpa [and_comm] using ha, by simp⟩
  rw [heq]
  rw [show (#{a : G.copyGraph.Dart | a.fst = v ∧ a.snd ∉ S} : ℤ) =
      (#{a : G.copyGraph.Dart | G.ends a.id.1 a.bit = v ∧ G.ends a.id.1 (!a.bit) ∉ S} : ℤ) from rfl]
  convert G.count_darts (fun e b => G.ends e b = v ∧ G.ends e (!b) ∉ S) using 1
  · congr 1
    simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.ends a.id.1 a.bit = v ∧ G.ends a.id.1 (!a.bit) ∉ S <;> simp [ha]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : G.ends e b = v ∧ G.ends e (!b) ∉ S <;> simp [h]

private theorem cast_fromSet (S : Finset V) (v : V) :
    (fromSet G.copyGraph S v : ℤ) =
      ∑ e, ∑ b : Bool, if G.ends e b = v ∧ G.ends e (!b) ∈ S then (G.mult e : ℤ) else 0 := by
  classical
  unfold fromSet
  have heq :
      #{a : G.copyGraph.Dart | a.fst ∈ S ∧ a.snd = v} =
      #{a : G.copyGraph.Dart | a.fst = v ∧ a.snd ∈ S} := by
    apply Finset.card_bij (fun a _ => a.symm)
    · intro a ha; simpa [and_comm] using ha
    · intro a _ a' _ h; simpa using congrArg MultiGraph.Dart.symm h
    · intro a ha
      exact ⟨a.symm, by simpa [and_comm] using ha, by simp⟩
  rw [heq]
  rw [show (#{a : G.copyGraph.Dart | a.fst = v ∧ a.snd ∈ S} : ℤ) =
      (#{a : G.copyGraph.Dart | G.ends a.id.1 a.bit = v ∧ G.ends a.id.1 (!a.bit) ∈ S} : ℤ) from rfl]
  convert G.count_darts (fun e b => G.ends e b = v ∧ G.ends e (!b) ∈ S) using 1
  · congr 1
    simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.ends a.id.1 a.bit = v ∧ G.ends a.id.1 (!a.bit) ∈ S <;> simp [ha]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : G.ends e b = v ∧ G.ends e (!b) ∈ S <;> simp [h]

private theorem sideDegree_eq_profile_sum (S T : Finset V) (hST : Disjoint S T) :
    G.sideDegree (G.profile S T) =
      ∑ v ∈ T, (outsideSet G.copyGraph S v : ℤ) := by
  classical
  simp only [sideDegree, ne_eq, G.profile_false, G.profile_true S T hST, G.cast_outsideSet]
  rw [Finset.sum_comm (s := T) (t := (univ : Finset E))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm (s := T) (t := (univ : Finset Bool))]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : G.ends e (!b) ∈ S
  · simp [h]
  · simp [h, eq_comm]

private theorem toSecond_eq_profile_sum (S T : Finset V) (hST : Disjoint S T)
    (c : (G.rest S T).ConnectedComponent) :
    G.toSecond (G.profile S T) c =
      ∑ v, if G.profile S T v = .inr c then (fromSet G.copyGraph T v : ℤ) else 0 := by
  classical
  simp only [toSecond, G.profile_true S T hST, G.cast_fromSet]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset E))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset Bool))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (v : V) :
      (if G.profile S T v = .inr c then
        if G.ends e b = v ∧ G.ends e (!b) ∈ T then (G.mult e : ℤ) else 0 else 0) =
      (if G.ends e b = v then
        if G.profile S T (G.ends e b) = .inr c ∧ G.ends e (!b) ∈ T then
          (G.mult e : ℤ) else 0 else 0) := by
    by_cases hv : G.ends e b = v
    · subst v; simp [ite_and]
    · simp [hv]
  simp only [h]
  simp [eq_comm]

private theorem componentSum (S T : Finset V) (c : (G.rest S T).ConnectedComponent)
    (f : V → ℤ) :
    (∑ v, if G.profile S T v = .inr c then f v else 0) =
      ∑ v ∈ (univ.filter fun v : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
        (G.rest S T).connectedComponentMk v = c), f v := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun v _ => v.val)
  · intro v hv
    simp only [Finset.mem_filter, mem_univ, true_and] at hv ⊢
    exact (G.profile_inr_iff S T v c).mpr ⟨v.property, hv⟩
  · intro v _ w _ hw; exact Subtype.ext hw
  · intro v hv
    simp only [Finset.mem_filter, mem_univ, true_and] at hv
    obtain ⟨h, hh⟩ := (G.profile_inr_iff S T v c).mp hv
    exact ⟨⟨v,h⟩, by simpa using hh, rfl⟩
  · intros; rfl

private theorem q_eq_oddCount (S T : Finset V) (hST : Disjoint S T)
    (d : V → ℤ) (hd : ∀ v, 0 ≤ d v) :
    G.q (G.profile S T) d = (oddCnt G.copyGraph (fun v => (d v).toNat) S T : ℤ) := by
  classical
  letI : Fintype ((G.copyGraph.simple.induce (((S ∪ T : Finset V) : Set V)ᶜ)).ConnectedComponent) :=
    G.restComponentFintype S T
  rw [G.q_eq_card_counted]
  congr 1
  unfold counted oddCnt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext c
  simp only [Finset.mem_filter, mem_univ, true_and]
  change G.qTerm (G.profile S T) d c % 2 = 1 ↔ Odd (∑ w ∈ univ.filter
      (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) => (G.rest S T).connectedComponentMk w = c),
    ((d w).toNat + fromSet G.copyGraph T w))
  rw [qTerm, partSum, G.toSecond_eq_profile_sum S T hST c,
    G.componentSum, G.componentSum, ← Finset.sum_add_distrib, Nat.odd_iff]
  have hcast :
      (((∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
          (G.rest S T).connectedComponentMk w = c),
        ((d w).toNat + fromSet G.copyGraph T w)) : ℕ) : ℤ) =
      ∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
          (G.rest S T).connectedComponentMk w = c),
        (d w + (fromSet G.copyGraph T w : ℤ)) := by
    simp [Nat.cast_sum, Nat.cast_add, Int.toNat_of_nonneg, hd]
  rw [← hcast]
  omega

/-- The finite multigraph f-factor theorem in the capacity notation of the manuscript. -/
theorem exists_factor (d : V → ℤ) (hd : ∀ v, 0 ≤ d v)
    (hdelta : ∀ S T : Finset V, Disjoint S T → 0 ≤ G.delta (G.profile S T) d) :
    ∃ j : E → ℕ, G.IsFactor d j := by
  classical
  let f : V → ℕ := fun v => (d v).toNat
  have hf v : (f v : ℤ) = d v := Int.toNat_of_nonneg (hd v)
  have hcrit S T (hst : Disjoint S T) := hdelta S T hst
  have h :
      ∀ S T : Finset V, Disjoint S T → (oddCnt G.copyGraph f S T : ℤ) ≤
      ∑ v ∈ S, (f v : ℤ) - ∑ v ∈ T, (f v : ℤ) + ∑ v ∈ T, (outsideSet G.copyGraph S v : ℤ) := by
    intro S T hst
    have hp := hcrit S T hst
    unfold delta partSum at hp
    rw [G.q_eq_oddCount S T hst d hd, G.sideDegree_eq_profile_sum S T hst] at hp
    change 0 ≤ _ - (oddCnt G.copyGraph f S T : ℤ) at hp
    simpa only [G.profile_false, G.profile_true S T hst, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← hf, sub_nonneg] using hp
  obtain ⟨K, hK⟩ := MFFactor.exists_factor_of_condition G.copyGraph f h
  let j (e : E) : ℕ := #{i : Fin (G.mult e) | (⟨e,i⟩ : G.Copies) ∈ K}
  refine ⟨j, ⟨fun e => ?_, fun v => ?_⟩⟩
  · have hle := Finset.card_filter_le (s := (univ : Finset (Fin (G.mult e)))) (fun i => (⟨e,i⟩ : G.Copies) ∈ K)
    simpa [j] using hle
  · have hKv : (#{a : G.copyGraph.Dart | a.fst = v ∧ a.edge ∈ K} : ℤ) = d v := by
      rw [← hf v]
      congr 1
      rw [← hK v]
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.fst = v ∧ a.edge ∈ K <;> simp [ha]
    rw [← hKv]
    unfold degree incidenceSum
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [G.sum_copy_darts]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [j, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      MultiGraph.Dart.fst, MultiGraph.Dart.edge, MultiGraph.dart, copyGraph]
    by_cases h : G.ends e b = v <;> simp [h]

end Flow8.FactorNetwork

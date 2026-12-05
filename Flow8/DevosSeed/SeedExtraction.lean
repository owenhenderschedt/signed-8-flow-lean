import Flow8.DevosSeed.Shrubbery
import Flow8.DevosSeed.Watering
import Flow8.CRT

/-! The conversion in the last paragraph of §6.3. At cubic vertices a
watering has conservation in both coordinates, and zero negative parity is
precisely the balance clause in the modular seed theorem. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

theorem supportDegree_eq_subgraphDegree (A : Finset E) (v : V) :
    G.supportDegree A v = G.subgraphDegree A v := by
  classical
  simp only [supportDegree, incidenceDegree, subgraphDegree, Finset.card_filter,
    Finset.product_eq_sprod, Finset.sum_product, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

lemma cast_sign_two (e : E) (b : Bool) : (G.sign e b : ZMod 2) = 1 := by
  rcases G.sign_eq e b with h | h <;> rw [h] <;> decide

theorem modularNet_pair (two : E → ZMod 2) (three : E → ZMod 3) (v : V) :
    G.modularNet (fun e => (two e, three e)) v = (G.netTwo two v, G.netThree three v) := by
  unfold modularNet netTwo netThree
  let P₁ := RingHom.fst (ZMod 2) (ZMod 3)
  let P₂ := RingHom.snd (ZMod 2) (ZMod 3)
  apply Prod.ext
  · change P₁ (∑ _, _) = ∑ _, _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : G.vertex e false = v <;> by_cases h₂ : G.vertex e true = v <;>
      simp [h₁, h₂, P₁, G.cast_sign_two]
  · change P₂ (∑ _, _) = ∑ _, _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : G.vertex e false = v <;> by_cases h₂ : G.vertex e true = v <;>
      simp [h₁, h₂, P₂]

/-- The negative sign of a support is measured additively modulo two. -/
noncomputable def negativeParityOn (A : Finset E) : ZMod 2 := by
  classical
  exact ((A.filter G.negative).card : ZMod 2)

@[simp] theorem negativeParityOn_empty : G.negativeParityOn ∅ = 0 := by
  classical
  simp [negativeParityOn]

theorem negativeParityOn_union [DecidableEq E] {A B : Finset E} (h : Disjoint A B) :
    G.negativeParityOn (A ∪ B) = G.negativeParityOn A + G.negativeParityOn B := by
  classical
  have hd : Disjoint (A.filter G.negative) (B.filter G.negative) :=
    Finset.disjoint_filter_filter h
  simp [negativeParityOn, Finset.filter_union, Finset.card_union_of_disjoint hd]

theorem even_negativeCard_of_zeroPar [DecidableEq E] (w : G.WateringOn Finset.univ)
    (h : G.negativeParityOn w.binarySupport = 0) :
    Even (Nat.card {e : E // G.negative e ∧ w.two e ≠ 0}) := by
  classical
  have hc : w.binarySupport.filter G.negative =
      (Finset.univ : Finset E).filter (fun e => G.negative e ∧ w.two e ≠ 0) := by
    ext e
    simp only [Finset.mem_filter, w.mem_binarySupport, Finset.mem_univ, true_and]
    exact and_comm
  rw [negativeParityOn, hc, ZMod.natCast_eq_zero_iff_even] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

/-- A balanced watering on a cubic graph is the desired balanced
nowhere-zero modular flow. -/
theorem hasBalancedModSix_of_watering [DecidableEq E] (hC : G.Cubic)
    (w : G.WateringOn Finset.univ) (hParity : G.negativeParityOn w.binarySupport = 0) :
    G.HasBalancedModSix := by
  apply G.balanced_mod_six_iff_two_three.mpr
  refine ⟨fun e => (w.two e,w.three e), ?_, ?_, G.even_negativeCard_of_zeroPar w hParity⟩
  · intro e he
    rcases w.nonzero_in e (Finset.mem_univ _) with h | h
    · exact h (congrArg Prod.fst he)
    · exact h (congrArg Prod.snd he)
  · intro v
    have h₁ := w.binary_conserved v
    have h₂ := w.ternary_conserved v
    rw [G.supportDegree_univ_eq_degree, hC v] at h₂
    simp only [wateringTernary, or_true, if_true] at h₂
    rw [G.modularNet_pair, h₁, h₂]
    rfl

end Flow8.SignedGraph

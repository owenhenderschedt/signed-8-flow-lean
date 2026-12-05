import Flow8.DevosSeed.Removable

/-! Base and gluing cases for the nowhere-zero watering induction. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

def emptyWatering : G.WateringOn ∅ where
  two := fun _ => 0
  three := fun _ => 0
  zero_out := fun _ _ => ⟨rfl,rfl⟩
  nonzero_in := fun _ h => (Finset.notMem_empty _ h).elim
  binary_conserved := by intro v; simp [netTwo]
  ternary_conserved := by intro v; simp [wateringTernary, supportDegree, netThree]

@[simp] theorem binarySupport_emptyWatering : G.emptyWatering.binarySupport = ∅ := by
  ext e
  simp [WateringOn.binarySupport, emptyWatering]

theorem incidenceDegree_pos_of_end (e : E) (b : Bool) :
    0 < G.incidenceDegree e (G.vertex e b) := by
  cases b <;> simp [incidenceDegree]

theorem supportDegree_pos_of_end {A : Finset E} {e : E} (h : e ∈ A) (b : Bool) :
    0 < G.supportDegree A (G.vertex e b) := by
  exact (G.incidenceDegree_pos_of_end e b).trans_le (Finset.single_le_sum
    (fun f _ => Nat.zero_le (G.incidenceDegree f (G.vertex e b))) h)

/-- Distinct vertex supports in degree form. This allows isolated ambient
vertices in either support. -/
def VertexSeparated (A B : Finset E) : Prop :=
  ∀ v, G.supportDegree A v = 0 ∨ G.supportDegree B v = 0

theorem VertexSeparated.disjoint {A B : Finset E} (h : G.VertexSeparated A B) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro e heA heB
  have hA := G.supportDegree_pos_of_end heA false
  have hB := G.supportDegree_pos_of_end heB false
  exact (h (G.vertex e false)).elim (by omega) (by omega)

theorem WateringOn.ternary_zero_of_degree_zero {A : Finset E} (w : G.WateringOn A)
    {v : V} (h : G.supportDegree A v = 0) : G.netThree w.three v = 0 := by
  simpa [wateringTernary,h] using w.ternary_conserved v

/-- Join disjoint components with no linking edge. Each existing binary
support is retained, and their union is the new binary support. -/
def WateringOn.glue {A B : Finset E} (w : G.WateringOn A) (z : G.WateringOn B)
    (hsep : G.VertexSeparated A B) : G.WateringOn (A ∪ B) where
  two e := w.two e + z.two e
  three e := w.three e + z.three e
  zero_out := by
    intro e he
    have hA : e ∉ A := fun h => he (Finset.mem_union_left B h)
    have hB : e ∉ B := fun h => he (Finset.mem_union_right A h)
    simp [(w.zero_out e hA).1, (w.zero_out e hA).2, (z.zero_out e hB).1, (z.zero_out e hB).2]
  nonzero_in := by
    intro e he
    rcases Finset.mem_union.mp he with hA|hB
    · have hB : e ∉ B := fun hh => Finset.disjoint_left.mp (VertexSeparated.disjoint G hsep) hA hh
      simpa [(z.zero_out e hB).1, (z.zero_out e hB).2] using w.nonzero_in e hA
    · have hA : e ∉ A := fun hh => Finset.disjoint_left.mp (VertexSeparated.disjoint G hsep) hh hB
      simpa [(w.zero_out e hA).1, (w.zero_out e hA).2] using z.nonzero_in e hB
  binary_conserved := by
    intro v
    rw [G.netTwo_add, w.binary_conserved, z.binary_conserved, add_zero]
  ternary_conserved := by
    intro v
    rw [G.supportDegree_union A B (VertexSeparated.disjoint G hsep), G.netThree_add]
    rcases hsep v with hA|hB
    · rw [hA, zero_add, WateringOn.ternary_zero_of_degree_zero G w hA, zero_add]
      exact z.ternary_conserved v
    · rw [hB, add_zero, WateringOn.ternary_zero_of_degree_zero G z hB, add_zero]
      exact w.ternary_conserved v

theorem WateringOn.glue_binarySupport {A B : Finset E} (w : G.WateringOn A)
    (z : G.WateringOn B) (hsep : G.VertexSeparated A B) :
    (WateringOn.glue G w z hsep).binarySupport = w.binarySupport ∪ z.binarySupport := by
  ext e
  simp only [WateringOn.mem_binarySupport, Finset.mem_union]
  change w.two e + z.two e ≠ 0 ↔ w.two e ≠ 0 ∨ z.two e ≠ 0
  by_cases hA : e ∈ A
  · have hB : e ∉ B := fun hh => Finset.disjoint_left.mp (VertexSeparated.disjoint G hsep) hA hh
    simp [(z.zero_out e hB).1]
  · simp [(w.zero_out e hA).1]

theorem netThree_smul (a : ZMod 3) (x : E → ZMod 3) (v : V) :
    G.netThree (fun e => a * x e) v = a * G.netThree x v := by
  have h := G.netThree_add_mul (fun _ => 0) x a v
  simpa [show G.netThree (fun _ => 0) v = 0 by simp [netThree]] using h

/-- A common sign change in the ternary part preserves the watering and
does not alter its binary part. -/
def WateringOn.scaleThree {A : Finset E} (w : G.WateringOn A)
    (a : ZMod 3) (ha : a = 1 ∨ a = -1) : G.WateringOn A where
  two := w.two
  three e := a * w.three e
  zero_out := by
    intro e he
    simp [w.zero_out e he]
  nonzero_in := by
    intro e he
    rcases ha with h|h <;> simpa [h] using w.nonzero_in e he
  binary_conserved := w.binary_conserved
  ternary_conserved := by
    intro v
    rw [G.netThree_smul]
    rcases ha with h|h <;> simpa [h,wateringTernary_neg_iff] using w.ternary_conserved v

/-- The bridge root of a component may previously have degree zero, one,
or two. In all three cases one common sign change of the component
makes its watering compatible with the nonzero bridge contribution. -/
local instance (d : ℕ) (x : ZMod 3) : Decidable (wateringTernary d x) := by
  unfold wateringTernary
  split <;> infer_instance

theorem wateringTernary_scale_to_add (d : ℕ) (b c : ZMod 3) (h₀ : d ≤ 2)
    (hb : wateringTernary d b) (hc : c ≠ 0) :
    ∃ a : ZMod 3, (a = 1 ∨ a = -1) ∧ wateringTernary (d + 1) (a * b + c) := by
  have hTable : ∀ d : Fin 3, ∀ b c : ZMod 3, wateringTernary d.val b → c ≠ 0 →
    ∃ a : ZMod 3, (a = 1 ∨ a = -1) ∧ wateringTernary (d.val + 1) (a * b + c) := by
    decide
  exact hTable ⟨d, by omega⟩ b c hb hc

private def oneEdgeValue (e : E) (t : ZMod 3) (f : E) : ZMod 3 :=
  if f = e then t else 0

private theorem netThree_oneEdge (e : E) (t : ZMod 3) (v : V) :
    G.netThree (oneEdgeValue e t) v =
      (if G.vertex e false = v then (G.sign e false : ZMod 3) * t else 0) +
      (if G.vertex e true = v then (G.sign e true : ZMod 3) * t else 0) := by
  unfold netThree
  rw [Finset.sum_eq_single e]
  · simp [oneEdgeValue]
  · intro f _ h
    simp [oneEdgeValue,h]
  · simp

/-- Insert a nonloop boundary bridge with binary coordinate zero and
ternary coordinate one, assuming the adjusted individual endpoint
contributions have the desired degree-one-higher boundary. -/
def WateringOn.attachBridge {A : Finset E} (w : G.WateringOn A) (e : E)
    (he : e ∉ A) (hne : G.vertex e false ≠ G.vertex e true)
    (h0 : wateringTernary (G.supportDegree A (G.vertex e false) + 1)
      (G.netThree w.three (G.vertex e false) + (G.sign e false : ZMod 3)))
    (h1 : wateringTernary (G.supportDegree A (G.vertex e true) + 1)
      (G.netThree w.three (G.vertex e true) + (G.sign e true : ZMod 3))) :
    G.WateringOn (insert e A) where
  two := w.two
  three f := w.three f + oneEdgeValue e 1 f
  zero_out := by
    intro f hf
    have hA : f ∉ A := fun h => hf (Finset.mem_insert_of_mem h)
    have hne : f ≠ e := fun h => hf (h.symm ▸ Finset.mem_insert_self _ _)
    simp [w.zero_out f hA, oneEdgeValue,hne]
  nonzero_in := by
    intro f hf
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      right
      simp [(w.zero_out e he).2, oneEdgeValue]
    · have hd : f ≠ e := fun hn => he (hn ▸ h)
      simpa [oneEdgeValue,hd] using w.nonzero_in f h
  binary_conserved := w.binary_conserved
  ternary_conserved := by
    intro v
    rw [G.netThree_add, G.netThree_oneEdge]
    have hd : G.supportDegree (insert e A) v = G.incidenceDegree e v + G.supportDegree A v := by
      simp [supportDegree, he]
    rw [hd]
    by_cases hf : v = G.vertex e false
    · subst v
      simpa [incidenceDegree,hne.symm, add_comm (1 : ℕ)] using h0
    · by_cases ht : v = G.vertex e true
      · subst v
        simpa [incidenceDegree,hne, add_comm (1 : ℕ)] using h1
      · have h := w.ternary_conserved v
        simpa [incidenceDegree,Ne.symm hf,Ne.symm ht] using h

/-- Bridge gluing for the induction's first claim, including the case
where an endpoint becomes isolated when the bridge is removed. -/
theorem watering_glue_bridge {A B : Finset E} (w : G.WateringOn A) (z : G.WateringOn B)
    (sep : G.VertexSeparated A B) (e : E) (he : e ∉ A ∪ B)
    (hne : G.vertex e false ≠ G.vertex e true)
    (hA₀ : G.supportDegree A (G.vertex e false) ≤ 2)
    (hB₀ : G.supportDegree B (G.vertex e false) = 0)
    (hA₁ : G.supportDegree A (G.vertex e true) = 0)
    (hB₁ : G.supportDegree B (G.vertex e true) ≤ 2) :
    ∃ f : G.WateringOn (insert e (A ∪ B)),
      f.binarySupport = w.binarySupport ∪ z.binarySupport := by
  obtain ⟨a, ha, hwa⟩ := wateringTernary_scale_to_add _ _ _ hA₀
    (w.ternary_conserved (G.vertex e false)) (G.signThree_ne_zero e false)
  obtain ⟨b, hb, hzb⟩ := wateringTernary_scale_to_add _ _ _ hB₁
    (z.ternary_conserved (G.vertex e true)) (G.signThree_ne_zero e true)
  let ww := WateringOn.scaleThree G w a ha
  let zz := WateringOn.scaleThree G z b hb
  let g := WateringOn.glue G ww zz sep
  have hdeg (v : V) : G.supportDegree (A ∪ B) v = G.supportDegree A v + G.supportDegree B v :=
    G.supportDegree_union A B (VertexSeparated.disjoint G sep) v
  have hnet (v : V) : G.netThree g.three v = a * G.netThree w.three v + b * G.netThree z.three v := by
    change G.netThree (fun e => a * w.three e + b * z.three e) v = _
    rw [G.netThree_add, G.netThree_smul, G.netThree_smul]
  have h0 : wateringTernary (G.supportDegree (A ∪ B) (G.vertex e false) + 1)
      (G.netThree g.three (G.vertex e false) + (G.sign e false : ZMod 3)) := by
    rw [hdeg,hnet,hB₀, WateringOn.ternary_zero_of_degree_zero G z hB₀, mul_zero, add_zero, add_zero]
    exact hwa
  have h1 : wateringTernary (G.supportDegree (A ∪ B) (G.vertex e true) + 1)
      (G.netThree g.three (G.vertex e true) + (G.sign e true : ZMod 3)) := by
    rw [hdeg,hnet,hA₁, WateringOn.ternary_zero_of_degree_zero G w hA₁, mul_zero, zero_add, zero_add]
    exact hzb
  let f := WateringOn.attachBridge G g e he hne h0 h1
  refine ⟨f, ?_⟩
  exact WateringOn.glue_binarySupport G ww zz sep

end Flow8.SignedGraph

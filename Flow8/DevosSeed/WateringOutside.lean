import Flow8.DevosSeed.WateringChoices

/-! Boundary completion away from the removable circuit. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

def outsideSupport (A : Finset E) (X : Finset V) : Finset E :=
  A.filter fun e => G.vertex e false ∉ X ∧ G.vertex e true ∉ X

def insideSupport (A : Finset E) (X : Finset V) : Finset E :=
  A.filter fun e => G.vertex e false ∈ X ∧ G.vertex e true ∈ X

def borderSupport (A : Finset E) (X : Finset V) : Finset E :=
  A.filter fun e => (G.vertex e false ∈ X) ≠ (G.vertex e true ∈ X)

def outsideEnd (X : Finset V) (e : E) : Bool :=
  if G.vertex e false ∈ X then true else false

def outsideVertex (X : Finset V) (e : E) : V :=
  G.vertex e (G.outsideEnd X e)

def borderAt (A : Finset E) (X : Finset V) (v : V) : Finset E :=
  (G.borderSupport A X).filter (fun e => G.outsideVertex X e = v)

theorem outsideSupport_subset (A : Finset E) (X : Finset V) : G.outsideSupport A X ⊆ A :=
  Finset.filter_subset _ _

theorem insideSupport_subset (A : Finset E) (X : Finset V) : G.insideSupport A X ⊆ A :=
  Finset.filter_subset _ _

theorem borderSupport_subset (A : Finset E) (X : Finset V) : G.borderSupport A X ⊆ A :=
  Finset.filter_subset _ _

theorem outsideVertex_not_mem {A : Finset E} {X : Finset V} {e : E}
    (he : e ∈ G.borderSupport A X) : G.outsideVertex X e ∉ X := by
  have h := (Finset.mem_filter.mp he).2
  by_cases hb : G.vertex e false ∈ X
  · intro hi
    have ht : G.vertex e true ∈ X := by simpa [outsideVertex, outsideEnd, hb] using hi
    exact h (propext ⟨fun _ => ht, fun _ => hb⟩)
  · simpa [outsideVertex, outsideEnd, hb]

theorem outsideEnd_other_inside {A : Finset E} {X : Finset V} {e : E}
    (he : e ∈ G.borderSupport A X) : G.vertex e (!(G.outsideEnd X e)) ∈ X := by
  have h := (Finset.mem_filter.mp he).2
  by_cases hb : G.vertex e false ∈ X
  · simp [outsideEnd, hb]
  · by_contra ht
    have ht' : G.vertex e true ∉ X := by simpa [outsideEnd, hb] using ht
    exact h (propext ⟨fun h => (hb h).elim, fun h => (ht' h).elim⟩)

theorem supportDegree_outside_add_borderAt (A : Finset E) (X : Finset V)
    {v : V} (hv : v ∉ X) :
    G.supportDegree A v = G.supportDegree (G.outsideSupport A X) v + (G.borderAt A X v).card := by
  classical
  unfold supportDegree outsideSupport borderAt borderSupport
  simp only [Finset.card_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h0 : G.vertex e false ∈ X <;> by_cases h1 : G.vertex e true ∈ X
  · have hn0 : G.vertex e false ≠ v := fun h => hv (h ▸ h0)
    have hn1 : G.vertex e true ≠ v := fun h => hv (h ▸ h1)
    simp [incidenceDegree, h0,h1,hn0,hn1]
  · have hn0 : G.vertex e false ≠ v := fun h => hv (h ▸ h0)
    simp [incidenceDegree, outsideVertex, outsideEnd, h0,h1,hn0]
  · have hn1 : G.vertex e true ≠ v := fun h => hv (h ▸ h1)
    simp [incidenceDegree, outsideVertex, outsideEnd, h0,h1,hn1]
  · simp [h0,h1]

theorem signThree_mul_self (e : E) (b : Bool) :
    (G.sign e b : ZMod 3) * (G.sign e b : ZMod 3) = 1 := by
  rw [← Int.cast_mul, G.sign_mul_self]
  simp

theorem signThree_ne_zero (e : E) (b : Bool) : (G.sign e b : ZMod 3) ≠ 0 := by
  intro h
  have hp := G.signThree_mul_self e b
  rw [h, zero_mul] at hp
  exact zero_ne_one hp

theorem signThree_mul_ne_zero (e : E) (b : Bool) {a : ZMod 3} (ha : a ≠ 0) :
    (G.sign e b : ZMod 3) * a ≠ 0 := by
  intro h
  apply ha
  calc
    a = ((G.sign e b : ZMod 3) * (G.sign e b : ZMod 3)) * a := by rw [G.signThree_mul_self, one_mul]
    _ = (G.sign e b : ZMod 3) * ((G.sign e b : ZMod 3) * a) := mul_assoc _ _ _
    _ = 0 := by rw [h,mul_zero]

/-- Turn a prescribed contribution at the outside end into an edge value. -/
def borderValue (A : Finset E) (X : Finset V) (c : E → ZMod 3) (e : E) : ZMod 3 :=
  if e ∈ G.borderSupport A X then (G.sign e (G.outsideEnd X e) : ZMod 3) * c e else 0

theorem netThree_borderValue (A : Finset E) (X : Finset V) (c : E → ZMod 3)
    {v : V} (hv : v ∉ X) :
    G.netThree (G.borderValue A X c) v = ∑ e ∈ G.borderAt A X v, c e := by
  classical
  let f (e : E) : ZMod 3 := if e ∈ G.borderSupport A X then
    if G.outsideVertex X e = v then c e else 0 else 0
  have hf : (∑ e, f e) = ∑ e ∈ G.borderAt A X v, c e := by
    symm
    unfold borderAt
    rw [Finset.sum_filter]
    calc
      _ = ∑ e ∈ G.borderSupport A X, f e := by
        refine Finset.sum_congr rfl fun e he => ?_
        simp [f, he]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by simp [f,he])
  rw [← hf]
  unfold netThree
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ G.borderSupport A X
  · have hInside := G.outsideEnd_other_inside he
    cases ho : G.outsideEnd X e
    · have hne : G.vertex e true ≠ v := fun h => hv (h ▸ (by simpa [ho] using hInside))
      have hs := G.signThree_mul_self e false
      simp [f, borderValue, outsideVertex, he, ho, hne, ← mul_assoc, hs]
    · have hne : G.vertex e false ≠ v := fun h => hv (h ▸ (by simpa [ho] using hInside))
      have hs := G.signThree_mul_self e true
      simp [f, borderValue, outsideVertex, he, ho, hne, ← mul_assoc, hs]
  · simp [f, borderValue, he]

/-- Add nonzero values on the cut edges while keeping the outside watering
unchanged on edges with both ends outside the circuit shore. The construction
uses only the ambient degree bound and the elementary ternary choices. -/
theorem exists_border_padding [Fintype V]
    (A : Finset E) (X : Finset V) (w : G.WateringOn (G.outsideSupport A X))
    (hmax : ∀ v, G.supportDegree A v ≤ 3) :
    ∃ b : E → ZMod 3,
      (∀ e ∈ G.borderSupport A X, b e ≠ 0) ∧
      (∀ e ∉ G.borderSupport A X, b e = 0) ∧
      ∀ v ∉ X, wateringTernary (G.supportDegree A v)
        (G.netThree (fun e => w.three e + b e) v) := by
  classical
  have hl (v : V) :
      ∃ f : E → ZMod 3, (∀ e ∈ G.borderAt A X v, f e ≠ 0) ∧
        (v ∉ X → wateringTernary (G.supportDegree A v)
          (G.netThree w.three v + ∑ e ∈ G.borderAt A X v, f e)) := by
    by_cases hv : v ∈ X
    · exact ⟨fun _ => 1, by simp, fun h => (h hv).elim⟩
    · have hd := G.supportDegree_outside_add_borderAt A X hv
      obtain ⟨f, hf, hf'⟩ := Flow8.exists_watering_padding (G.borderAt A X v)
        (G.supportDegree (G.outsideSupport A X) v) (G.netThree w.three v)
        (hd ▸ hmax v) (w.ternary_conserved v)
      exact ⟨f, hf, fun _ => hd.symm ▸ hf'⟩
  choose c hc hnet using hl
  let k (e : E) := c (G.outsideVertex X e) e
  let b := G.borderValue A X k
  refine ⟨b, ?_, ?_, ?_⟩
  · intro e he
    have he' : e ∈ G.borderAt A X (G.outsideVertex X e) := Finset.mem_filter.mpr ⟨he,rfl⟩
    unfold b borderValue
    rw [if_pos he]
    exact G.signThree_mul_ne_zero e _ (hc _ e he')
  · intro e he
    simp [b, borderValue, he]
  · intro v hv
    have hs : (∑ e ∈ G.borderAt A X v, k e) = ∑ e ∈ G.borderAt A X v, c v e := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp [k, (Finset.mem_filter.mp he).2]
    have hn := G.netThree_add_mul w.three b 1 v
    simp only [one_mul] at hn
    rw [hn, show G.netThree b v = ∑ e ∈ G.borderAt A X v, k e from
      G.netThree_borderValue A X k hv, hs]
    exact hnet v hv

end Flow8.SignedGraph

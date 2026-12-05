import Flow8.BalancedReduction
import Flow8.EvenSubgraph
import Flow8.Charges
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The edge-support formulation of Definition 6.1 and Proposition 6.1 in
DeVos et al. Vertex sets of subgraphs are explicit; unused ambient vertices
have no effect. This handles loops and parallel edges throughout. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] (G : SignedGraph V E)

/-- Edges in an ambient edge selection with both endpoints in `X`. -/
def edgesInside (A : Finset E) (X : Finset V) : Finset E :=
  A.filter (fun e => G.vertex e false ∈ X ∧ G.vertex e true ∈ X)

/-- Edges in an ambient edge selection with precisely one endpoint in `X`. -/
noncomputable def boundaryOn (A : Finset E) (X : Finset V) : Finset E := by
  classical
  exact A.filter (fun e => (G.vertex e false ∈ X) ≠ (G.vertex e true ∈ X))

@[simp] theorem mem_edgesInside {A : Finset E} {X : Finset V} {e : E} :
    e ∈ G.edgesInside A X ↔ e ∈ A ∧ G.vertex e false ∈ X ∧ G.vertex e true ∈ X := by
  simp [edgesInside]

@[simp] theorem mem_boundaryOn {A : Finset E} {X : Finset V} {e : E} :
    e ∈ G.boundaryOn A X ↔ e ∈ A ∧ ((G.vertex e false ∈ X) ≠ (G.vertex e true ∈ X)) := by
  classical
  simp [boundaryOn]

/-- Connectivity of the subgraph on `X` using the selected concrete edges. -/
def ConnectedOn (A : Finset E) (X : Finset V) : Prop :=
  ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)).Connected

/-- Being positive after switching, stated in terms of the signed edge ends. -/
def compatible (s : V → ℤ) (e : E) : Prop :=
  s (G.vertex e false) * G.sign e false + s (G.vertex e true) * G.sign e true = 0

def BalancedOn (A : Finset E) : Prop :=
  ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧ ∀ e ∈ A, G.compatible s e

omit [DecidableEq V] in
theorem compatible_iff_switchBy_positive (s : V → ℤ)
    (hs : ∀ v, s v = 1 ∨ s v = -1) (e : E) :
    G.compatible s e ↔ ¬ (G.switchBy s).negative e := by
  unfold compatible negative
  rw [← G.sign_switchBy s hs, ← G.sign_switchBy s hs]
  cases h₀ : (G.switchBy s).outward e false <;>
    cases h₁ : (G.switchBy s).outward e true <;> simp [sign, h₀, h₁]

/-- Count of compatible interior edges, including compatible chords. -/
noncomputable def compatibleInside (A : Finset E) (X : Finset V) (s : V → ℤ) : Finset E := by
  classical
  exact (G.edgesInside A X).filter (G.compatible s)

/-- Incompatible chords, for a compatible subgraph on `X` with switch `s`.
Any incompatible interior edge is absent from that subgraph. -/
noncomputable def incompatibleInside (A : Finset E) (X : Finset V) (s : V → ℤ) : Finset E := by
  classical
  exact (G.edgesInside A X).filter (fun e => ¬ G.compatible s e)

theorem compatibleInside_mono {A B : Finset E} (h : B ⊆ A) (X : Finset V) (s : V → ℤ) :
    G.compatibleInside B X s ⊆ G.compatibleInside A X s := by
  classical
  unfold compatibleInside edgesInside
  exact Finset.filter_subset_filter _ (Finset.filter_subset_filter _ h)

theorem subgraphDegree_mono {A B : Finset E} (h : B ⊆ A) (v : V) :
    G.subgraphDegree B v ≤ G.subgraphDegree A v := by
  unfold subgraphDegree
  apply Finset.card_le_card
  simp only [Finset.product_eq_sprod]
  apply Finset.filter_subset_filter
  exact Finset.product_subset_product h (Finset.Subset.refl _)

/-- Concrete circuits use each edge once. This definition counts a loop as
one edge and two parallel edges as a two-edge circuit. -/
structure CircuitOn (C : Finset E) (X : Finset V) : Prop where
  nonempty : X.Nonempty
  inside : C ⊆ G.edgesInside C X
  connected : G.ConnectedOn C X
  degree : ∀ v ∈ X, G.subgraphDegree C v = 2

def CubicSupport (A : Finset E) : Prop :=
  ∀ v, G.subgraphDegree A v = 0 ∨ G.subgraphDegree A v = 3

/-- Restricted graph admissibility without changing the edge or vertex types. -/
def FlowAdmissibleOn [Fintype E] (A : Finset E) : Prop :=
  ∃ x : E → ℤ, G.IsFlow x ∧ ∀ e, (x e ≠ 0 ↔ e ∈ A)

/-- The degree on the full edge selection agrees with the graph degree. -/
theorem subgraphDegree_univ [Fintype E] (v : V) :
    G.subgraphDegree Finset.univ v = G.degree v := by
  unfold subgraphDegree degree
  rw [Finset.product_eq_sprod, Finset.univ_product_univ]

lemma subgraphDegree_pos_of_endpoint {A : Finset E} {e : E} (he : e ∈ A) (b : Bool) :
    0 < G.subgraphDegree A (G.vertex e b) := by
  unfold subgraphDegree
  rw [Finset.product_eq_sprod, Finset.card_pos]
  exact ⟨(e,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩, rfl⟩⟩

/-- If a subgraph has the same incidence count at a vertex, it contains
all ambient selected edges touching that vertex. -/
lemma endpoint_mem_of_same_subgraphDegree {A B : Finset E} (h : B ⊆ A)
    {e : E} (he : e ∈ A) (b : Bool)
    (hd : G.subgraphDegree B (G.vertex e b) = G.subgraphDegree A (G.vertex e b)) : e ∈ B := by
  let inc (C : Finset E) := (C.product (Finset.univ : Finset Bool)).filter
    (fun a => G.atVertex a = G.vertex e b)
  have hsub : inc B ⊆ inc A := by
    unfold inc
    simp only [Finset.product_eq_sprod]
    apply Finset.filter_subset_filter
    exact Finset.product_subset_product h (Finset.Subset.refl _)
  have heq : inc B = inc A := Finset.eq_of_subset_of_card_le hsub (Nat.le_of_eq hd.symm)
  have hb : (e,b) ∈ inc B := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩, rfl⟩
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1

/-- A cubic subgraph of a subcubic flow-admissible graph inherits the
original integral flow. In particular, (S2) is automatic in the cubic
counterexamples used for the reduction. -/
theorem flowAdmissibleOn_of_cubicSupport [Fintype E] {A B : Finset E}
    (hsub : B ⊆ A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hA : G.FlowAdmissibleOn A) (hB : G.CubicSupport B) : G.FlowAdmissibleOn B := by
  classical
  obtain ⟨x,hx,hxA⟩ := hA
  let y (e : E) : ℤ := if e ∈ B then x e else 0
  refine ⟨y, ?_, ?_⟩
  · intro v
    rcases hB v with hd | hd
    · rw [G.net_congr_at y (fun _ => 0) v]
      · simp [net,contrib]
      · intro e b he
        by_cases hy : e ∈ B
        · have hp := G.subgraphDegree_pos_of_endpoint hy b
          rw [he, hd] at hp
          omega
        · simp [y,hy]
    · rw [G.net_congr_at y x v]
      · exact hx v
      · intro e b he
        by_cases ha : e ∈ A
        · have hEq : G.subgraphDegree B v = G.subgraphDegree A v := by
            have hl := G.subgraphDegree_mono hsub v
            have hu := hD v
            omega
          have hb : e ∈ B := G.endpoint_mem_of_same_subgraphDegree hsub ha b (he ▸ hEq)
          simp [y,hb]
        · have hb : e ∉ B := fun hm => ha (hsub hm)
          have hz : x e = 0 := not_ne_iff.mp (mt (hxA e).mp ha)
          simp [y,hb,hz]
  · intro e
    by_cases he : e ∈ B
    · simp [y,he,(hxA e).mpr (hsub he)]
    · simp [y,he]

theorem cubic_graph_supports_admissible [Fintype E] (hc : G.Cubic) (ha : G.FlowAdmissible)
    (B : Finset E) (hB : G.CubicSupport B) : G.FlowAdmissibleOn B := by
  refine G.flowAdmissibleOn_of_cubicSupport (Finset.subset_univ _) ?_ ?_ hB
  · intro v
    rw [G.subgraphDegree_univ, hc v]
  · obtain ⟨x,hx,hn⟩ := ha
    exact ⟨x,hx,fun e => by simp [hn e]⟩

/-- Subcubic shrubbery. Field `density` is condition (S3) after counting
incidences on the vertex set. The equivalence with the stated version is
proved below. -/
structure ShrubberyOn [Fintype E] (A : Finset E) : Prop where
  subcubic : ∀ v, G.subgraphDegree A v ≤ 3
  cubic_admissible : ∀ B ⊆ A, G.CubicSupport B → G.FlowAdmissibleOn B
  density : ∀ (B : Finset E) (X : Finset V) (s : V → ℤ),
    B ⊆ G.edgesInside A X → G.ConnectedOn B X → 2 ≤ X.card →
    (∀ v, s v = 1 ∨ s v = -1) → (∀ e ∈ B, G.compatible s e) →
    2 * (G.compatibleInside A X s).card + 4 ≤ 3 * X.card
  no_balanced_four : ∀ (C : Finset E) (X : Finset V),
    C ⊆ A → G.CircuitOn C X → C.card = 4 → ¬ G.BalancedOn C

/-- Proposition 6.1. Cardinalizing (S3) by compatible interior edges
makes the edge-deletion step a monotonicity proof. -/
theorem ShrubberyOn.mono [Fintype E] {A B : Finset E}
    (hA : G.ShrubberyOn A) (hBA : B ⊆ A) : G.ShrubberyOn B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact (G.subgraphDegree_mono hBA v).trans (hA.subcubic v)
  · intro C hC hCub
    exact hA.cubic_admissible C (hC.trans hBA) hCub
  · intro C X s hC hConn hCard hSign hCompat
    have hC' : C ⊆ G.edgesInside A X :=
      hC.trans (Finset.filter_subset_filter _ hBA)
    have hBound := hA.density C X s hC' hConn hCard hSign hCompat
    have hCard' := Finset.card_le_card (G.compatibleInside_mono hBA X s)
    omega
  · intro C X hC hCircuit hFour
    exact hA.no_balanced_four C X (hC.trans hBA) hCircuit hFour

/-- Each inner edge contributes two incidences to a shore, and each
boundary edge contributes one. In particular, a loop is counted twice. -/
theorem sum_subgraphDegree_eq_inside_boundary (A : Finset E) (X : Finset V) :
    ∑ v ∈ X, G.subgraphDegree A v =
      2 * (G.edgesInside A X).card + (G.boundaryOn A X).card := by
  classical
  simp only [subgraphDegree, Finset.card_filter]
  rw [Finset.sum_comm]
  have h (v : V) : (∑ w ∈ X, if v = w then (1 : ℕ) else 0) = if v ∈ X then 1 else 0 :=
    Finset.sum_ite_eq X v (fun _ => 1)
  simp_rw [h]
  rw [Finset.product_eq_sprod, Finset.sum_product]
  simp only [Fintype.sum_bool]
  simp only [edgesInside, boundaryOn, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hf : G.vertex e false ∈ X <;> by_cases ht : G.vertex e true ∈ X <;>
    simp [atVertex, hf, ht]

theorem compatibleInside_card_add_incompatibleInside (A : Finset E) (X : Finset V) (s : V → ℤ) :
    (G.compatibleInside A X s).card + (G.incompatibleInside A X s).card = (G.edgesInside A X).card := by
  classical
  unfold compatibleInside incompatibleInside
  exact Finset.card_filter_add_card_filter_not (G.compatible s)

/-- Exact equivalence between (S3)'s boundary/deficit/chord count and the
monotone compatible-edge density inequality used in `ShrubberyOn`. -/
theorem shrubbery_density_iff (A : Finset E) (X : Finset V) (s : V → ℤ)
    (hdeg : ∀ v ∈ X, G.subgraphDegree A v ≤ 3) :
    (2 * (G.compatibleInside A X s).card + 4 ≤ 3 * X.card) ↔
      4 ≤ (G.boundaryOn A X).card + (∑ v ∈ X, (3 - G.subgraphDegree A v)) +
        2 * (G.incompatibleInside A X s).card := by
  have h₁ := G.sum_subgraphDegree_eq_inside_boundary A X
  have h₂ := G.compatibleInside_card_add_incompatibleInside A X s
  have h₃ : (∑ v ∈ X, (3 - G.subgraphDegree A v)) +
      ∑ v ∈ X, G.subgraphDegree A v = 3 * X.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ X, 3 := Finset.sum_congr rfl (fun v hv => Nat.sub_add_cancel (hdeg v hv))
      _ = _ := by simp [Nat.mul_comm]
  omega

end Flow8.SignedGraph

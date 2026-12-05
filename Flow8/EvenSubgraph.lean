import Flow8.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace Flow8.SignedGraph


variable {V E : Type*} [DecidableEq V] (G : SignedGraph V E)

/-- The degree in the edge-induced subgraph, counting both ends of loops. -/
def subgraphDegree (A : Finset E) (v : V) : ℕ :=
  ((A.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v)).card

lemma subgraphDegree_union [DecidableEq E] {A B : Finset E} (hd : Disjoint A B) (v : V) :
    G.subgraphDegree (A ∪ B) v = G.subgraphDegree A v + G.subgraphDegree B v := by
  unfold subgraphDegree
  rw [Finset.product_eq_sprod, Finset.union_product, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl hd)))]
  rfl

/-- A maximum even edge set leaves no nonempty even edge set in its complement.
The statement uses incidences rather than a simple graph so in particular the
complement cannot contain a loop or a parallel pair. -/
theorem exists_even_subgraph_no_even_complement [Fintype E] :
    ∃ A : Finset E, (∀ v, Even (G.subgraphDegree A v)) ∧
      ∀ B : Finset E, B.Nonempty → Disjoint A B → ¬ ∀ v, Even (G.subgraphDegree B v) := by
  classical
  let S := (Finset.univ : Finset E).powerset.filter
    (fun A => ∀ v, Even (G.subgraphDegree A v))
  have hS (A : Finset E) : A ∈ S ↔ ∀ v, Even (G.subgraphDegree A v) := by
    simp [S]
  have hne : S.Nonempty := by
    refine ⟨∅, (hS ∅).mpr ?_⟩
    intro v
    simp [subgraphDegree]
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S Finset.card hne
  have hEven := (hS A).mp hA
  refine ⟨A, hEven, ?_⟩
  intro B hB hd hBEven
  have hAB : A ∪ B ∈ S := by
    apply (hS _).mpr
    intro v
    rw [G.subgraphDegree_union hd v]
    exact (hEven v).add (hBEven v)
  have hle := hmax (A ∪ B) hAB
  rw [Finset.card_union_of_disjoint hd] at hle
  have hpos := Finset.card_pos.mpr hB
  omega

lemma subgraphDegree_singleton [DecidableEq E] (e : E) (v : V) :
    G.subgraphDegree {e} v =
      (if G.vertex e false = v then 1 else 0) + (if G.vertex e true = v then 1 else 0) := by
  unfold subgraphDegree
  erw [Finset.card_filter]
  rw [Finset.product_eq_sprod,Finset.sum_product,Finset.sum_singleton,Fintype.sum_bool]
  by_cases hf : G.vertex e false = v <;> by_cases ht : G.vertex e true = v <;>
    simp [atVertex,hf,ht]

lemma loop_yields_even [DecidableEq E] (e : E) (h : G.vertex e false = G.vertex e true) :
    ∀ v, Even (G.subgraphDegree {e} v) := by
  intro v
  rw [G.subgraphDegree_singleton, h]
  exact ⟨_, rfl⟩

lemma parallel_yields_even [DecidableEq E] {e f : E} (hne : e ≠ f)
    (h : s(G.vertex e false, G.vertex e true) = s(G.vertex f false, G.vertex f true)) :
    ∀ v, Even (G.subgraphDegree {e, f} v) := by
  intro v
  have hd : Disjoint ({e} : Finset E) {f} := by simpa
  change Even (G.subgraphDegree ({e} ∪ {f}) v)
  rw [G.subgraphDegree_union hd, G.subgraphDegree_singleton, G.subgraphDegree_singleton]
  have hsame :
      (if G.vertex e false = v then 1 else 0 : ℕ) + (if G.vertex e true = v then 1 else 0) =
      (if G.vertex f false = v then 1 else 0 : ℕ) + (if G.vertex f true = v then 1 else 0) := by
    rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [h₀, h₁]
    · rw [h₀, h₁, add_comm]
  rw [hsame]
  exact ⟨_, rfl⟩

theorem loopless_simple_complement_of_no_even [DecidableEq E] {A : Finset E}
    (hmax : ∀ B : Finset E, B.Nonempty → Disjoint A B →
      ¬ ∀ v, Even (G.subgraphDegree B v)) :
    (∀ e ∉ A, G.vertex e false ≠ G.vertex e true) ∧
      Set.InjOn (fun e => s(G.vertex e false, G.vertex e true)) {e | e ∉ A} := by
  refine ⟨?_, ?_⟩
  · intro e he heloop
    apply hmax {e} (by simp) (by simpa [Finset.disjoint_singleton_right] using he)
    exact G.loop_yields_even e heloop
  · intro e he f hf hends
    by_contra hne
    apply hmax {e, f} (by simp) ?_ (G.parallel_yields_even hne hends)
    exact Finset.disjoint_left.mpr (by
      intro i hi hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact he hi
      · rcases Finset.mem_singleton.mp hm with rfl
        exact hf hi)

/-- The complement of a maximum even edge set has neither loops nor parallel edges. -/
theorem exists_even_subgraph_loopless_simple_complement [Fintype E] :
    ∃ A : Finset E, (∀ v, Even (G.subgraphDegree A v)) ∧
      (∀ e ∉ A, G.vertex e false ≠ G.vertex e true) ∧
      Set.InjOn (fun e => s(G.vertex e false, G.vertex e true)) {e | e ∉ A} := by
  classical
  obtain ⟨A, hA, hmax⟩ := G.exists_even_subgraph_no_even_complement
  exact ⟨A, hA, G.loopless_simple_complement_of_no_even hmax⟩

end Flow8.SignedGraph

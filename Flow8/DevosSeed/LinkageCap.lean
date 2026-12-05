import Flow8.DevosSeed.LinkageK23Base
import Flow8.DevosSeed.BalancedShoreCounts

/-! Cap a shore by replacing its exterior with a single new vertex.
Concrete edge identities are retained, so a two-edge cut becomes the
two distinct incident edges at the cap. -/
namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage
open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every vertex beyond the chosen shore is identified with the cap. -/
def capVertex (S : Finset V) (v : V) : Option V :=
  if v ∈ S then some v else none

@[simp] theorem capVertex_eq_none {S : Finset V} {v : V} :
    capVertex S v = none ↔ v ∉ S := by
  by_cases h : v ∈ S <;> simp [capVertex,h]

@[simp] theorem capVertex_eq_some {S : Finset V} {u v : V} :
    capVertex S u = some v ↔ u = v ∧ u ∈ S := by
  by_cases h : u ∈ S <;> simp [capVertex,h]

def capVertices (S : Finset V) : Finset (Option V) :=
  insert none (S.map Function.Embedding.some)

@[simp] theorem none_mem_capVertices (S : Finset V) : none ∈ capVertices S := by
  simp [capVertices]

@[simp] theorem some_mem_capVertices {S : Finset V} {v : V} :
    some v ∈ capVertices S ↔ v ∈ S := by
  simp [capVertices,Function.Embedding.some]

theorem capVertex_mem_capVertices (S : Finset V) (v : V) : capVertex S v ∈ capVertices S := by
  by_cases h : v ∈ S <;> simp [capVertex,h]

theorem card_capVertices (S : Finset V) : (capVertices S).card = S.card + 1 := by
  have h : (none : Option V) ∉ S.map Function.Embedding.some := by
    simp [Function.Embedding.some]
  simp [capVertices, Finset.card_insert_of_notMem h]

variable (G : SignedGraph V E)

/-- The graph has the same edge IDs and same endpoint orientations. -/
def capGraph (S : Finset V) : SignedGraph (Option V) E where
  vertex e b := capVertex S (G.vertex e b)
  outward e b := G.outward e b

@[simp] theorem vertex_capGraph (S : Finset V) (e : E) (b : Bool) :
    (G.capGraph S).vertex e b = capVertex S (G.vertex e b) := rfl

def capSupport (A : Finset E) (S : Finset V) : Finset E :=
  A.filter (fun e => G.vertex e false ∈ S ∨ G.vertex e true ∈ S)

@[simp] theorem mem_capSupport {A : Finset E} {S : Finset V} {e : E} :
    e ∈ G.capSupport A S ↔ e ∈ A ∧ (G.vertex e false ∈ S ∨ G.vertex e true ∈ S) := by
  simp [capSupport]

theorem capSupport_subset (A : Finset E) (S : Finset V) : G.capSupport A S ⊆ A :=
  Finset.filter_subset _ _

theorem capGraph_support_ends (S : Finset V) (e : E) (b : Bool) :
    (G.capGraph S).vertex e b ∈ capVertices S :=
  capVertex_mem_capVertices S (G.vertex e b)

theorem capGraph_loopless {A : Finset E} (S : Finset V)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    ∀ e ∈ G.capSupport A S, (G.capGraph S).vertex e false ≠ (G.capGraph S).vertex e true := by
  intro e he
  obtain ⟨heA,hSide⟩ := G.mem_capSupport.mp he
  change capVertex S (G.vertex e false) ≠ capVertex S (G.vertex e true)
  intro h
  by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S <;>
    simp [capVertex,h₀,h₁] at h hSide
  exact hLoop e heA h

/-- Every kept original vertex has exactly its old incidence degree. -/
theorem subgraphDegree_capGraph_some (A : Finset E) (S : Finset V) (v : V)
    (hv : v ∈ S) :
    (G.capGraph S).subgraphDegree (G.capSupport A S) (some v) = G.subgraphDegree A v := by
  classical
  unfold subgraphDegree
  congr 1
  ext ⟨e,b⟩
  simp only [Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,
    Finset.mem_univ,and_true,G.mem_capSupport]
  change (e ∈ A ∧ (G.vertex e false ∈ S ∨ G.vertex e true ∈ S)) ∧
    capVertex S (G.vertex e b) = some v ↔ e ∈ A ∧ G.vertex e b = v
  rw [capVertex_eq_some]
  constructor
  · exact fun h => ⟨h.1.1,h.2.1⟩
  · rintro ⟨ha,rfl⟩
    refine ⟨⟨ha,?_⟩,rfl,hv⟩
    cases b
    · exact Or.inl hv
    · exact Or.inr hv

theorem subgraphDegree_capGraph_some_not_mem (A : Finset E) (S : Finset V) (v : V)
    (hv : v ∉ S) :
    (G.capGraph S).subgraphDegree (G.capSupport A S) (some v) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro ⟨e,b⟩ _ he
  change capVertex S (G.vertex e b) = some v at he
  obtain ⟨hEq,h⟩ := capVertex_eq_some.mp he
  exact hv (hEq ▸ h)

/-- Each crossing edge gives exactly one incidence at the cap. -/
theorem subgraphDegree_capGraph_none (A : Finset E) (S : Finset V) :
    (G.capGraph S).subgraphDegree (G.capSupport A S) none = (G.boundaryOn A S).card := by
  classical
  unfold subgraphDegree
  apply Finset.card_bij (fun (p : Incidence E) _ => p.1)
  · rintro ⟨e,b⟩ he
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp he
    obtain ⟨heA,hSide⟩ := G.mem_capSupport.mp (Finset.mem_product.mp hm).1
    have hOut : G.vertex e b ∉ S := capVertex_eq_none.mp he
    apply G.mem_boundaryOn.mpr
    refine ⟨heA,?_⟩
    cases b
    · exact fun h => hOut (h.symm ▸ hSide.resolve_left hOut)
    · exact fun h => hOut (h ▸ hSide.resolve_right hOut)
  · rintro ⟨e,b⟩ he ⟨f,c⟩ hf rfl
    have hb : G.vertex e b ∉ S := capVertex_eq_none.mp ((Finset.mem_filter.mp he).2)
    have hc : G.vertex e c ∉ S := capVertex_eq_none.mp ((Finset.mem_filter.mp hf).2)
    have hh := (G.mem_capSupport.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1).2
    cases b <;> cases c
    · rfl
    · exact (hh.elim hb hc).elim
    · exact (hh.elim hc hb).elim
    · rfl
  · intro e he
    obtain ⟨heA,hc⟩ := G.mem_boundaryOn.mp he
    by_cases h₀ : G.vertex e false ∈ S
    · have h₁ : G.vertex e true ∉ S := fun h =>
        hc (propext ⟨fun _ => h,fun _ => h₀⟩)
      exact ⟨(e,true),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨G.mem_capSupport.mpr ⟨heA,Or.inl h₀⟩,Finset.mem_univ _⟩,capVertex_eq_none.mpr h₁⟩,rfl⟩
    · have h₁ : G.vertex e true ∈ S := by
        by_contra h
        exact hc (propext ⟨fun hs => (h₀ hs).elim,fun hs => (h hs).elim⟩)
      exact ⟨(e,false),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨G.mem_capSupport.mpr ⟨heA,Or.inr h₁⟩,Finset.mem_univ _⟩,capVertex_eq_none.mpr h₀⟩,rfl⟩

theorem capGraph_subcubic {A : Finset E} {S : Finset V}
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) (hCut : (G.boundaryOn A S).card ≤ 3) :
    ∀ v, (G.capGraph S).subgraphDegree (G.capSupport A S) v ≤ 3 := by
  rintro (v | v)
  · rwa [G.subgraphDegree_capGraph_none]
  · by_cases hv : v ∈ S
    · exact (G.subgraphDegree_capGraph_some A S v hv).trans_le (hDeg v)
    · simp [G.subgraphDegree_capGraph_some_not_mem A S v hv]

/-- The cut on the cap lifts exactly to its inverse image, retaining all
edge IDs on the boundary. The parent edges must be supported on W. -/
def capPullback (W S : Finset V) (X : Finset (Option V)) : Finset V :=
  W.filter (fun v => capVertex S v ∈ X)

@[simp] theorem mem_capPullback {W S : Finset V} {X : Finset (Option V)} {v : V} :
    v ∈ capPullback W S X ↔ v ∈ W ∧ capVertex S v ∈ X := by
  simp [capPullback]

theorem capGraph_boundaryOn (A : Finset E) (W S : Finset V)
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W) (X : Finset (Option V)) :
    (G.capGraph S).boundaryOn (G.capSupport A S) X = G.boundaryOn A (capPullback W S X) := by
  classical
  ext e
  simp only [mem_boundaryOn,G.mem_capSupport,vertex_capGraph,mem_capPullback]
  by_cases he : e ∈ A
  · simp only [he,hEnds e he false,hEnds e he true,true_and]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      by_contra! hBoth
      rw [capVertex_eq_none.mpr hBoth.1,capVertex_eq_none.mpr hBoth.2] at h
      exact h rfl
  · simp [he]

theorem capVertex_onto_capVertices {W S : Finset V} (hS : S ⊂ W)
    (v : Option V) (hv : v ∈ capVertices S) : ∃ w ∈ W, capVertex S w = v := by
  cases v with
  | none =>
    obtain ⟨w,hW,hNot⟩ := (Finset.ssubset_iff_of_subset hS.le).mp hS
    exact ⟨w,hW,capVertex_eq_none.mpr hNot⟩
  | some v =>
    have h : v ∈ S := some_mem_capVertices.mp hv
    exact ⟨v,hS.le h,capVertex_eq_some.mpr ⟨rfl,h⟩⟩

theorem capGraph_cut_ge_two {A : Finset E} {W S : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W) (hS : S ⊂ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card) :
    ∀ X ⊂ capVertices S, X.Nonempty →
      2 ≤ ((G.capGraph S).boundaryOn (G.capSupport A S) X).card := by
  intro X hX hXn
  rw [G.capGraph_boundaryOn A W S hEnds]
  have hSub : capPullback W S X ⊆ W := Finset.filter_subset _ _
  have hlt : capPullback W S X ⊂ W := by
    obtain ⟨v,hv,hNot⟩ := (Finset.ssubset_iff_of_subset hX.le).mp hX
    obtain ⟨w,hw,hv'⟩ := capVertex_onto_capVertices hS v hv
    exact (Finset.ssubset_iff_of_subset hSub).mpr
      ⟨w,hw,fun hh => hNot (hv' ▸ (mem_capPullback.mp hh).2)⟩
  obtain ⟨v,hv⟩ := hXn
  obtain ⟨w,hw,heq⟩ := capVertex_onto_capVertices hS v (hX.le hv)
  exact hCut _ hlt ⟨w,mem_capPullback.mpr ⟨hw,heq.symm ▸ hv⟩⟩

/-- A non-adjacent pair of cap-equal vertices contributes a zero step;
every other original edge survives. Thus reachability projects. -/
theorem capGraph_reachable {A : Finset E} (S : Finset V) {u v : V}
    (p : (G.underlyingOn (↑A : Set E)).Reachable u v) :
    ((G.capGraph S).underlyingOn (↑(G.capSupport A S) : Set E)).Reachable
      (capVertex S u) (capVertex S v) := by
  obtain ⟨p⟩ := p
  induction p with
  | nil => exact .refl _
  | cons h p ih =>
    apply SimpleGraph.Reachable.trans _ ih
    obtain ⟨_,e,he,b,hu,hv⟩ := h
    rw [← hu,← hv]
    by_cases heq : capVertex S (G.vertex e b) = capVertex S (G.vertex e (!b))
    · exact heq ▸ SimpleGraph.Reachable.rfl
    · have hSide : G.vertex e false ∈ S ∨ G.vertex e true ∈ S := by
        by_contra! hn
        have hf := capVertex_eq_none.mpr hn.1
        have ht := capVertex_eq_none.mpr hn.2
        cases b
        · exact heq (hf.trans ht.symm)
        · exact heq (ht.trans hf.symm)
      exact (show ((G.capGraph S).underlyingOn (↑(G.capSupport A S) : Set E)).Adj _ _ from
        ⟨heq,e,G.mem_capSupport.mpr ⟨he,hSide⟩,b,rfl,rfl⟩).reachable

/-- A cap layout lifts by putting every vertex in the removed shore into
the box occupied by the cap. A removed edge never gives a crossing. -/
def K23LayoutOn.pullback_cap {A : Finset E} {S : Finset V} {t : Fin 3 → V}
    (P : (G.capGraph S).K23LayoutOn (G.capSupport A S) (capVertex S ∘ t)) :
    G.K23LayoutOn A t where
  box := P.box ∘ capVertex S
  terminal := P.terminal
  noOther := fun e he hne => P.noOther e (G.mem_capSupport.mpr ⟨he,by
    by_contra! h
    apply hne
    change P.box (capVertex S (G.vertex e false)) = P.box (capVertex S (G.vertex e true))
    rw [capVertex_eq_none.mpr h.1,capVertex_eq_none.mpr h.2]⟩) hne
  unique := by
    intro i j
    obtain ⟨e,he,hUniq⟩ := P.unique i j
    refine ⟨e,⟨G.capSupport_subset A S he.1,he.2⟩,?_⟩
    rintro d ⟨hA,hL⟩
    refine hUniq d ⟨G.mem_capSupport.mpr ⟨hA,?_⟩,hL⟩
    by_contra! h
    have hne := boxLink_ne hL
    change P.box (capVertex S (G.vertex d false)) ≠ P.box (capVertex S (G.vertex d true)) at hne
    rw [capVertex_eq_none.mpr h.1,capVertex_eq_none.mpr h.2] at hne
    exact hne rfl

end Flow8.SignedGraph

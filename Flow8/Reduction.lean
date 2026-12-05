import Flow8.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.EquivFin

/-! Restriction to connected components and harmless relabeling of the signed
multigraph. These lemmas preserve both instances of any loop and do not
identify parallel edges. -/

namespace Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

def reindex {W F : Type*} (v : V ≃ W) (e : E ≃ F) : SignedGraph W F where
  vertex a b := v (G.vertex (e.symm a) b)
  outward a b := G.outward (e.symm a) b

section Reindex

variable [Fintype E] [DecidableEq V]
variable {W F : Type*} [Fintype F] [DecidableEq W]

theorem net_reindex (v : V ≃ W) (e : E ≃ F) (x : E → Int) (u : V) :
    (G.reindex v e).net (x ∘ e.symm) (v u) = G.net x u := by
  symm
  unfold net
  apply Fintype.sum_equiv e
  intro a
  simp [reindex, contrib, sign]

theorem existsFlow_reindex_iff (v : V ≃ W) (e : E ≃ F) (P : Int → Prop) :
    (∃ x, (G.reindex v e).IsFlow x ∧ ∀ a, P (x a)) ↔
      (∃ x, G.IsFlow x ∧ ∀ a, P (x a)) := by
  constructor
  · rintro ⟨y, hflow, hy⟩
    have heq : (y ∘ e) ∘ e.symm = y := by
      funext a
      simp [Function.comp_def]
    refine ⟨y ∘ e, ?_, fun a => hy (e a)⟩
    intro u
    rw [← G.net_reindex v e (y ∘ e), heq]
    exact hflow (v u)
  · rintro ⟨x, hflow, hx⟩
    refine ⟨x ∘ e.symm, ?_, fun a => hx (e.symm a)⟩
    intro u
    obtain ⟨t, rfl⟩ := v.surjective u
    rw [G.net_reindex]
    exact hflow t

theorem hasFlow_reindex_iff (v : V ≃ W) (e : E ≃ F) (n : Nat) :
    (G.reindex v e).HasFlow n ↔ G.HasFlow n :=
  G.existsFlow_reindex_iff v e (InRange n)

theorem flowAdmissible_reindex_iff (v : V ≃ W) (e : E ≃ F) :
    (G.reindex v e).FlowAdmissible ↔ G.FlowAdmissible :=
  G.existsFlow_reindex_iff v e (· ≠ 0)

theorem degree_reindex (v : V ≃ W) (e : E ≃ F) (u : V) :
    (G.reindex v e).degree (v u) = G.degree u := by
  classical
  let ϕ : Incidence E ≃ Incidence F := Equiv.prodCongr e (Equiv.refl Bool)
  have heq :
      (Finset.univ.filter fun a : Incidence E => G.atVertex a = u).map ϕ.toEmbedding =
      Finset.univ.filter fun a : Incidence F => (G.reindex v e).atVertex a = v u := by
    ext b
    obtain ⟨a, rfl⟩ := ϕ.surjective b
    have hm : ϕ a ∈ (Finset.univ.filter fun z : Incidence E => G.atVertex z = u).map ϕ.toEmbedding ↔
        a ∈ (Finset.univ.filter fun z : Incidence E => G.atVertex z = u) :=
      Finset.mem_map' ϕ.toEmbedding
    rw [hm]
    have hVertex : (G.reindex v e).atVertex (ϕ a) = v (G.atVertex a) := by
      rcases a with ⟨a,h⟩
      simp [ϕ,atVertex,reindex]
    constructor
    · intro ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVertex.trans (congrArg v (Finset.mem_filter.mp ha).2)⟩
    · intro ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.injective (hVertex.symm.trans (Finset.mem_filter.mp ha).2)⟩
  unfold degree
  rw [← heq, Finset.card_map]

theorem cubic_reindex_iff (v : V ≃ W) (e : E ≃ F) :
    (G.reindex v e).Cubic ↔ G.Cubic := by
  constructor
  · intro h u
    exact (G.degree_reindex v e u).symm.trans (h (v u))
  · intro h u
    obtain ⟨t, rfl⟩ := v.surjective u
    exact (G.degree_reindex v e t).trans (h t)

end Reindex

section Components

/-- Edge ends belong to the same underlying connected component. This includes
loops, which need not be present as edges of the underlying simple graph. -/
theorem endpoint_components (e : E) :
    G.underlying.connectedComponentMk (G.vertex e false) =
      G.underlying.connectedComponentMk (G.vertex e true) := by
  by_cases h : G.vertex e false = G.vertex e true
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.sound
      (show G.underlying.Adj (G.vertex e false) (G.vertex e true) from
        ⟨h, e, false, rfl, rfl⟩).reachable

theorem endpoint_mem_iff (C : G.underlying.ConnectedComponent) (e : E) (b : Bool) :
    G.vertex e b ∈ C ↔ G.vertex e false ∈ C := by
  cases b
  · rfl
  · change G.underlying.connectedComponentMk (G.vertex e true) = C ↔
        G.underlying.connectedComponentMk (G.vertex e false) = C
    rw [G.endpoint_components e]

/-- Original edges of a given connected component. -/
abbrev ComponentEdges (C : G.underlying.ConnectedComponent) :=
  {e : E // G.vertex e false ∈ C}

noncomputable instance componentEdgesFintype [Fintype E] (C : G.underlying.ConnectedComponent) :
    Fintype (G.ComponentEdges C) := Fintype.ofFinite _

/-- Restrict the vertex and edge types to a connected component. -/
def componentGraph (C : G.underlying.ConnectedComponent) :
    SignedGraph ↥C (G.ComponentEdges C) where
  vertex e b := ⟨G.vertex e.val b, (G.endpoint_mem_iff C e.val b).mpr e.property⟩
  outward e b := G.outward e.val b

theorem underlying_componentGraph (C : G.underlying.ConnectedComponent) :
    (G.componentGraph C).underlying = C.toSimpleGraph := by
  ext u v
  constructor
  · rintro ⟨hne, e, b, hu, hv⟩
    exact ⟨fun he => hne (Subtype.ext he), e.val, b,
      congrArg Subtype.val hu, congrArg Subtype.val hv⟩
  · rintro ⟨hne, e, b, hu, hv⟩
    have he : G.vertex e false ∈ C :=
      (G.endpoint_mem_iff C e b).mp (hu.symm ▸ u.property)
    exact ⟨fun h => hne (congrArg Subtype.val h), ⟨e, he⟩, b, Subtype.ext hu, Subtype.ext hv⟩

theorem componentGraph_connected (C : G.underlying.ConnectedComponent) :
    (G.componentGraph C).underlying.Connected := by
  rw [G.underlying_componentGraph]
  exact C.connected_toSimpleGraph

variable [Fintype E] [DecidableEq V]

theorem net_componentGraph (C : G.underlying.ConnectedComponent) (x : E → Int) (u : ↥C) :
    (G.componentGraph C).net (fun e => x e.val) u = G.net x u.val := by
  classical
  let term (e : E) : Int :=
    (if G.vertex e false = u.val then G.contrib x e false else 0) +
    (if G.vertex e true = u.val then G.contrib x e true else 0)
  calc
    _ = ∑ e : G.ComponentEdges C, term e.val := by
      unfold net
      apply Finset.sum_congr rfl
      intro e _
      cases h₀ : G.outward e.val false <;> cases h₁ : G.outward e.val true <;>
        simp [term, componentGraph, contrib, sign, Subtype.ext_iff, h₀,h₁]
    _ = ∑ e ∈ Finset.univ.filter (fun e : E => G.vertex e false ∈ C), term e := by
      symm
      exact Finset.sum_subtype _ (fun e => by simp) term
    _ = G.net x u.val := by
      apply Finset.sum_filter_of_ne
      intro e _ hne
      by_contra h
      have hn₀ : G.vertex e false ≠ u.val := fun he => h (he.symm ▸ u.property)
      have hn₁ : G.vertex e true ≠ u.val := fun he =>
        h ((G.endpoint_mem_iff C e true).mp (he.symm ▸ u.property))
      exact hne (by simp [term, hn₀, hn₁])

theorem degree_componentGraph (C : G.underlying.ConnectedComponent) (u : ↥C) :
    (G.componentGraph C).degree u = G.degree u.val := by
  classical
  let inc : Incidence (G.ComponentEdges C) ↪ Incidence E :=
    ⟨fun a => (a.1.val, a.2), fun a b h => Prod.ext
      (Subtype.ext (congrArg (fun p : Incidence E => p.1) h))
      (congrArg (fun p : Incidence E => p.2) h)⟩
  have heq :
      (Finset.univ.filter fun a : Incidence (G.ComponentEdges C) =>
          (G.componentGraph C).atVertex a = u).map inc =
      Finset.univ.filter fun a : Incidence E => G.atVertex a = u.val := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact congrArg Subtype.val hb
    · intro ha
      change G.vertex a.1 a.2 = u.val at ha
      have hmem : G.vertex a.1 a.2 ∈ C := ha.symm ▸ u.property
      have he := (G.endpoint_mem_iff C a.1 a.2).mp hmem
      exact ⟨(⟨a.1, he⟩, a.2), Subtype.ext ha, rfl⟩
  unfold degree
  rw [← heq, Finset.card_map]

theorem cubic_componentGraph (h : G.Cubic) (C : G.underlying.ConnectedComponent) :
    (G.componentGraph C).Cubic :=
  fun u => (G.degree_componentGraph C u).trans (h u.val)

theorem existsFlow_iff_components (P : Int → Prop) :
    (∃ x, G.IsFlow x ∧ ∀ a, P (x a)) ↔
      ∀ C : G.underlying.ConnectedComponent,
        ∃ x, (G.componentGraph C).IsFlow x ∧ ∀ a, P (x a) := by
  classical
  constructor
  · rintro ⟨x, hflow, hx⟩ C
    refine ⟨fun e => x e.val, ?_, fun a => hx a.val⟩
    intro u
    rw [G.net_componentGraph]
    exact hflow u.val
  · intro h
    choose x hflow hx using h
    let pc (e : E) := G.underlying.connectedComponentMk (G.vertex e false)
    let f (e : E) := x (pc e) ⟨e, rfl⟩
    refine ⟨f, ?_, fun e => hx (pc e) ⟨e, rfl⟩⟩
    intro v
    let C := G.underlying.connectedComponentMk v
    let u : ↥C := ⟨v, rfl⟩
    have heq : (fun e : G.ComponentEdges C => f e.val) = x C := by
      funext e
      have hc : pc e.val = C := e.property
      obtain ⟨a, ha⟩ := e
      exact (show ∀ (D : G.underlying.ConnectedComponent) (hd : pc a = D),
          f a = x D ⟨a, hd⟩ by intro D hd; cases hd; rfl) C hc
    change G.net f u.val = 0
    rw [← G.net_componentGraph C f u, heq]
    exact hflow C u

theorem hasFlow_iff_components (k : Nat) :
    G.HasFlow k ↔ ∀ C : G.underlying.ConnectedComponent, (G.componentGraph C).HasFlow k :=
  G.existsFlow_iff_components (InRange k)

theorem flowAdmissible_iff_components :
    G.FlowAdmissible ↔ ∀ C : G.underlying.ConnectedComponent,
      (G.componentGraph C).FlowAdmissible :=
  G.existsFlow_iff_components (· ≠ 0)

end Components

/-- Relabel both vertex and edge types by finite initial segments. -/
noncomputable def numbered [Fintype V] [Fintype E] :
    SignedGraph (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
  G.reindex (Fintype.equivFin V) (Fintype.equivFin E)

theorem hasFlow_numbered_iff [Fintype V] [Fintype E] [DecidableEq V] (k : Nat) :
    G.numbered.HasFlow k ↔ G.HasFlow k :=
  G.hasFlow_reindex_iff _ _ k

theorem flowAdmissible_numbered_iff [Fintype V] [Fintype E] [DecidableEq V] :
    G.numbered.FlowAdmissible ↔ G.FlowAdmissible :=
  G.flowAdmissible_reindex_iff _ _

theorem cubic_numbered_iff [Fintype V] [Fintype E] [DecidableEq V] :
    G.numbered.Cubic ↔ G.Cubic :=
  G.cubic_reindex_iff _ _

end Flow8.SignedGraph

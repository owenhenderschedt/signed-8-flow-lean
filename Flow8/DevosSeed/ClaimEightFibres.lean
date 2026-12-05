import Flow8.DevosSeed.SeriesQuotient
import Flow8.DevosSeed.BalancedShoreCounts

/-! The grades of a quotient vertex are counted on its original component.
This includes a possible loop in a one-edge series quotient. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

noncomputable def componentShore (B : Finset E) (W : Finset V)
    (c : G.supportComponent B) : Finset V := by
  classical
  exact W.filter (fun v => G.supportComponentOf B v = c)

@[simp] theorem mem_componentShore {B : Finset E} {W : Finset V}
    {c : G.supportComponent B} {v : V} :
    v ∈ G.componentShore B W c ↔ v ∈ W ∧ G.supportComponentOf B v = c := by
  classical
  simp [componentShore]

theorem mem_componentShore_of_edge {B : Finset E} {W : Finset V}
    (hW : ∀ e ∈ B, ∀ b, G.vertex e b ∈ W) {c : G.supportComponent B}
    {e : E} (he : e ∈ B) (b : Bool) :
    G.vertex e b ∈ G.componentShore B W c ↔
      G.vertex e (!b) ∈ G.componentShore B W c := by
  have heq : G.supportComponentOf B (G.vertex e b) = G.supportComponentOf B (G.vertex e (!b)) :=
    ConnectedComponent.sound (G.reachable_step_of_mem B e he b)
  simp only [G.mem_componentShore,hW e he b,hW e he (!b),true_and,heq]

theorem connectedOn_componentShore {B : Finset E} {W : Finset V}
    (hW : ∀ e ∈ B, ∀ b, G.vertex e b ∈ W) {c : G.supportComponent B}
    (hc : (G.componentShore B W c).Nonempty) :
    G.ConnectedOn (G.edgesInside B (G.componentShore B W c)) (G.componentShore B W c) := by
  classical
  let X := G.componentShore B W c
  obtain ⟨r,hr⟩ := hc
  letI : Nonempty (LeftShore X) := ⟨⟨r,hr⟩⟩
  refine ⟨fun u v => ?_⟩
  have hr := ConnectedComponent.exact
    ((G.mem_componentShore.mp u.property).2.trans (G.mem_componentShore.mp v.property).2.symm)
  obtain ⟨p⟩ := hr
  have restrict {a b : V} (p : (G.underlyingOn (↑B : Set E)).Walk a b)
      (ha : a ∈ X) (hb : b ∈ X) :
      ((G.underlyingOn (↑(G.edgesInside B X) : Set E)).induce (↑X : Set V)).Reachable
        ⟨a,ha⟩ ⟨b,hb⟩ := by
    induction p with
    | nil => exact .refl _
    | cons h p ih =>
      obtain ⟨hn,e,he,i,hei,hej⟩ := h
      have h₀ : G.vertex e i ∈ X := hei.symm ▸ ha
      have h₁ : G.vertex e (!i) ∈ X := (G.mem_componentShore_of_edge hW he i).mp h₀
      have hNew : e ∈ G.edgesInside B X := G.mem_edgesInside.mpr
        ⟨he, by cases i <;> first | exact ⟨h₀,h₁⟩ | exact ⟨h₁,h₀⟩⟩
      exact (show ((G.underlyingOn (↑(G.edgesInside B X) : Set E)).induce (↑X : Set V)).Adj
          ⟨_,ha⟩ ⟨_,hej ▸ h₁⟩ from ⟨hn,e,hNew,i,hei,hej⟩).reachable.trans (ih (hej ▸ h₁) hb)
  exact restrict p u.property v.property

theorem bridgelessOn_componentShore {B : Finset E} (hBr : G.BridgelessOn B)
    {W : Finset V} (hW : ∀ e ∈ B, ∀ b, G.vertex e b ∈ W)
    (c : G.supportComponent B) :
    G.BridgelessOn (G.edgesInside B (G.componentShore B W c)) := by
  classical
  intro e he
  obtain ⟨heB,he₀,he₁⟩ := G.mem_edgesInside.mp he
  let X := G.componentShore B W c
  let H := G.underlyingOn (↑(B.erase e) : Set E)
  let J := G.underlyingOn (↑((G.edgesInside B X).erase e) : Set E)
  obtain ⟨p⟩ := hBr e heB
  have restrict {a b : V} (p : H.Walk a b) (ha : a ∈ X) : J.Reachable a b := by
    induction p with
    | nil => exact .refl _
    | cons h p ih =>
      obtain ⟨hn,f,hf,i,hfi,hfj⟩ := h
      obtain ⟨hfe,hfB⟩ := Finset.mem_erase.mp hf
      have h₀ : G.vertex f i ∈ X := hfi.symm ▸ ha
      have h₁ : G.vertex f (!i) ∈ X := (G.mem_componentShore_of_edge hW hfB i).mp h₀
      have hNew : f ∈ (G.edgesInside B X).erase e := Finset.mem_erase.mpr
        ⟨hfe,G.mem_edgesInside.mpr ⟨hfB, by cases i <;> first | exact ⟨h₀,h₁⟩ | exact ⟨h₁,h₀⟩⟩⟩
      exact (show J.Adj _ _ from ⟨hn,f,hNew,i,hfi,hfj⟩).reachable.trans (ih (hfj ▸ h₁))
  exact restrict p he₀

theorem subgraphDegree_componentShore {B : Finset E} {W : Finset V}
    (hW : ∀ e ∈ B, ∀ b, G.vertex e b ∈ W) {c : G.supportComponent B}
    {v : V} (hv : v ∈ G.componentShore B W c) :
    G.subgraphDegree (G.edgesInside B (G.componentShore B W c)) v = G.subgraphDegree B v := by
  let X := G.componentShore B W c
  unfold subgraphDegree
  congr 1
  ext ⟨e,b⟩
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨he,hv⟩
    exact ⟨(G.mem_edgesInside.mp he).1,hv⟩
  · rintro ⟨he,h⟩
    change G.vertex e b = v at h
    have h₀ : G.vertex e b ∈ X := h.symm ▸ hv
    have h₁ : G.vertex e (!b) ∈ X := (G.mem_componentShore_of_edge hW he b).mp h₀
    exact ⟨G.mem_edgesInside.mpr ⟨he, by cases b <;> first | exact ⟨h₀,h₁⟩ | exact ⟨h₁,h₀⟩⟩,h⟩

theorem sum_subgraphDegree_componentShore (B F : Finset E) (W : Finset V)
    (hW : ∀ e ∈ F, ∀ b, G.vertex e b ∈ W) (c : G.supportComponent B) :
    ∑ v ∈ G.componentShore B W c, G.subgraphDegree F v =
      (G.supportQuotient B F).subgraphDegree Finset.univ c := by
  classical
  let X := G.componentShore B W c
  let Q := G.supportQuotient B F
  simp only [subgraphDegree, Finset.card_filter]
  rw [Finset.sum_comm]
  have h (v : V) : (∑ w ∈ X, if v = w then (1 : ℕ) else 0) = if v ∈ X then 1 else 0 :=
    Finset.sum_ite_eq X v (fun _ => 1)
  change (∑ a ∈ F.product Finset.univ, ∑ w ∈ X, if G.atVertex a = w then 1 else 0) = _
  simp_rw [h]
  simp only [Finset.product_eq_sprod,Finset.sum_product]
  rw [← Finset.sum_coe_sort F]
  apply Fintype.sum_congr
  intro e
  apply Fintype.sum_congr
  intro b
  change (if G.vertex e.val b ∈ X then (1 : ℕ) else 0) =
    if G.supportComponentOf B (G.vertex e.val b) = c then 1 else 0
  simp only [X,G.mem_componentShore,hW e.val e.property b,true_and]

end Flow8.SignedGraph

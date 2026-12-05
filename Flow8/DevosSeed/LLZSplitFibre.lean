import Flow8.DevosSeed.ClaimNineRim
import Flow8.DevosSeed.BalancedShoreCounts

/-! Uncontracting a bridge of a positive fibre splits one quotient vertex
and is combinatorially a subdivision of one of its retained edges. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Refinement of component labels when an internal edge is restored. -/
def forgetRestored (B : Finset E) (e : E) : G.supportComponent (B.erase e) → G.supportComponent B :=
  ConnectedComponent.map (Hom.ofLE (G.underlyingOn_mono_finite (Finset.erase_subset e B)))

@[simp] theorem forgetRestored_mk (B : Finset E) (e : E) (v : V) :
    G.forgetRestored B e (G.supportComponentOf (B.erase e) v) = G.supportComponentOf B v := rfl

theorem component_old_eq_iff_split {B : Finset E} {e : E} (he : e ∈ B) (x y : V) :
    let q := G.supportComponentOf (B.erase e)
    let a := q (G.vertex e false)
    let b := q (G.vertex e true)
    G.supportComponentOf B x = G.supportComponentOf B y ↔
      q x = q y ∨ (q x = a ∧ q y = b) ∨ (q x = b ∧ q y = a) := by
  classical
  let J := B.erase e
  let q := G.supportComponentOf J
  let a := q (G.vertex e false)
  let b := q (G.vertex e true)
  let R (u v : V) := q u = q v ∨ (q u = a ∧ q v = b) ∨ (q u = b ∧ q v = a)
  change G.supportComponentOf B x = G.supportComponentOf B y ↔ R x y
  have trans {u v w : V} (h₀ : R u v) (h₁ : R v w) : R u w := by
    obtain h₀ | ⟨h₀,h₁'⟩ | ⟨h₀,h₁'⟩ := h₀
    · rcases h₁ with h | ⟨h,h'⟩ | ⟨h,h'⟩
      · exact Or.inl (h₀.trans h)
      · exact Or.inr (Or.inl ⟨h₀.trans h,h'⟩)
      · exact Or.inr (Or.inr ⟨h₀.trans h,h'⟩)
    · rcases h₁ with h | ⟨h,h'⟩ | ⟨h,h'⟩
      · exact Or.inr (Or.inl ⟨h₀,h.symm.trans h₁'⟩)
      · exact Or.inr (Or.inl ⟨h₀,h'⟩)
      · exact Or.inl (h₀.trans h'.symm)
    · rcases h₁ with h | ⟨h,h'⟩ | ⟨h,h'⟩
      · exact Or.inr (Or.inr ⟨h₀,h.symm.trans h₁'⟩)
      · exact Or.inl (h₀.trans h'.symm)
      · exact Or.inr (Or.inr ⟨h₀,h'⟩)
  constructor
  · intro h
    obtain ⟨p⟩ := ConnectedComponent.exact h
    clear h
    induction p with
    | nil => exact Or.inl rfl
    | cons hAd _ ih =>
      apply trans _ ih
      obtain ⟨_,f,hf,c,h₀,h₁⟩ := hAd
      rw [← h₀,← h₁]
      by_cases hfe : f = e
      · subst f
        cases c
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inl (G.supportComponent_edge J f (Finset.mem_erase.mpr ⟨hfe,hf⟩) c)
  · intro h
    have pre {u v : V} (h : q u = q v) : G.supportComponentOf B u = G.supportComponentOf B v :=
      congrArg (G.forgetRestored B e) h
    rcases h with h | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact pre h
    · exact (pre hx).trans ((G.supportComponent_edge B e he false).trans (pre hy).symm)
    · exact (pre hx).trans ((G.supportComponent_edge B e he true).trans (pre hy).symm)

lemma old_fibre_at_bridge_split {B : Finset E} {e : E} (he : e ∈ B) (x : V) :
    G.supportComponentOf B x = G.supportComponentOf B (G.vertex e false) ↔
      G.supportComponentOf (B.erase e) x = G.supportComponentOf (B.erase e) (G.vertex e false) ∨
      G.supportComponentOf (B.erase e) x = G.supportComponentOf (B.erase e) (G.vertex e true) := by
  let q := G.supportComponentOf (B.erase e)
  have h := G.component_old_eq_iff_split he x (G.vertex e false)
  change _ ↔ q x = q (G.vertex e false) ∨ (q x = q (G.vertex e false) ∧ q (G.vertex e false) = q (G.vertex e true)) ∨
    (q x = q (G.vertex e true) ∧ q (G.vertex e false) = q (G.vertex e false)) at h
  rw [h]
  tauto

/-- Old retained incidences of a split fibre are partitioned between its
new ends, independently of their signs. -/
theorem split_quotient_ports_union {B F : Finset E} {e : E} (he : e ∈ B) :
    let J := B.erase e
    let a := G.supportComponentOf J (G.vertex e false)
    let b := G.supportComponentOf J (G.vertex e true)
    G.quotientPorts B F (G.supportComponentOf B (G.vertex e false)) =
      G.quotientPorts J F a ∪ G.quotientPorts J F b := by
  classical
  intro J a b
  ext d
  simp only [G.mem_quotientPorts,Finset.mem_union]
  rw [G.old_fibre_at_bridge_split he]
  tauto

lemma split_ports_disjoint {J F : Finset E} {a b : G.supportComponent J} (hab : a ≠ b) :
    Disjoint (G.quotientPorts J F a) (G.quotientPorts J F b) := by
  apply Finset.disjoint_left.mpr
  intro d ha hb
  exact hab ((G.mem_quotientPorts.mp ha).2.symm.trans (G.mem_quotientPorts.mp hb).2)

lemma insert_cut_edge_degree {J F : Finset E} {e : E} (heF : e ∉ F)
    (hAB : G.supportComponentOf J (G.vertex e false) ≠ G.supportComponentOf J (G.vertex e true))
    (c : Bool) :
    let k := G.supportComponentOf J (G.vertex e c)
    (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ k =
      (G.quotientPorts J F k).card + 1 := by
  classical
  let k := G.supportComponentOf J (G.vertex e c)
  change (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ k = _
  rw [← G.quotientPorts_card J (insert e F) k]
  have hPort : G.quotientPorts J (insert e F) k = insert (e,c) (G.quotientPorts J F k) := by
    ext ⟨d,b⟩
    simp only [G.mem_quotientPorts,Finset.mem_insert]
    constructor
    · rintro ⟨h | h, hb⟩
      · subst d
        have hbc : b = c := by
          cases b <;> cases c <;> first | rfl | exact (hAB hb).elim | exact (hAB hb.symm).elim
        exact Or.inl (Prod.ext rfl hbc)
      · exact Or.inr ⟨h,hb⟩
    · rintro (h | h)
      · rcases congrArg (fun a : Incidence E => a.1) h, congrArg (fun a : Incidence E => a.2) h with ⟨rfl,rfl⟩
        exact ⟨Or.inl rfl,rfl⟩
      · exact ⟨Or.inr h.1,h.2⟩
  have hn : (e,c) ∉ G.quotientPorts J F k := fun h => heF (G.mem_quotientPorts.mp h).1
  rw [hPort,Finset.card_insert_of_notMem hn]

end Flow8.SignedGraph

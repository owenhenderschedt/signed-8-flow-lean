import Flow8.DevosSeed.ReductionCycle
import Flow8.DeVosReduction

/-! A degree-four vertex can be split into two cubic vertices without
creating a zero edge in an integer admissibility witness. Move two
same-sign contributions to the new vertex and join the two vertices by
a positive edge carrying their sum. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} (G : SignedGraph V E) [DecidableEq V] [DecidableEq E]

set_option linter.unusedSectionVars false

def splitDegreeFour (v : V) (P : Finset (Incidence E)) :
    SignedGraph (Option V) (Option E) where
  vertex
    | none, false => some v
    | none, true => none
    | some e, b => if (e,b) ∈ P then none else some (G.vertex e b)
  outward
    | none, b => !b
    | some e, b => G.outward e b

abbrev StableSplitPair (v : V) (P : Finset (Incidence E)) : Prop :=
  ∀ a ∈ P, G.atVertex a = v

private lemma splitVertex_none_false (v : V) (P : Finset (Incidence E)) :
    (G.splitDegreeFour v P).vertex none false = some v := rfl

private lemma splitVertex_none_true (v : V) (P : Finset (Incidence E)) :
    (G.splitDegreeFour v P).vertex none true = none := rfl

private lemma splitVertex_some (v : V) (P : Finset (Incidence E)) (a : Incidence E) :
    (G.splitDegreeFour v P).vertex (some a.1) a.2 =
      if a ∈ P then none else some (G.atVertex a) := by
  cases a
  rfl

private lemma option_none_ne_some (a : V) : (none : Option V) ≠ some a := by simp

private lemma splitContrib_none_false (v : V) (P : Finset (Incidence E)) (x : Option E → ℤ) :
    (G.splitDegreeFour v P).contrib x none false = x none := by
  simp [contrib, sign, splitDegreeFour]

private lemma splitContrib_none_true (v : V) (P : Finset (Incidence E)) (x : Option E → ℤ) :
    (G.splitDegreeFour v P).contrib x none true = - x none := by
  simp [contrib, sign, splitDegreeFour]

private lemma splitContrib_some (v : V) (P : Finset (Incidence E)) (x : Option E → ℤ)
    (a : Incidence E) :
    (G.splitDegreeFour v P).contrib x (some a.1) a.2 = G.contrib (x ∘ some) a.1 a.2 := rfl

variable [Fintype E]

omit [DecidableEq E] in
private lemma sum_incidence_eq_edges {A : Type*} [AddCommMonoid A] (f : Incidence E → A) :
    (∑ a, f a) = ∑ e, (f (e,false) + f (e,true)) := by
  rw [Fintype.sum_prod_type]
  simp [add_comm]

omit [DecidableEq E] in
lemma degree_as_incidence_sum (v : V) :
    G.degree v = ∑ a : Incidence E, if G.atVertex a = v then 1 else 0 := by
  rw [degree, Finset.card_filter]

private lemma degree_optionEdge {W : Type*} [DecidableEq W]
    (K : SignedGraph W (Option E)) (w : W) :
    K.degree w =
      (if K.vertex none false = w then 1 else 0) + (if K.vertex none true = w then 1 else 0) +
        ∑ a : Incidence E, if K.vertex (some a.1) a.2 = w then 1 else 0 := by
  rw [degree_as_incidence_sum, sum_incidence_eq_edges, Fintype.sum_option, sum_incidence_eq_edges]
  rfl

lemma degree_splitDegreeFour_none (v : V) (P : Finset (Incidence E)) :
    (G.splitDegreeFour v P).degree none = P.card + 1 := by
  rw [degree_optionEdge]
  have h (a : Incidence E) :
      (if (G.splitDegreeFour v P).vertex (some a.1) a.2 = none then (1 : ℕ) else 0) =
      if a ∈ P then 1 else 0 := by
    rw [G.splitVertex_some]
    by_cases ha : a ∈ P <;> simp [ha]
  simp only [G.splitVertex_none_false, G.splitVertex_none_true, Option.some_ne_none, if_false,
    if_true, zero_add, h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [add_comm]

lemma degree_splitDegreeFour_some (v : V) (P : Finset (Incidence E))
    (hP : G.StableSplitPair v P) (u : V) :
    (G.splitDegreeFour v P).degree (some u) + (if v = u then P.card else 0) =
      G.degree u + (if v = u then 1 else 0) := by
  rw [degree_optionEdge, G.degree_as_incidence_sum]
  have h1 (a : Incidence E) :
      (if (G.splitDegreeFour v P).vertex (some a.1) a.2 = some u then (1 : ℕ) else 0) =
      if a ∈ P then 0 else if G.atVertex a = u then 1 else 0 := by
    rw [G.splitVertex_some]
    by_cases ha : a ∈ P <;> simp [ha]
  simp only [G.splitVertex_none_false, G.splitVertex_none_true, Option.some.injEq,
    option_none_ne_some, if_false, add_zero, h1]
  have h2 (a : Incidence E) :
      (if a ∈ P then 0 else if G.atVertex a = u then 1 else 0) +
        (if a ∈ P then (if v = u then 1 else 0) else 0) =
        if G.atVertex a = u then (1 : ℕ) else 0 := by
    by_cases ha : a ∈ P
    · simp [ha, hP a ha]
    · simp [ha]
  have hc :
      (∑ a : Incidence E, if a ∈ P then (if v = u then (1 : ℕ) else 0) else 0) =
        if v = u then P.card else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    split <;> simp_all
  rw [← hc]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp_rw [h2]
  exact add_comm _ _

theorem cubic_splitDegreeFour (v : V) (P : Finset (Incidence E))
    (hP : G.StableSplitPair v P) (hp : P.card = 2)
    (hd : G.degree v = 4) (hother : ∀ u, u ≠ v → G.degree u = 3) :
    (G.splitDegreeFour v P).Cubic := by
  rintro (u | u)
  · rw [G.degree_splitDegreeFour_none, hp]
  · have h := G.degree_splitDegreeFour_some v P hP u
    by_cases hu : v = u
    · subst u
      simp [hp, hd] at h
      omega
    · have hh := hother u (fun k => hu k.symm)
      simpa [hu, hh] using h

private lemma net_optionEdge {W : Type*} [DecidableEq W]
    (K : SignedGraph W (Option E)) (x : Option E → ℤ) (w : W) :
    K.net x w =
      ((if K.vertex none false = w then K.contrib x none false else 0) +
        (if K.vertex none true = w then K.contrib x none true else 0)) +
      ∑ a : Incidence E,
        if K.vertex (some a.1) a.2 = w then K.contrib x (some a.1) a.2 else 0 := by
  rw [net, Fintype.sum_option, sum_incidence_eq_edges]

private lemma net_as_incidence_sum (x : E → ℤ) (v : V) :
    G.net x v = ∑ a : Incidence E, if G.atVertex a = v then G.contrib x a.1 a.2 else 0 := by
  rw [sum_incidence_eq_edges]
  rfl

def pairCharge (P : Finset (Incidence E)) (x : E → ℤ) : ℤ :=
  ∑ a ∈ P, G.contrib x a.1 a.2

lemma net_splitDegreeFour_none (v : V) (P : Finset (Incidence E)) (x : Option E → ℤ) :
    (G.splitDegreeFour v P).net x none =
      G.pairCharge P (x ∘ some) - x none := by
  rw [net_optionEdge]
  have h (a : Incidence E) :
      (if (G.splitDegreeFour v P).vertex (some a.1) a.2 = none
          then (G.splitDegreeFour v P).contrib x (some a.1) a.2 else 0) =
      if a ∈ P then G.contrib (x ∘ some) a.1 a.2 else 0 := by
    rw [G.splitVertex_some, G.splitContrib_some]
    by_cases ha : a ∈ P <;> simp [ha]
  simp only [G.splitVertex_none_false, G.splitVertex_none_true, G.splitContrib_none_true,
    Option.some_ne_none, if_false, if_true, zero_add, h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold pairCharge
  omega

lemma net_splitDegreeFour_some (v : V) (P : Finset (Incidence E))
    (hP : G.StableSplitPair v P) (x : Option E → ℤ) (u : V) :
    (G.splitDegreeFour v P).net x (some u) =
      G.net (x ∘ some) u + if v = u then x none - G.pairCharge P (x ∘ some) else 0 := by
  rw [net_optionEdge, net_as_incidence_sum]
  simp only [G.splitVertex_none_false, G.splitVertex_none_true, G.splitContrib_none_false,
    G.splitContrib_some, Option.some.injEq, option_none_ne_some, if_false, add_zero]
  have h (a : Incidence E) :
      (if (G.splitDegreeFour v P).vertex (some a.1) a.2 = some u
          then G.contrib (x ∘ some) a.1 a.2 else 0) +
      (if a ∈ P ∧ v = u then G.contrib (x ∘ some) a.1 a.2 else 0) =
      if G.atVertex a = u then G.contrib (x ∘ some) a.1 a.2 else 0 := by
    rw [G.splitVertex_some]
    by_cases ha : a ∈ P
    · simp [ha, hP a ha]
    · simp [ha]
  have hs := congrArg (fun f : Incidence E → ℤ => ∑ a, f a) (funext h)
  simp only [Finset.sum_add_distrib] at hs
  have hs' : (∑ a : Incidence E, if a ∈ P ∧ v = u then
      G.contrib (x ∘ some) a.1 a.2 else 0) =
      if v = u then G.pairCharge P (x ∘ some) else 0 := by
    by_cases he : v = u
    · simp only [he, and_true, if_true, pairCharge]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp [he]
  rw [hs'] at hs
  by_cases he : v = u <;> simp only [he, if_true, if_false] at hs ⊢ <;> omega

theorem flowAdmissible_splitDegreeFour (v : V) (P : Finset (Incidence E))
    (hP : G.StableSplitPair v P)
    (x : E → ℤ) (hx : G.IsFlow x) (hnz : ∀ e, x e ≠ 0) (hc : G.pairCharge P x ≠ 0) :
    (G.splitDegreeFour v P).FlowAdmissible := by
  let y : Option E → ℤ := fun e => e.elim (G.pairCharge P x) x
  refine ⟨y, ?_, ?_⟩
  · rintro (u | u)
    · rw [G.net_splitDegreeFour_none]
      change G.pairCharge P x - G.pairCharge P x = 0
      omega
    · rw [G.net_splitDegreeFour_some v P hP]
      change G.net x u + (if v = u then G.pairCharge P x - G.pairCharge P x else 0) = 0
      simp [hx u]
  · rintro (e | e)
    · exact hc
    · exact hnz e

theorem hasBalancedModSix_of_splitDegreeFour (v : V) (P : Finset (Incidence E))
    (hP : G.StableSplitPair v P) (h : (G.splitDegreeFour v P).HasBalancedModSix) :
    G.HasBalancedModSix := by
  obtain ⟨x,hx,hnet,hpar⟩ := h
  let a : E → ℤ := x ∘ some
  refine ⟨a, fun e => hx (some e), ?_, ?_⟩
  · intro u
    have h := hnet (some u)
    rw [G.net_splitDegreeFour_some v P hP] at h
    by_cases hu : v = u
    · have h' := hnet none
      rw [G.net_splitDegreeFour_none v P] at h'
      simp only [hu, if_true] at h
      exact (by unfold a; omega)
    · simpa [hu, a] using h
  · let F := {e : E // G.negative e ∧ Odd (a e)}
    let H := {e : Option E // (G.splitDegreeFour v P).negative e ∧ Odd (x e)}
    let i : F → H := fun e => ⟨some e.val, e.property⟩
    have hin : Function.Injective i := fun _ _ h => Subtype.ext (Option.some.inj (congrArg Subtype.val h))
    have hs : Function.Surjective i := by
      rintro ⟨a,ha⟩
      cases a with
      | none =>
        have h : true = false := ha.1
        contradiction
      | some e => exact ⟨⟨e,ha⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective i ⟨hin,hs⟩)).symm ▸ hpar

theorem exists_splitDegreeFour_pair (v : V) (hd : G.degree v = 4)
    (x : E → ℤ) (hnz : ∀ e, x e ≠ 0) :
    ∃ P : Finset (Incidence E), G.StableSplitPair v P ∧ P.card = 2 ∧ G.pairCharge P x ≠ 0 := by
  let D := Finset.univ.filter (fun a : Incidence E => G.atVertex a = v)
  let c : Incidence E → ℤ := fun a => G.contrib x a.1 a.2
  have hn (a : Incidence E) : c a ≠ 0 := by
    rcases G.sign_eq a.1 a.2 with h | h <;> simp [c, contrib, h, hnz]
  have hc : (D.filter (fun a => 0 < c a)).card +
      (D.filter (fun a => ¬ 0 < c a)).card = 4 := by
    rw [Finset.card_filter_add_card_filter_not]
    exact hd
  by_cases h1 : 1 < (D.filter (fun a => 0 < c a)).card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h1
    have haD := (Finset.mem_filter.mp ha).1
    have hbD := (Finset.mem_filter.mp hb).1
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    refine ⟨{a,b}, ?_, by simp [hab], ?_⟩
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact (Finset.mem_filter.mp haD).2
      · rw [Finset.mem_singleton] at hm
        exact hm.symm ▸ (Finset.mem_filter.mp hbD).2
    · change (∑ d ∈ ({a,b} : Finset (Incidence E)), c d) ≠ 0
      simp [hab]
      omega
  · have h2 : 1 < (D.filter (fun a => ¬0 < c a)).card := by omega
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h2
    have haD := (Finset.mem_filter.mp ha).1
    have hbD := (Finset.mem_filter.mp hb).1
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    refine ⟨{a,b}, ?_, by simp [hab], ?_⟩
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact (Finset.mem_filter.mp haD).2
      · rw [Finset.mem_singleton] at hm
        exact hm.symm ▸ (Finset.mem_filter.mp hbD).2
    · change (∑ d ∈ ({a,b} : Finset (Incidence E)), c d) ≠ 0
      simp [hab]
      have hna := hn a
      have hnb := hn b
      omega

theorem connected_splitDegreeFour (v : V) (P : Finset (Incidence E))
    (hP : G.StableSplitPair v P) (hG : G.underlying.Connected) :
    (G.splitDegreeFour v P).underlying.Connected := by
  let K := G.splitDegreeFour v P
  have hjoin : K.underlying.Reachable (some v) none :=
    (show K.underlying.Adj (some v) none from
      ⟨Option.some_ne_none _, none, false, rfl, rfl⟩).reachable
  have hmove (a : Incidence E) :
      K.underlying.Reachable (some (G.atVertex a)) (K.vertex (some a.1) a.2) := by
    change K.underlying.Reachable (some (G.atVertex a)) ((G.splitDegreeFour v P).vertex _ _)
    rw [G.splitVertex_some]
    by_cases ha : a ∈ P
    · rw [if_pos ha, hP a ha]
      exact hjoin
    · rw [if_neg ha]
  have hstep {u w : V} (h : G.underlying.Adj u w) :
      K.underlying.Reachable (some u) (some w) := by
    rcases h with ⟨_, e, i, hu, hw⟩
    rw [← hu, ← hw]
    have hh : K.underlying.Reachable (K.vertex (some e) i) (K.vertex (some e) (!i)) := by
      by_cases hK : K.vertex (some e) i = K.vertex (some e) (!i)
      · rw [hK]
      · exact (show K.underlying.Adj _ _ from ⟨hK, some e, i, rfl, rfl⟩).reachable
    exact (hmove (e,i)).trans (hh.trans (hmove (e,!i)).symm)
  have hwalk {u w : V} (p : G.underlying.Walk u w) :
      K.underlying.Reachable (some u) (some w) := by
    induction p with
    | nil => rfl
    | cons he _ ih => exact (hstep he).trans ih
  refine (SimpleGraph.connected_iff_exists_forall_reachable K.underlying).mpr ⟨some v, ?_⟩
  rintro (u | u)
  · exact hjoin
  · obtain ⟨p⟩ := hG v u
    exact hwalk p

end Flow8.SignedGraph

namespace Flow8

universe u

def DeVosSmallerCubic (n : ℕ) : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    Fintype.card E < n → G.underlying.Connected → G.Cubic →
      G.FlowAdmissible → G.HasBalancedModSix

namespace SignedGraph

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)

theorem hasBalancedModSix_of_degreeFour {n : ℕ} (ih : DeVosSmallerCubic.{u} n)
    (hn : Fintype.card E + 1 < n)
    (v : V) (hd : G.degree v = 4) (hother : ∀ u, u ≠ v → G.degree u = 3)
    (hconn : G.underlying.Connected) (hA : G.FlowAdmissible) :
    G.HasBalancedModSix := by
  classical
  obtain ⟨x,hx,hnz⟩ := hA
  obtain ⟨P,hP,hsize,hc⟩ := G.exists_splitDegreeFour_pair v hd x hnz
  let K := G.splitDegreeFour v P
  have hcard : Fintype.card (Option E) < n := by simpa using hn
  have hm := ih _ _ K hcard (G.connected_splitDegreeFour v P hP hconn)
    (G.cubic_splitDegreeFour v P hP hsize hd hother)
    (G.flowAdmissible_splitDegreeFour v P hP x hx hnz hc)
  exact G.hasBalancedModSix_of_splitDegreeFour v P hP hm

end SignedGraph
end Flow8

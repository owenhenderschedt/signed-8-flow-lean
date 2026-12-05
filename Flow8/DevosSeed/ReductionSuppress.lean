import Flow8.DevosSeed.ReductionDegree

/-! Suppress the single degree-two vertex in a connected near-cubic graph.
A nonloop edge at that vertex is switched positive and contracted. Its
restored modular value is forced to be nonzero by the other incidence. -/

namespace Flow8.SignedGraph

open scoped BigOperators

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)

omit [Fintype V] in
private lemma net_as_incidence_sum' (x : E → ℤ) (v : V) :
    G.net x v = ∑ a : Incidence E, if G.atVertex a = v then G.contrib x a.1 a.2 else 0 := by
  rw [Fintype.sum_prod_type]
  unfold net
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  exact add_comm _ _

private theorem seed_of_singleton_degreeTwo (v : V) (hd : G.degree v = 2)
    (hv : ∀ u : V, u = v) (hA : G.FlowAdmissible) : G.HasBalancedModSix := by
  classical
  have hcard : Fintype.card E = 1 := by
    rw [G.degree_as_edge_sum] at hd
    simp [hv] at hd
    omega
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (Finset.univ : Finset E).card = 1 from hcard)
  have heq (f : E) : f = e := by
    have hh := Finset.mem_univ f
    rwa [he, Finset.mem_singleton] at hh
  obtain ⟨x,hx,hnz⟩ := hA
  have hp : ¬ G.negative e := by
    intro hn
    have hz := hx v
    change G.net x v = 0 at hz
    unfold net at hz
    rw [he, Finset.sum_singleton] at hz
    have hs : G.sign e false = G.sign e true := by unfold sign negative at *; rw [hn]
    have hnz' := hnz e
    rcases G.sign_eq e false with h | h <;>
      simp [hv, contrib, ← hs, h] at hz <;> omega
  have hpos (f : E) : ¬G.negative f := (heq f).symm ▸ hp
  refine ⟨fun _ => 1, fun _ => by change (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 5; decide, ?_, ?_⟩
  · intro u
    have hu := hv u
    subst u
    unfold net
    rw [he, Finset.sum_singleton]
    have hs := G.sign_flip_of_positive hpos e false
    simp [hv, contrib, hs]
  · haveI : IsEmpty {e : E // G.negative e ∧ Odd (1 : ℤ)} :=
      ⟨fun f => hpos f.val f.property.1⟩
    change Even (Nat.card {e : E // G.negative e ∧ Odd (1 : ℤ)})
    rw [Nat.card_of_isEmpty]
    exact ⟨0,rfl⟩

variable [DecidableEq E]

omit [Fintype V] in
private theorem degreeTwo_second_incidence (v : V) (hd : G.degree v = 2)
    (e : E) (b : Bool) (hnear : G.vertex e b = v) (hfar : G.vertex e (!b) ≠ v) :
    ∃ (g : E) (j : Bool), g ≠ e ∧ G.vertex g j = v ∧
      ∀ x : E → ℤ, G.net x v = G.contrib x e b + G.contrib x g j := by
  let D := Finset.univ.filter (fun a : Incidence E => G.atVertex a = v)
  let a : Incidence E := (e,b)
  have ha : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩
  have hD : D.card = 2 := hd
  have hEr : (D.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hD]
  obtain ⟨⟨g,j⟩, hg⟩ := Finset.card_eq_one.mp hEr
  have hm : (g,j) ∈ D.erase a := by simp [hg]
  obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
  have hv : G.vertex g j = v := (Finset.mem_filter.mp hm').2
  have hge : g ≠ e := by
    intro h
    subst g
    have h' : j = !b := by
      cases j <;> cases b <;> simp_all [a]
    exact hfar (h' ▸ hv)
  refine ⟨g,j,hge,hv,?_⟩
  intro x
  rw [G.net_as_incidence_sum', ← Finset.sum_filter]
  change (∑ i ∈ D, G.contrib x i.1 i.2) = _
  rw [← Finset.insert_erase ha, hg, Finset.sum_insert (by simpa [eq_comm] using hne),
    Finset.sum_singleton]

variable {v : V}

private def mergeVertex (far : {u : V // u ≠ v}) (w : V) : {u : V // u ≠ v} :=
  if h : w = v then far else ⟨w,h⟩

omit [Fintype V] in
private lemma mergeVertex_eq (far : {u : V // u ≠ v}) (w : V) (u : {u : V // u ≠ v}) :
    mergeVertex far w = u ↔ (w = v ∧ u = far) ∨ w = u.val := by
  by_cases h : w = v
  · subst w
    have hn : v ≠ u.val := fun he => u.property he.symm
    simp [mergeVertex, hn, eq_comm]
  · simp [mergeVertex, h, Subtype.ext_iff]

private theorem seed_of_degreeTwo_nonloop (n : ℕ) (ih : DeVosSmallerCubic.{u} n)
    (hn : Fintype.card E ≤ n) (hd : G.degree v = 2) (hother : ∀ u, u ≠ v → G.degree u = 3)
    (hconn : G.underlying.Connected) (hA : G.FlowAdmissible)
    (e : E) (b : Bool) (hnear : G.vertex e b = v) (hfar : G.vertex e (!b) ≠ v) :
    G.HasBalancedModSix := by
  classical
  let far : {u : V // u ≠ v} := ⟨G.vertex e (!b),hfar⟩
  let q : V → {u : V // u ≠ v} := mergeVertex far
  let A : Finset E := {e}
  let s : V → ℤ := fun u => if u = v ∧ G.negative e then -1 else 1
  have hs (u : V) : s u = 1 ∨ s u = -1 := by unfold s; split <;> simp
  let J := G.switchBy s
  have hJA : J.FlowAdmissible := (G.flowAdmissible_switchBy_iff s hs).mpr hA
  have hJC : J.underlying.Connected := hconn
  have hpos : ∀ g ∈ A, ¬J.negative g := by
    intro g hg
    have hge : g = e := Finset.mem_singleton.mp hg
    subst g
    have hnear' : G.vertex e b = v := hnear
    have hfar' : G.vertex e (!b) ≠ v := hfar
    rcases b with _ | _
    all_goals
      cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;>
        simp_all [J, switchBy, negative, s]
  have hq : Function.Surjective q := fun u => ⟨u.val, (mergeVertex_eq far u.val u).mpr (Or.inr rfl)⟩
  have hq₀ : q (G.vertex e b) = far := (mergeVertex_eq far _ _).mpr (Or.inl ⟨hnear,rfl⟩)
  have hq₁ : q (G.vertex e (!b)) = far := (mergeVertex_eq far _ _).mpr (Or.inr rfl)
  have hCollapse : J.CollapsedEdges q A := by
    intro g hg
    have hge : g = e := Finset.mem_singleton.mp hg
    subst g
    cases b
    · exact hq₀.trans hq₁.symm
    · exact hq₁.trans hq₀.symm
  let K := J.contractPositive q A
  have hKC : K.underlying.Connected := J.connected_contract q A hCollapse hq hJC
  have hKA : K.FlowAdmissible := J.flowAdmissible_contractPositive q A hCollapse hpos hJA
  have hCub : K.Cubic := by
    intro u
    have h := J.degree_contractPositive q A hCollapse u
    have hdeg (w : V) : J.degree w = G.degree w := rfl
    simp_rw [hdeg] at h
    have hQ (w : V) := mergeVertex_eq far w u
    have he : q (J.vertex e false) = far := by cases b; exacts [hq₀,hq₁]
    by_cases hu : u = far
    · subst u
      have huF : Finset.univ.filter (fun w => q w = far) = {v,far.val} := by
        ext w
        simp [q, mergeVertex_eq]
      have hdrop : A.filter (fun g => q (J.vertex g false) = far) = {e} := by simp [A, he]
      have hdf : G.degree far.val = 3 := hother far.val far.property
      have hh : v ≠ far.val := fun h' => far.property h'.symm
      rw [huF, hdrop, Finset.card_singleton, Finset.sum_insert (by simp [hh]),
        Finset.sum_singleton, hd, hdf] at h
      exact (by change (J.contractPositive q A).degree far = 3; omega)
    · have huF : Finset.univ.filter (fun w => q w = u) = {u.val} := by
        ext w
        simp [q, mergeVertex_eq, hu]
      have hdrop : A.filter (fun g => q (J.vertex g false) = u) = ∅ := by
        have hn : far ≠ u := fun h' => hu h'.symm
        simp [A, he, hn]
      rw [huF, hdrop, Finset.card_empty, Finset.sum_singleton, hother u.val u.property] at h
      exact (by change (J.contractPositive q A).degree u = 3; omega)
  have hcard : Fintype.card (RetainedEdges A) < n := by
    rw [card_retainedEdges]
    have hp : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
    have hsize : A.card = 1 := Finset.card_singleton e
    omega
  obtain ⟨x,hx,hnet,hpar⟩ := ih _ _ K hcard hKC hCub hKA
  have edgeR : (J.underlyingOn ↑A).Reachable v far.val := by
    have he : e ∈ A := Finset.mem_singleton_self e
    have h := J.edge_reachable ↑A e he b
    change (J.underlyingOn ↑A).Reachable (G.vertex e b) far.val at h
    rwa [hnear] at h
  have hReach (u w : V) (huv : q u = q w) :
      (J.underlyingOn ↑A).Reachable u w := by
    have h1 := (mergeVertex_eq far u (q w)).mp huv
    have h2 := (mergeVertex_eq far w (q w)).mp rfl
    rcases h1 with ⟨hu,h1⟩ | h1 <;> rcases h2 with ⟨hw,h2⟩ | h2
    · rw [hu,hw]
    · have hw : w = far.val := h2.trans (congrArg Subtype.val h1)
      rwa [hu,hw]
    · have hu : u = far.val := h1.trans (congrArg Subtype.val h2)
      rw [hu,hw]
      exact edgeR.symm
    · have hh : u = w := h1.trans h2.symm
      rw [hh]
  obtain ⟨f,hf,hfn⟩ := J.correction_for_positive_contraction q A hCollapse hpos hq hReach x hnet
  let raw (d : E) := extendRetained A x d + f d
  let z (d : E) := raw d % 6
  have hret (a : RetainedEdges A) : z a.val = x a := by
    unfold z raw extendRetained
    simp [a.property, hf _ a.property]
    have hh := hx a
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcon (w : V) : 6 ∣ J.net z w := by
    exact Int.modEq_zero_iff_dvd.mp <|
      (J.net_modEq_of_values 6 z raw (fun e => Int.mod_modEq (raw e) 6) w).trans
        (Int.modEq_zero_iff_dvd.mpr (hfn w))
  have hdJ : J.degree v = 2 := hd
  obtain ⟨g,j,hge,hgv,hform⟩ := J.degreeTwo_second_incidence v hdJ e b hnear hfar
  have hg : g ∉ A := by simpa [A] using hge
  have hr (d : E) : 1 ≤ z d ∧ z d ≤ 5 := by
    by_cases hd' : d = e
    · subst d
      have hu : z e ≠ 0 := by
        intro hz
        have hi := hcon v
        rw [hform] at hi
        have hzG : z g = x ⟨g,hg⟩ := hret ⟨g,hg⟩
        have hRange : 1 ≤ z g ∧ z g ≤ 5 := by rw [hzG]; exact hx ⟨g,hg⟩
        rcases J.sign_eq g j with h | h <;> simp [contrib,h,hz] at hi <;>
          omega
      have hz0 : 0 ≤ z e := Int.emod_nonneg _ (by decide)
      have hz1 : z e < 6 := Int.emod_lt_of_pos _ (by decide)
      omega
    · have hm : d ∉ A := by simpa [A] using hd'
      simpa [hret ⟨d,hm⟩] using hx ⟨d,hm⟩
  apply (G.hasBalancedModSix_switchBy_iff s hs).mp
  refine ⟨z,hr,hcon,?_⟩
  let B := {d : E // J.negative d ∧ Odd (z d)}
  let T := {d : RetainedEdges A // K.negative d ∧ Odd (x d)}
  let Φ : B ≃ T :=
    { toFun := fun d =>
        let a : RetainedEdges A := ⟨d.val, fun h => hpos d.val h d.property.1⟩
        ⟨a,d.property.1,hret a ▸ d.property.2⟩
      invFun := fun a => ⟨a.val.val,a.property.1,(hret a.val).symm ▸ a.property.2⟩
      left_inv := by intro d; apply Subtype.ext; rfl
      right_inv := by intro d; apply Subtype.ext; apply Subtype.ext; rfl }
  exact (Nat.card_congr Φ).symm ▸ hpar

theorem hasBalancedModSix_of_degreeTwo (n : ℕ) (ih : DeVosSmallerCubic.{u} n)
    (hn : Fintype.card E ≤ n) (v : V) (hd : G.degree v = 2)
    (hother : ∀ u, u ≠ v → G.degree u = 3)
    (hconn : G.underlying.Connected) (hA : G.FlowAdmissible) :
    G.HasBalancedModSix := by
  by_cases h : ∃ e b, G.vertex e b = v ∧ G.vertex e (!b) ≠ v
  · obtain ⟨e,b,hnear,hfar⟩ := h
    exact G.seed_of_degreeTwo_nonloop n ih hn hd hother hconn hA e b hnear hfar
  · have hv (u : V) : u = v := by
      by_contra hn
      obtain ⟨w,hw⟩ := (hconn v u).nonempty_neighborSet_left (Ne.symm hn)
      rcases hw with ⟨hne,e,b,hnear,hfar⟩
      exact h ⟨e,b,hnear,fun he => hne (he.symm.trans hfar)⟩
    exact G.seed_of_singleton_degreeTwo v hd hv hA

end Flow8.SignedGraph

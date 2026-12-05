-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Defs.flow_divergence
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.exists_flow_extension
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.isAFlow_iff_flow_divergence_eq_zero
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α, β, and A be types, let G : FiniteDirectedMultigraph α β, and let S : Set β satisfy
IsParallelSet G S, so S is a set of at least two parallel edges. Let A be a finite additive
commutative group with 3 ≤ Fintype.card A. For every function f : β → A such that IsAFlow
(contractEdgeSet G S) f and IsNowhereZero (contractEdgeSet G S) f, there exists a function g : β → A
such that g agrees with f on every retained edge label (equivalently, for every e ∈
G.toGraph.edgeSet \ S, g e = f e), IsAFlow G g holds, S ⊆ support g, and IsNowhereZero G g holds.
The nonzero condition introduced on the contracted-away labels is precisely S ⊆ support g; the
global nowhere-zero conclusion is asserted only under the explicit nowhere-zero premise on the
contracted flow. No path, connectivity, induction, alternate graph, or alternate edge carrier is
part of this interface.
-/
theorem exists_nonzero_flow_extension_on_parallel_set
    {α β A : Type*} [Fintype A] [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hS : IsParallelSet G S) (hcard : 3 ≤ Fintype.card A) (f : β → A)
    (hf : IsAFlow (contractEdgeSet G S) f)
    (hfnz : IsNowhereZero (contractEdgeSet G S) f) :
    ∃ g : β → A,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧ S ⊆ support g ∧ IsNowhereZero G g := by
  classical
  rcases exists_flow_extension G S f hf with ⟨g₀, hg₀_agree, hg₀_flow⟩
  have hSfinite : S.Finite := G.edgeSet_finite.subset hS.1
  obtain ⟨e₁, he₁S, e₂, he₂S, he₁₂⟩ :=
    (Set.one_lt_ncard hSfinite).mp hS.2.1
  rcases hS.2.2 with ⟨u, v, huv, hparallel⟩
  have edge_orientation (e : β) (heS : e ∈ S) :
      (G.source e = u ∧ G.target e = v) ∨
        (G.source e = v ∧ G.target e = u) := by
    exact Graph.IsLink.eq_and_eq_or_eq_and_eq
      (G.isLink_source_target e (hS.1 heS)) (hparallel e heS)
  have hcard' : 3 ≤ Cardinal.mk A := by
    rw [Cardinal.mk_fintype A]
    exact_mod_cast hcard
  obtain ⟨a, ha0, _⟩ :=
    Cardinal.exists_ne_ne_of_three_le hcard' (0 : A) (0 : A)
  let T : Finset β := hSfinite.toFinset
  have he₁T : e₁ ∈ T := by
    simp [T, he₁S]
  have he₂T : e₂ ∈ T := by
    simp [T, he₂S]
  let signed : β → A → A := fun e q =>
    if G.source e = u ∧ G.target e = v then q else -q
  have signed_self (e : β) (heS : e ∈ S) (q : A) :
      signed e (signed e q) = q := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor]
    · simp [signed, hor, huv]
  have signed_ne_zero (e : β) (heS : e ∈ S) (q : A) (hq : q ≠ 0) :
      signed e q ≠ 0 := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor, hq]
    · simp [signed, hor, huv, hq]
  have signed_sub (e : β) (x y : A) :
      signed e (x - y) = signed e x - signed e y := by
    by_cases hor : G.source e = u ∧ G.target e = v
    · simp [signed, hor]
    · simp [signed, hor, sub_eq_add_neg, add_comm]
  let gbase : β → A := fun e =>
    if e ∈ S then signed e a else g₀ e
  have signed_gbase (e : β) (heS : e ∈ S) :
      signed e (gbase e) = a := by
    simp [gbase, heS, signed_self e heS a]
  let C : A := Finset.sum T (fun e => signed e (g₀ e))
  let B : A :=
    Finset.sum ((T.erase e₁).erase e₂) (fun e => signed e (gbase e))
  let c : A := C - B
  obtain ⟨z, hz0, hzc⟩ :=
    Cardinal.exists_ne_ne_of_three_le hcard' (0 : A) c
  have hcz0 : c - z ≠ 0 := by
    intro h
    apply hzc
    exact (sub_eq_zero.mp h).symm
  let g : β → A :=
    Function.update (Function.update gbase e₁ (signed e₁ z)) e₂
      (signed e₂ (c - z))
  have he₂_erase : e₂ ∈ T.erase e₁ := by
    exact Finset.mem_erase.mpr ⟨he₁₂.symm, he₂T⟩
  have hg_e₁ : g e₁ = signed e₁ z := by
    simp [g, he₁₂]
  have hg_e₂ : g e₂ = signed e₂ (c - z) := by
    simp [g]
  have hsum_g :
      Finset.sum T (fun e => signed e (g e)) = C := by
    have hrest :
        Finset.sum ((T.erase e₁).erase e₂)
            (fun e => signed e (g e)) = B := by
      apply Finset.sum_congr rfl
      intro e he
      have he₂' : e ≠ e₂ := (Finset.mem_erase.mp he).1
      have he₁' : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
      simp [g, he₂', he₁']
    calc
      Finset.sum T (fun e => signed e (g e)) =
          (Finset.sum ((T.erase e₁).erase e₂)
              (fun e => signed e (g e)) + signed e₂ (g e₂)) +
            signed e₁ (g e₁) := by
        rw [← Finset.sum_erase_add T (fun e => signed e (g e)) he₁T]
        rw [← Finset.sum_erase_add (T.erase e₁)
          (fun e => signed e (g e)) he₂_erase]
      _ = B + (c - z) + z := by
        rw [hrest, hg_e₂, hg_e₁,
          signed_self e₂ he₂S (c - z), signed_self e₁ he₁S z]
      _ = C := by simp [c, sub_eq_add_neg, add_comm, add_left_comm]
  let delta : β → A := fun e => g e - g₀ e
  have hdelta_zero (e : β) (heS : e ∉ S) : delta e = 0 := by
    have he₁ : e ≠ e₁ := by
      intro h
      subst e
      exact heS he₁S
    have he₂ : e ≠ e₂ := by
      intro h
      subst e
      exact heS he₂S
    simp [delta, g, gbase, heS, he₁, he₂]
  have hsum_delta :
      Finset.sum T (fun e => signed e (delta e)) = 0 := by
    calc
      Finset.sum T (fun e => signed e (delta e)) =
          Finset.sum T (fun e => signed e (g e) - signed e (g₀ e)) := by
        apply Finset.sum_congr rfl
        intro e he
        change signed e (g e - g₀ e) = _
        exact signed_sub e (g e) (g₀ e)
      _ = Finset.sum T (fun e => signed e (g e)) -
          Finset.sum T (fun e => signed e (g₀ e)) := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by simp [hsum_g, C]
  let E : Finset β := G.edgeSet_finite.toFinset
  have hT_E : T ⊆ E := by
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    simpa [E] using hS.1 heS
  have out_star_filter (x : α) :
      Set.Finite.toFinset (finite_outStar G x) =
        E.filter (fun e => G.source e = x) := by
    ext e
    simp [E, mem_outStar]
  have in_star_filter (x : α) :
      Set.Finite.toFinset (finite_inStar G x) =
        E.filter (fun e => G.target e = x) := by
    ext e
    simp [E, mem_inStar]
  have out_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta =
        Finset.sum T (fun e => if G.source e = x then delta e else 0) := by
    rw [out_star_filter, Finset.sum_filter]
    symm
    apply Finset.sum_subset hT_E
    intro e heE heT
    have heS : e ∉ S := by
      intro he
      apply heT
      simpa [T] using he
    simp [hdelta_zero e heS]
  have in_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta =
        Finset.sum T (fun e => if G.target e = x then delta e else 0) := by
    rw [in_star_filter, Finset.sum_filter]
    symm
    apply Finset.sum_subset hT_E
    intro e heE heT
    have heS : e ∉ S := by
      intro he
      apply heT
      simpa [T] using he
    simp [hdelta_zero e heS]
  have out_in_u :
      Finset.sum T (fun e => if G.source e = u then delta e else 0) -
          Finset.sum T (fun e => if G.target e = u then delta e else 0) =
        Finset.sum T (fun e => signed e (delta e)) := by
    calc
      _ = Finset.sum T (fun e =>
          (if G.source e = u then delta e else 0) -
            (if G.target e = u then delta e else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = Finset.sum T (fun e => signed e (delta e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have heS : e ∈ S := by simpa [T] using he
        have hvu : v ≠ u := Ne.symm huv
        rcases edge_orientation e heS with hor | hor
        · simp [signed, hor, hvu]
        · simp [signed, hor, hvu]
  have out_in_v :
      Finset.sum T (fun e => if G.source e = v then delta e else 0) -
          Finset.sum T (fun e => if G.target e = v then delta e else 0) =
        -Finset.sum T (fun e => signed e (delta e)) := by
    calc
      _ = Finset.sum T (fun e =>
          (if G.source e = v then delta e else 0) -
            (if G.target e = v then delta e else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = Finset.sum T (fun e => -signed e (delta e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have heS : e ∈ S := by simpa [T] using he
        rcases edge_orientation e heS with hor | hor
        · simp [signed, hor, huv]
        · simp [signed, hor, huv]
      _ = -Finset.sum T (fun e => signed e (delta e)) := by
        simp
  have out_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.source e = x then delta e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    have hux : u ≠ x := Ne.symm hxu
    have hvx : v ≠ x := Ne.symm hxv
    rcases edge_orientation e heS with hor | hor
    · simp [hor, hux]
    · simp [hor, hvx]
  have in_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.target e = x then delta e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    have hux : u ≠ x := Ne.symm hxu
    have hvx : v ≠ x := Ne.symm hxv
    rcases edge_orientation e heS with hor | hor
    · simp [hor, hvx]
    · simp [hor, hux]
  have hdelta_div (x : α) : flow_divergence G delta x = 0 := by
    rw [flow_divergence, out_sum x, in_sum x]
    by_cases hxu : x = u
    · subst x
      rw [out_in_u, hsum_delta]
    · by_cases hxv : x = v
      · subst x
        rw [out_in_v, hsum_delta]
        simp
      · rw [out_zero x hxu hxv, in_zero x hxu hxv]
        simp
  have div_add (p q : β → A) (x : α) :
      flow_divergence G (fun e => p e + q e) x =
        flow_divergence G p x + flow_divergence G q x := by
    simp only [flow_divergence, Finset.sum_add_distrib]
    exact (sub_add_sub_comm _ _ _ _).symm
  have hdiv_g_eq (x : α) :
      flow_divergence G g x =
        flow_divergence G g₀ x + flow_divergence G delta x := by
    have hfun : (fun e => g₀ e + delta e) = g := by
      funext e
      simp [delta, sub_eq_add_neg, add_comm]
    rw [← hfun, div_add]
  have hg₀_div : ∀ x, flow_divergence G g₀ x = 0 :=
    (isAFlow_iff_flow_divergence_eq_zero G g₀).mp hg₀_flow
  have hg_div : ∀ x, flow_divergence G g x = 0 := by
    intro x
    rw [hdiv_g_eq x, hg₀_div x, hdelta_div x]
    simp
  have hg_flow : IsAFlow G g :=
    (isAFlow_iff_flow_divergence_eq_zero G g).mpr hg_div
  have hg_agree (e : β) (he : e ∈ G.toGraph.edgeSet \ S) : g e = f e := by
    have heS : e ∉ S := he.2
    have he₁ : e ≠ e₁ := by
      intro h
      subst e
      exact heS he₁S
    have he₂ : e ≠ e₂ := by
      intro h
      subst e
      exact heS he₂S
    simp [g, gbase, heS, he₁, he₂, hg₀_agree e he]
  have hg_nonzero_S (e : β) (heS : e ∈ S) : g e ≠ 0 := by
    by_cases he₁ : e = e₁
    · subst e
      rw [hg_e₁]
      exact signed_ne_zero e₁ he₁S z hz0
    · by_cases he₂ : e = e₂
      · subst e
        rw [hg_e₂]
        exact signed_ne_zero e₂ he₂S (c - z) hcz0
      · have hge : g e = signed e a := by
          simp [g, gbase, heS, he₁, he₂]
        rw [hge]
        exact signed_ne_zero e heS a ha0
  have hg_support : S ⊆ support g := by
    intro e heS
    change g e ≠ 0
    exact hg_nonzero_S e heS
  change (0 : A) ∉ Set.image f (contractEdgeSet G S).toGraph.edgeSet at hfnz
  have hg_nz : IsNowhereZero G g := by
    change (0 : A) ∉ Set.image g G.toGraph.edgeSet
    intro hzero
    rcases hzero with ⟨e, heG, hge⟩
    by_cases heS : e ∈ S
    · exact hg_nonzero_S e heS hge
    · have heC : e ∈ (contractEdgeSet G S).toGraph.edgeSet := by
        exact (contractEdgeSet_edge_mem_iff G S e).mpr ⟨heG, heS⟩
      have hfne : f e ≠ 0 := by
        intro hfe
        apply hfnz
        exact ⟨e, heC, hfe⟩
      apply hfne
      rw [← hg_agree e ⟨heG, heS⟩]
      exact hge
  exact ⟨g, hg_agree, hg_flow, hg_support, hg_nz⟩

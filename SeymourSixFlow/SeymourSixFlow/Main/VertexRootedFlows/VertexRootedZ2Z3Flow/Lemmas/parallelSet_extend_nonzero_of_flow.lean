-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph G with vertex type α and global edge-label type β,
every edge set S ⊆ β, and every global edge-label function f : β → ZMod 3, assume the following.

- IsParallelSet(G, S).
- IsAFlow(contractEdgeSet(G, S), f). No IsNowhereZero assumption is made about this contracted
scalar flow.

Then there exists a global edge-label function g : β → ZMod 3 such that:

- g(e) = f(e) for every retained global edge label e ∈ G.toGraph.edgeSet \ S;
- IsAFlow(G, g);
- S ⊆ support(g).

Thus any ZMod 3 flow on the canonical contraction extends to a ZMod 3 flow on G that agrees with the
input on every retained global edge label and assigns a nonzero value to every edge in S. The direct
finite directed multigraph and global edge-label representation is unchanged: loops and parallel
edge labels remain allowed, incidence is orientation-agnostic, and no connectivity, SimpleGraph,
integer-flow, endpoint, or alternate flow-representation assumption is added.
-/
lemma parallelSet_extend_nonzero_of_flow {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hS : IsParallelSet G S)
    (f : β → ZMod 3)
    (hf : IsAFlow (contractEdgeSet G S) f) :
    ∃ g : β → ZMod 3,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧
        S ⊆ support g := by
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
  let U : Set α := {u, v}
  let w := identifyEndsMap G S u
  have hq_uv : identifyEndsMap G S u = identifyEndsMap G S v := by
    have hq := identifyEndsMap_source_eq_target_of_mem G S e₁
      ⟨hS.1 he₁S, he₁S⟩
    rcases edge_orientation e₁ he₁S with hor | hor
    · simpa [hor] using hq
    · simpa [hor] using hq.symm
  have hU : U.Nonempty := by
    refine ⟨u, ?_⟩
    simp [U]
  have hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U := by
    intro s hs
    rcases edge_orientation s hs with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
    · simp [U, hsu, htv]
    · simp [U, hsv, htu]
  have hw : ∀ x ∈ U, identifyEndsMap G S x = w := by
    intro x hx
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hq_uv.symm
  have hfiber :
      ∀ x, identifyEndsMap G S x = w ↔ x ∈ U :=
    identifyEndsMap_fiber_eq_of_closed G S U w hU hclosed hw
  have hout :
      outStar (contractEdgeSet G S) w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U} :=
    contractEdgeSet_outStar_eq_of_fiber G S U w hU hclosed hw
  have hin :
      inStar (contractEdgeSet G S) w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U} :=
    contractEdgeSet_inStar_eq_of_fiber G S U w hU hclosed hw
  have hquot_out_set (e : β) :
      e ∈ outStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U := by
    rw [hout]
    rfl
  have hquot_in_set (e : β) :
      e ∈ inStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U := by
    rw [hin]
    rfl
  have retained_to_quot_out_raw (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.source e ∈ U) :
      e ∈ outStar (contractEdgeSet G S) w := by
    have hlink := contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
    have heQ : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      hlink.edge_mem
    have hsource : (contractEdgeSet G S).source e = w := by
      exact hw (G.source e) heU
    exact (mem_outStar (contractEdgeSet G S) w e).mpr ⟨heQ, hsource⟩
  have retained_to_quot_in_raw (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.target e ∈ U) :
      e ∈ inStar (contractEdgeSet G S) w := by
    have hlink := contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
    have heQ : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      hlink.edge_mem
    have htarget : (contractEdgeSet G S).target e = w := by
      exact hw (G.target e) heU
    exact (mem_inStar (contractEdgeSet G S) w e).mpr ⟨heQ, htarget⟩
  have hquot_out_mem (e : β) :
      e ∈ outStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U := by
    constructor
    · intro he
      have hset := (hquot_out_set e).mp he
      have hstar := (mem_outStar (contractEdgeSet G S) w e).mp he
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp hstar.1
      have hsourceQ : identifyEndsMap G S (G.source e) = w := by
        exact hstar.2
      have hsourceU := (hfiber (G.source e)).mp hsourceQ
      exact ⟨hset.1, heRet.2, hsourceU⟩
    · rintro ⟨heG, heS, heU⟩
      exact retained_to_quot_out_raw e heG heS heU
  have hquot_in_mem (e : β) :
      e ∈ inStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U := by
    constructor
    · intro he
      have hset := (hquot_in_set e).mp he
      have hstar := (mem_inStar (contractEdgeSet G S) w e).mp he
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp hstar.1
      have htargetQ : identifyEndsMap G S (G.target e) = w := by
        exact hstar.2
      have htargetU := (hfiber (G.target e)).mp htargetQ
      exact ⟨hset.1, heRet.2, htargetU⟩
    · rintro ⟨heG, heS, heU⟩
      exact retained_to_quot_in_raw e heG heS heU
  have retained_to_quot_out (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.source e ∈ U) :
      e ∈ outStar (contractEdgeSet G S) w :=
    (hquot_out_mem e).mpr ⟨heG, heS, heU⟩
  have retained_to_quot_in (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.target e ∈ U) :
      e ∈ inStar (contractEdgeSet G S) w :=
    (hquot_in_mem e).mpr ⟨heG, heS, heU⟩
  have hcard : 3 ≤ Fintype.card (ZMod 3) := by
    simp only [ZMod.card]
    exact le_rfl
  have hcard' : 3 ≤ Cardinal.mk (ZMod 3) := by
    rw [Cardinal.mk_fintype (ZMod 3)]
    exact_mod_cast hcard
  let T : Finset β := hSfinite.toFinset
  have he₁T : e₁ ∈ T := by
    simp [T, he₁S]
  have he₂T : e₂ ∈ T := by
    simp [T, he₂S]
  let signed : β → (ZMod 3) → (ZMod 3) := fun e q =>
    if G.source e = u ∧ G.target e = v then q else -q
  have signed_self (e : β) (heS : e ∈ S) (q : (ZMod 3)) :
      signed e (signed e q) = q := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor]
    · simp [signed, hor, huv]
  have signed_ne_zero (e : β) (heS : e ∈ S) (q : (ZMod 3)) (hq : q ≠ 0) :
      signed e q ≠ 0 := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor, hq]
    · simp [signed, hor, huv, hq]
  have signed_sub (e : β) (x y : (ZMod 3)) :
      signed e (x - y) = signed e x - signed e y := by
    by_cases hor : G.source e = u ∧ G.target e = v
    · simp [signed, hor]
    · simp [signed, hor, sub_eq_add_neg, add_comm]
  let gbase : β → (ZMod 3) := fun e =>
    if e ∈ S then 1 else g₀ e
  let C : (ZMod 3) :=
    Finset.sum ((T.erase e₁).erase e₂) (fun e => signed e 1)
  let D₀ : (ZMod 3) := Finset.sum T (fun e => signed e (g₀ e))
  let c : (ZMod 3) := D₀ - C
  obtain ⟨z, hz0, hzc⟩ :=
    Cardinal.exists_ne_ne_of_three_le hcard' (0 : (ZMod 3)) c
  have hcz0 : c - z ≠ 0 := by
    intro h
    apply hzc
    exact (sub_eq_zero.mp h).symm
  let g : β → (ZMod 3) :=
    Function.update (Function.update gbase e₁ (signed e₁ z)) e₂
      (signed e₂ (c - z))
  have he₂_erase : e₂ ∈ T.erase e₁ := by
    exact Finset.mem_erase.mpr ⟨he₁₂.symm, he₂T⟩
  have hg_e₁ : g e₁ = signed e₁ z := by
    simp [g, he₁₂]
  have hg_e₂ : g e₂ = signed e₂ (c - z) := by
    simp [g]
  have hsum_g :
      Finset.sum T (fun e => signed e (g e)) = D₀ := by
    have hrest :
        Finset.sum ((T.erase e₁).erase e₂)
            (fun e => signed e (g e)) = C := by
      apply Finset.sum_congr rfl
      intro e he
      have he₂' : e ≠ e₂ := (Finset.mem_erase.mp he).1
      have he₁' : e ≠ e₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      have heT : e ∈ T :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
      have heS : e ∈ S := by simpa [T] using heT
      simp [g, gbase, he₂', he₁', heS]
    calc
      Finset.sum T (fun e => signed e (g e)) =
          (Finset.sum ((T.erase e₁).erase e₂)
              (fun e => signed e (g e)) + signed e₂ (g e₂)) +
            signed e₁ (g e₁) := by
        rw [← Finset.sum_erase_add T (fun e => signed e (g e)) he₁T]
        rw [← Finset.sum_erase_add (T.erase e₁)
          (fun e => signed e (g e)) he₂_erase]
      _ = C + (c - z) + z := by
        rw [hrest, hg_e₂, hg_e₁,
          signed_self e₂ he₂S (c - z), signed_self e₁ he₁S z]
      _ = D₀ := by simp [c, sub_eq_add_neg, add_comm, add_left_comm]
  let delta : β → (ZMod 3) := fun e => g e - g₀ e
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
      _ = 0 := by simp [hsum_g, D₀]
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
  have out_split (x : α) (k : β → ZMod 3) :
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) k =
        Finset.sum
            ((Set.Finite.toFinset (finite_outStar G x)).filter
              (fun e => e ∉ S)) k +
          Finset.sum
            ((Set.Finite.toFinset (finite_outStar G x)).filter
              (fun e => e ∈ S)) k := by
    have hdisjoint :
        Disjoint
          ((Set.Finite.toFinset (finite_outStar G x)).filter
            (fun e => e ∉ S))
          ((Set.Finite.toFinset (finite_outStar G x)).filter
            (fun e => e ∈ S)) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he₁ he₂
      exact (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) k =
          Finset.sum
            (((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∉ S)) ∪
              (Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S)) k := by
        congr 1
        ext e
        by_cases heS : e ∈ S <;> simp [heS]
      _ = _ := Finset.sum_union hdisjoint
  have in_split (x : α) (k : β → ZMod 3) :
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) k =
        Finset.sum
            ((Set.Finite.toFinset (finite_inStar G x)).filter
              (fun e => e ∉ S)) k +
          Finset.sum
            ((Set.Finite.toFinset (finite_inStar G x)).filter
              (fun e => e ∈ S)) k := by
    have hdisjoint :
        Disjoint
          ((Set.Finite.toFinset (finite_inStar G x)).filter
            (fun e => e ∉ S))
          ((Set.Finite.toFinset (finite_inStar G x)).filter
            (fun e => e ∈ S)) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he₁ he₂
      exact (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) k =
          Finset.sum
            (((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∉ S)) ∪
              (Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S)) k := by
        congr 1
        ext e
        by_cases heS : e ∈ S <;> simp [heS]
      _ = _ := Finset.sum_union hdisjoint
  have out_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta =
        Finset.sum T (fun e => if G.source e = x then delta e else 0) := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta =
          Finset.sum
              ((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∉ S)) delta +
            Finset.sum
              ((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S)) delta := out_split x delta
      _ = 0 +
            Finset.sum
              ((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S)) delta := by
        congr 1
        apply Finset.sum_eq_zero
        intro e he
        exact hdelta_zero e (Finset.mem_filter.mp he).2
      _ = Finset.sum T
            (fun e => if G.source e = x then delta e else 0) := by
        have hfilter :
            (Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S) =
              T.filter (fun e => G.source e = x) := by
          ext e
          constructor
          · intro he
            have heOut :=
              (mem_outStar G x e).mp
                ((finite_outStar G x).mem_toFinset.mp
                  (Finset.mem_filter.mp he).1)
            have heS := (Finset.mem_filter.mp he).2
            have heT : e ∈ T := by
              change e ∈ hSfinite.toFinset
              exact hSfinite.mem_toFinset.mpr heS
            exact Finset.mem_filter.mpr ⟨heT, heOut.2⟩
          · intro he
            have heT := (Finset.mem_filter.mp he).1
            have heSource := (Finset.mem_filter.mp he).2
            have heS : e ∈ S := by
              change e ∈ hSfinite.toFinset at heT
              exact hSfinite.mem_toFinset.mp heT
            have heOut : e ∈ outStar G x :=
              (mem_outStar G x e).mpr ⟨hS.1 heS, heSource⟩
            exact Finset.mem_filter.mpr
              ⟨(finite_outStar G x).mem_toFinset.mpr heOut, heS⟩
        rw [hfilter, Finset.sum_filter]
        simp [delta]
  have in_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta =
        Finset.sum T (fun e => if G.target e = x then delta e else 0) := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta =
          Finset.sum
              ((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∉ S)) delta +
            Finset.sum
              ((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S)) delta := in_split x delta
      _ = 0 +
            Finset.sum
              ((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S)) delta := by
        congr 1
        apply Finset.sum_eq_zero
        intro e he
        exact hdelta_zero e (Finset.mem_filter.mp he).2
      _ = Finset.sum T
            (fun e => if G.target e = x then delta e else 0) := by
        have hfilter :
            (Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S) =
              T.filter (fun e => G.target e = x) := by
          ext e
          constructor
          · intro he
            have heIn :=
              (mem_inStar G x e).mp
                ((finite_inStar G x).mem_toFinset.mp
                  (Finset.mem_filter.mp he).1)
            have heS := (Finset.mem_filter.mp he).2
            have heT : e ∈ T := by
              change e ∈ hSfinite.toFinset
              exact hSfinite.mem_toFinset.mpr heS
            exact Finset.mem_filter.mpr ⟨heT, heIn.2⟩
          · intro he
            have heT := (Finset.mem_filter.mp he).1
            have heTarget := (Finset.mem_filter.mp he).2
            have heS : e ∈ S := by
              change e ∈ hSfinite.toFinset at heT
              exact hSfinite.mem_toFinset.mp heT
            have heIn : e ∈ inStar G x :=
              (mem_inStar G x e).mpr ⟨hS.1 heS, heTarget⟩
            exact Finset.mem_filter.mpr
              ⟨(finite_inStar G x).mem_toFinset.mpr heIn, heS⟩
        rw [hfilter, Finset.sum_filter]
        simp [delta]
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
  have singleton_star_transport (x : α) (hx : x ∉ U) :
      outStar G x =
          outStar (contractEdgeSet G S) (identifyEndsMap G S x) ∧
        inStar G x =
          inStar (contractEdgeSet G S) (identifyEndsMap G S x) := by
    let V : Set α := {x}
    have hV : V.Nonempty := by
      refine ⟨x, ?_⟩
      simp [V]
    have hclosedV :
        ∀ s ∈ S, G.source s ∈ V ↔ G.target s ∈ V := by
      intro s hs
      have hxu : x ≠ u := by
        intro h
        apply hx
        simp [U, h]
      have hxv : x ≠ v := by
        intro h
        apply hx
        simp [U, h]
      have hux : u ≠ x := hxu.symm
      have hvx : v ≠ x := hxv.symm
      rcases edge_orientation s hs with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
      · simp [V, hsu, htv, hux, hvx]
      · simp [V, hsv, htu, hux, hvx]
    have hwV :
        ∀ y ∈ V, identifyEndsMap G S y = identifyEndsMap G S x := by
      intro y hy
      have hyx : y = x := by simpa [V] using hy
      simp [hyx]
    have hfiberV :
        ∀ y, identifyEndsMap G S y = identifyEndsMap G S x ↔ y ∈ V :=
      identifyEndsMap_fiber_eq_of_closed G S V
        (identifyEndsMap G S x) hV hclosedV hwV
    have houtV :
        outStar (contractEdgeSet G S) (identifyEndsMap G S x) =
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ V} :=
      contractEdgeSet_outStar_eq_of_fiber G S V
        (identifyEndsMap G S x) hV hclosedV hwV
    have hinV :
        inStar (contractEdgeSet G S) (identifyEndsMap G S x) =
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ V} :=
      contractEdgeSet_inStar_eq_of_fiber G S V
        (identifyEndsMap G S x) hV hclosedV hwV
    have hout_eq :
        outStar G x =
          outStar (contractEdgeSet G S) (identifyEndsMap G S x) := by
      ext e
      constructor
      · intro he
        have heG := (mem_outStar G x e).mp he
        have heS : e ∉ S := by
          intro heS
          rcases edge_orientation e heS with hor | hor
          · apply hx
            have hxu' : x = u := heG.2.symm.trans hor.1
            simp [U, hxu']
          · apply hx
            have hxv' : x = v := heG.2.symm.trans hor.1
            simp [U, hxv']
        have heV : G.source e ∈ V := by simp [V, heG.2]
        have heSet :
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.source e ∈ V} :=
          ⟨heG.1, heS, heV⟩
        rw [houtV]
        exact heSet
      · intro he
        have heQ :=
          (mem_outStar (contractEdgeSet G S)
            (identifyEndsMap G S x) e).mp he
        have heRet :=
          (contractEdgeSet_edge_mem_iff G S e).mp heQ.1
        have hsourceQ :
            identifyEndsMap G S (G.source e) =
              identifyEndsMap G S x := by
          exact heQ.2
        have hsourceV := (hfiberV (G.source e)).mp hsourceQ
        have hsource : G.source e = x := by simpa [V] using hsourceV
        exact (mem_outStar G x e).mpr ⟨heRet.1, hsource⟩
    have hin_eq :
        inStar G x =
          inStar (contractEdgeSet G S) (identifyEndsMap G S x) := by
      ext e
      constructor
      · intro he
        have heG := (mem_inStar G x e).mp he
        have heS : e ∉ S := by
          intro heS
          rcases edge_orientation e heS with hor | hor
          · apply hx
            have hxv' : x = v := heG.2.symm.trans hor.2
            simp [U, hxv']
          · apply hx
            have hxu' : x = u := heG.2.symm.trans hor.2
            simp [U, hxu']
        have heV : G.target e ∈ V := by simp [V, heG.2]
        have heSet :
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.target e ∈ V} :=
          ⟨heG.1, heS, heV⟩
        rw [hinV]
        exact heSet
      · intro he
        have heQ :=
          (mem_inStar (contractEdgeSet G S)
            (identifyEndsMap G S x) e).mp he
        have heRet :=
          (contractEdgeSet_edge_mem_iff G S e).mp heQ.1
        have htargetQ :
            identifyEndsMap G S (G.target e) =
              identifyEndsMap G S x := by
          exact heQ.2
        have htargetV := (hfiberV (G.target e)).mp htargetQ
        have htarget : G.target e = x := by simpa [V] using htargetV
        exact (mem_inStar G x e).mpr ⟨heRet.1, htarget⟩
    exact ⟨hout_eq, hin_eq⟩
  have out_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.source e = x then delta e else 0) = 0 := by
    have hxU : x ∉ U := by
      intro hx'
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
    have hstar_out := (singleton_star_transport x hxU).1
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    by_cases hsource : G.source e = x
    · have heG : e ∈ G.toGraph.edgeSet := hS.1 heS
      have heOut : e ∈ outStar G x :=
        (mem_outStar G x e).mpr ⟨heG, hsource⟩
      have heQ : e ∈ outStar (contractEdgeSet G S)
          (identifyEndsMap G S x) := by
        rw [← hstar_out]
        exact heOut
      have heQ' :=
        (mem_outStar (contractEdgeSet G S)
          (identifyEndsMap G S x) e).mp heQ
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp heQ'.1
      simp [hsource, hdelta_zero e heRet.2]
    · simp [hsource]
  have in_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.target e = x then delta e else 0) = 0 := by
    have hxU : x ∉ U := by
      intro hx'
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
    have hstar_in := (singleton_star_transport x hxU).2
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    by_cases htarget : G.target e = x
    · have heG : e ∈ G.toGraph.edgeSet := hS.1 heS
      have heIn : e ∈ inStar G x :=
        (mem_inStar G x e).mpr ⟨heG, htarget⟩
      have heQ : e ∈ inStar (contractEdgeSet G S)
          (identifyEndsMap G S x) := by
        rw [← hstar_in]
        exact heIn
      have heQ' :=
        (mem_inStar (contractEdgeSet G S)
          (identifyEndsMap G S x) e).mp heQ
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp heQ'.1
      simp [htarget, hdelta_zero e heRet.2]
    · simp [htarget]
  have hdelta_flow : IsAFlow G delta := by
    unfold IsAFlow
    intro x
    rw [out_sum x, in_sum x]
    by_cases hxu : x = u
    · subst x
      rw [← sub_eq_zero, out_in_u, hsum_delta]
    · by_cases hxv : x = v
      · subst x
        rw [← sub_eq_zero, out_in_v, hsum_delta]
        simp
      · rw [out_zero x hxu hxv, in_zero x hxu hxv]
  have hg_flow : IsAFlow G g := by
    have hfun : (fun e => g₀ e + delta e) = g := by
      funext e
      simp [delta, sub_eq_add_neg, add_comm]
    unfold IsAFlow at hg₀_flow ⊢
    intro x
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) g =
          Finset.sum (Set.Finite.toFinset (finite_outStar G x))
            (fun e => g₀ e + delta e) := by
        rw [hfun]
      _ = Finset.sum (Set.Finite.toFinset (finite_outStar G x)) g₀ +
          Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta := by
        rw [Finset.sum_add_distrib]
      _ = Finset.sum (Set.Finite.toFinset (finite_inStar G x)) g₀ +
          Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta := by
        rw [hg₀_flow x, hdelta_flow x]
      _ = Finset.sum (Set.Finite.toFinset (finite_inStar G x))
            (fun e => g₀ e + delta e) := by
        rw [Finset.sum_add_distrib]
      _ = Finset.sum (Set.Finite.toFinset (finite_inStar G x)) g := by
        rw [hfun]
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
      · have hge : g e = 1 := by
          simp [g, gbase, heS, he₁, he₂]
        rw [hge]
        simp
  have hg_support : S ⊆ support g := by
    intro e heS
    change g e ≠ 0
    exact hg_nonzero_S e heS
  exact ⟨g, hg_agree, hg_flow, hg_support⟩

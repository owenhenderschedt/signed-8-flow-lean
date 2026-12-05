-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Defs.flow_divergence
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.isAFlow_iff_flow_divergence_eq_zero
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For any types α, β, and A, an AddCommGroup A, a finite directed multigraph G :
FiniteDirectedMultigraph α β, an arbitrary set S : Set β of global edge labels, and a function f : β
→ A, if IsAFlow (contractEdgeSet G S) f holds, then there exists a function g : β → A such that g
agrees with f on every original edge label outside S (that is, for every e ∈ G.toGraph.edgeSet \ S,
g e = f e) and, for every vertex v : α, flow_divergence G g v = 0. This private theorem is the
balanced-coordinate extension for the arbitrary contraction; it introduces no alternate graph or
edge carrier, quotient API, path, connectivity, induction, nonzero, or cardinality conclusion.
-/
theorem exists_balanced_flow_extension {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (S : Set β) (f : β → A)
    (hf : IsAFlow (contractEdgeSet G S) f) :
    ∃ g : β → A,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        (∀ v : α, flow_divergence G g v = 0) := by
  classical
  have sum_update (s : Finset β) (e : β) (a : A) :
      Finset.sum s (Function.update (0 : β → A) e a) =
        if e ∈ s then a else 0 := by
    by_cases he : e ∈ s
    · have hsum :
          Finset.sum (s.erase e) (Function.update (0 : β → A) e a) +
              Function.update (0 : β → A) e a e =
            Finset.sum s (Function.update (0 : β → A) e a) :=
        Finset.sum_erase_add s (Function.update (0 : β → A) e a) he
      have hzero :
          Finset.sum (s.erase e) (Function.update (0 : β → A) e a) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
        simp [hxe]
      rw [← hsum, hzero]
      simp [he]
    · simp only [if_neg he]
      apply Finset.sum_eq_zero
      intro x hx
      have hxe : x ≠ e := by
        intro hxe
        apply he
        simpa [hxe] using hx
      simp [hxe]
  have div_update (e : β) (a : A) (he : e ∈ G.toGraph.edgeSet) (x : α) :
      flow_divergence G (Function.update (0 : β → A) e a) x =
        (if G.source e = x then a else 0) -
          (if G.target e = x then a else 0) := by
    rw [flow_divergence, sum_update, sum_update]
    simp only [Set.Finite.mem_toFinset]
    rw [mem_outStar, mem_inStar]
    simp [he]
  let V : Finset α := G.vertexSet_finite.toFinset
  let E : Finset β := G.edgeSet_finite.toFinset
  let f0 : β → A := fun e => if e ∈ S then 0 else f e
  let d : α → A := fun v => flow_divergence G f0 v
  have sum_source_filter (F : Finset α) :
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.source e = v)) f0) =
        Finset.sum E (fun e => if G.source e ∈ F then f0 e else 0) := by
    calc
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.source e = v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum E (fun e => if G.source e = v then f0 e else 0)) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_filter]
      _ = Finset.sum E (fun e =>
          Finset.sum F (fun v => if G.source e = v then f0 e else 0)) := by
        rw [Finset.sum_comm]
      _ = Finset.sum E (fun e => if G.source e ∈ F then f0 e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hsource : G.source e ∈ F
        · simp [hsource]
        · simp [hsource]
  have sum_target_filter (F : Finset α) :
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.target e = v)) f0) =
        Finset.sum E (fun e => if G.target e ∈ F then f0 e else 0) := by
    calc
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.target e = v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum E (fun e => if G.target e = v then f0 e else 0)) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_filter]
      _ = Finset.sum E (fun e =>
          Finset.sum F (fun v => if G.target e = v then f0 e else 0)) := by
        rw [Finset.sum_comm]
      _ = Finset.sum E (fun e => if G.target e ∈ F then f0 e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases htarget : G.target e ∈ F
        · simp [htarget]
        · simp [htarget]
  have out_star_filter (v : α) :
      Set.Finite.toFinset (finite_outStar G v) =
        E.filter (fun e => G.source e = v) := by
    ext e
    simp [E, mem_outStar]
  have in_star_filter (v : α) :
      Set.Finite.toFinset (finite_inStar G v) =
        E.filter (fun e => G.target e = v) := by
    ext e
    simp [E, mem_inStar]
  have contracted_out_sum (x : α) :
      Finset.sum
          (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G S) (identifyEndsMap G S x))) f =
        Finset.sum E (fun e =>
          if identifyEndsMap G S (G.source e) = identifyEndsMap G S x then
            f0 e else 0) := by
    have hfin :
        Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G S) (identifyEndsMap G S x)) =
          E.filter (fun e =>
            e ∉ S ∧ identifyEndsMap G S (G.source e) = identifyEndsMap G S x) := by
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      rw [mem_outStar]
      simp only [E, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨heC, heq⟩
        have heGS := (contractEdgeSet_edge_mem_iff G S e).mp heC
        exact ⟨heGS.1, heGS.2, heq⟩
      · rintro ⟨heG, heS, heq⟩
        have hlink :=
          contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
        exact ⟨hlink.edge_mem, heq⟩
    rw [hfin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases heS : e ∈ S
    · simp [f0, heS]
    · simp [f0, heS]
  have contracted_in_sum (x : α) :
      Finset.sum
          (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G S) (identifyEndsMap G S x))) f =
        Finset.sum E (fun e =>
          if identifyEndsMap G S (G.target e) = identifyEndsMap G S x then
            f0 e else 0) := by
    have hfin :
        Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G S) (identifyEndsMap G S x)) =
          E.filter (fun e =>
            e ∉ S ∧ identifyEndsMap G S (G.target e) = identifyEndsMap G S x) := by
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      rw [mem_inStar]
      simp only [E, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨heC, heq⟩
        have heGS := (contractEdgeSet_edge_mem_iff G S e).mp heC
        exact ⟨heGS.1, heGS.2, heq⟩
      · rintro ⟨heG, heS, heq⟩
        have hlink :=
          contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
        exact ⟨hlink.edge_mem, heq⟩
    rw [hfin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases heS : e ∈ S
    · simp [f0, heS]
    · simp [f0, heS]
  have fiber_balance (x : α) :
      Finset.sum
          (V.filter (fun v =>
            identifyEndsMap G S v = identifyEndsMap G S x)) d = 0 := by
    let F : Finset α :=
      V.filter (fun v =>
        identifyEndsMap G S v = identifyEndsMap G S x)
    change Finset.sum F d = 0
    have hfdiv :
        flow_divergence (contractEdgeSet G S) f
            (identifyEndsMap G S x) = 0 :=
      (isAFlow_iff_flow_divergence_eq_zero
        (contractEdgeSet G S) f).mp hf
        (identifyEndsMap G S x)
    have hsource_mem (e : β) (he : e ∈ E) :
        G.source e ∈ V := by
      have heG : e ∈ G.toGraph.edgeSet := by
        simpa [E] using he
      have hlink := G.isLink_source_target e heG
      have hv : G.source e ∈ G.toGraph.vertexSet := hlink.left_mem
      simpa [V] using hv
    have htarget_mem (e : β) (he : e ∈ E) :
        G.target e ∈ V := by
      have heG : e ∈ G.toGraph.edgeSet := by
        simpa [E] using he
      have hlink := G.isLink_source_target e heG
      have hv : G.target e ∈ G.toGraph.vertexSet := hlink.right_mem
      simpa [V] using hv
    have hsource_fiber (e : β) (he : e ∈ E) :
        G.source e ∈ F ↔
          identifyEndsMap G S (G.source e) = identifyEndsMap G S x := by
      have hv := hsource_mem e he
      simp only [F, Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hv, h⟩
    have htarget_fiber (e : β) (he : e ∈ E) :
        G.target e ∈ F ↔
          identifyEndsMap G S (G.target e) = identifyEndsMap G S x := by
      have hv := htarget_mem e he
      simp only [F, Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hv, h⟩
    have hsource_eq :
        Finset.sum E (fun e =>
          if G.source e ∈ F then f0 e else 0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.source e) = identifyEndsMap G S x
            then f0 e else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hsource : G.source e ∈ F
      · have hmap := (hsource_fiber e he).mp hsource
        simp [hsource, hmap]
      · have hmap :
            identifyEndsMap G S (G.source e) ≠ identifyEndsMap G S x := by
          intro hmap
          exact hsource ((hsource_fiber e he).mpr hmap)
        simp [hsource, hmap]
    have htarget_eq :
        Finset.sum E (fun e =>
          if G.target e ∈ F then f0 e else 0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.target e) = identifyEndsMap G S x
            then f0 e else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases htarget : G.target e ∈ F
      · have hmap := (htarget_fiber e he).mp htarget
        simp [htarget, hmap]
      · have hmap :
            identifyEndsMap G S (G.target e) ≠ identifyEndsMap G S x := by
          intro hmap
          exact htarget ((htarget_fiber e he).mpr hmap)
        simp [htarget, hmap]
    have hout :
        Finset.sum F (fun v =>
          Finset.sum
            (Set.Finite.toFinset (finite_outStar G v)) f0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.source e) = identifyEndsMap G S x
            then f0 e else 0) := by
      rw [show Finset.sum F (fun v =>
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum (E.filter (fun e => G.source e = v)) f0) by
          apply Finset.sum_congr rfl
          intro v hv
          rw [out_star_filter v]]
      rw [sum_source_filter F, hsource_eq]
    have hin :
        Finset.sum F (fun v =>
          Finset.sum
            (Set.Finite.toFinset (finite_inStar G v)) f0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.target e) = identifyEndsMap G S x
            then f0 e else 0) := by
      rw [show Finset.sum F (fun v =>
        Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum (E.filter (fun e => G.target e = v)) f0) by
          apply Finset.sum_congr rfl
          intro v hv
          rw [in_star_filter v]]
      rw [sum_target_filter F, htarget_eq]
    change Finset.sum F (fun v =>
      Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f0 -
        Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f0) = 0
    rw [Finset.sum_sub_distrib, hout, hin]
    rw [← contracted_out_sum x, ← contracted_in_sum x]
    simpa [flow_divergence] using hfdiv
  have div_add (p q : β → A) (v : α) :
      flow_divergence G (fun e => p e + q e) v =
        flow_divergence G p v + flow_divergence G q v := by
    simp only [flow_divergence, Finset.sum_add_distrib]
    exact (sub_add_sub_comm _ _ _ _).symm
  let edge_rel : Finset β → α → α → Prop := fun U u v =>
    ∃ e ∈ U, G.toGraph.IsLink e u v
  have edge_rel_insert_iff (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) (x y : α) :
      edge_rel (insert e U) x y ↔
        edge_rel U x y ∨
          (x = G.source e ∧ y = G.target e) ∨
          (x = G.target e ∧ y = G.source e) := by
    constructor
    · rintro ⟨e', he', hlink⟩
      simp only [Finset.mem_insert] at he'
      rcases he' with he'e | he'
      · subst e'
        rcases (G.isLink_source_target e heE).isLink_iff.mp hlink with
            ⟨hse, hte⟩ | ⟨hse, hte⟩
        · exact Or.inr (Or.inl ⟨hse.symm, hte.symm⟩)
        · exact Or.inr (Or.inr ⟨hte.symm, hse.symm⟩)
      · exact Or.inl ⟨e', he', hlink⟩
    · intro h
      rcases h with h | h | h
      · rcases h with ⟨e', he', hlink⟩
        exact ⟨e', Finset.mem_insert_of_mem he', hlink⟩
      · change ∃ e' ∈ insert e U, G.toGraph.IsLink e' x y
        refine ⟨e, Finset.mem_insert_self e U, ?_⟩
        exact (G.isLink_source_target e heE).isLink_iff.mpr
          (Or.inl ⟨h.1.symm, h.2.symm⟩)
      · change ∃ e' ∈ insert e U, G.toGraph.IsLink e' x y
        refine ⟨e, Finset.mem_insert_self e U, ?_⟩
        exact (G.isLink_source_target e heE).isLink_iff.mpr
          (Or.inr ⟨h.2.symm, h.1.symm⟩)
  have qrel_mono (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) {x y : α}
      (h : Relation.EqvGen (edge_rel U) x y) :
      Relation.EqvGen (edge_rel (insert e U)) x y := by
    induction h with
    | refl x =>
        exact Relation.EqvGen.refl x
    | rel x y hxy =>
        exact Relation.EqvGen.rel x y
          ((edge_rel_insert_iff U e heE x y).mpr (Or.inl hxy))
    | symm x y h ih =>
        exact Relation.EqvGen.symm x y ih
    | trans x y z h₁ h₂ ih₁ ih₂ =>
        exact Relation.EqvGen.trans x y z ih₁ ih₂
  have qrel_insert_iff (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) (x y : α) :
      Relation.EqvGen (edge_rel (insert e U)) x y ↔
        Relation.EqvGen (edge_rel U) x y ∨
          (Relation.EqvGen (edge_rel U) x (G.source e) ∧
            Relation.EqvGen (edge_rel U) (G.target e) y) ∨
          (Relation.EqvGen (edge_rel U) x (G.target e) ∧
            Relation.EqvGen (edge_rel U) (G.source e) y) := by
    let qU : α → α → Prop := Relation.EqvGen (edge_rel U)
    have hqU : Equivalence qU :=
      Relation.EqvGen.is_equivalence (r := edge_rel U)
    constructor
    · intro h
      induction h with
      | refl x =>
          exact Or.inl (Relation.EqvGen.refl x)
      | rel x y hxy =>
          rcases (edge_rel_insert_iff U e heE x y).mp hxy with
            hxy | hxy | hxy
          · exact Or.inl (Relation.EqvGen.rel x y hxy)
          · rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr (Or.inl ⟨hqU.refl _, hqU.refl _⟩)
          · rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr ⟨hqU.refl _, hqU.refl _⟩)
      | symm x y h ih =>
          rcases ih with h | h | h
          · exact Or.inl (hqU.symm h)
          · exact Or.inr (Or.inr ⟨hqU.symm h.2,
              hqU.symm h.1⟩)
          · exact Or.inr (Or.inl ⟨hqU.symm h.2,
              hqU.symm h.1⟩)
      | trans x y z h₁ h₂ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁ | h₁
          · rcases ih₂ with h₂ | h₂ | h₂
            · exact Or.inl (hqU.trans h₁ h₂)
            · exact Or.inr (Or.inl ⟨hqU.trans h₁ h₂.1, h₂.2⟩)
            · exact Or.inr (Or.inr ⟨hqU.trans h₁ h₂.1, h₂.2⟩)
          · rcases ih₂ with h₂ | h₂ | h₂
            · exact Or.inr (Or.inl ⟨h₁.1, hqU.trans h₁.2 h₂⟩)
            · exact Or.inr (Or.inl ⟨h₁.1, h₂.2⟩)
            · exact Or.inl (hqU.trans h₁.1 h₂.2)
          · rcases ih₂ with h₂ | h₂ | h₂
            · exact Or.inr (Or.inr ⟨h₁.1, hqU.trans h₁.2 h₂⟩)
            · exact Or.inl (hqU.trans h₁.1 h₂.2)
            · exact Or.inr (Or.inr ⟨h₁.1, h₂.2⟩)
    · intro h
      rcases h with h | h | h
      · exact qrel_mono U e heE h
      · exact Relation.EqvGen.trans x (G.source e) y
          (qrel_mono U e heE h.1)
          (Relation.EqvGen.trans (G.source e) (G.target e) y
            (Relation.EqvGen.rel _ _
              ((edge_rel_insert_iff U e heE (G.source e) (G.target e)).mpr
                (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            (qrel_mono U e heE h.2))
      · exact Relation.EqvGen.trans x (G.target e) y
          (qrel_mono U e heE h.1)
          (Relation.EqvGen.trans (G.target e) (G.source e) y
            (Relation.EqvGen.rel _ _
              ((edge_rel_insert_iff U e heE (G.target e) (G.source e)).mpr
                (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            (qrel_mono U e heE h.2))
  let T : Finset β := E.filter (fun e => e ∈ S)
  let cls : Finset β → α → Finset α := fun U v =>
    V.filter (fun w => Relation.EqvGen (edge_rel U) w v)
  have T_mem_edge (e : β) (he : e ∈ T) :
      e ∈ G.toGraph.edgeSet := by
    have heE : e ∈ E := (Finset.mem_filter.mp (by simpa [T] using he)).1
    simpa [E] using heE
  have T_mem_S (e : β) (he : e ∈ T) : e ∈ S := by
    exact (Finset.mem_filter.mp (by simpa [T] using he)).2
  have qrel_T_iff (x y : α) :
      Relation.EqvGen (edge_rel T) x y ↔
        identifyEndsRel G S x y := by
    change Relation.EqvGen (edge_rel T) x y ↔
      Relation.EqvGen (fun u v => ∃ e ∈ S, G.toGraph.IsLink e u v) x y
    constructor
    · intro h
      induction h with
      | refl x =>
          exact Relation.EqvGen.refl x
      | rel x y hxy =>
          rcases hxy with ⟨e, heT, hlink⟩
          exact Relation.EqvGen.rel x y
            ⟨e, T_mem_S e heT, hlink⟩
      | symm x y h ih =>
          exact Relation.EqvGen.symm x y ih
      | trans x y z h₁ h₂ ih₁ ih₂ =>
          exact Relation.EqvGen.trans x y z ih₁ ih₂
    · intro h
      induction h with
      | refl x =>
          exact Relation.EqvGen.refl x
      | rel x y hxy =>
          rcases hxy with ⟨e, heS, hlink⟩
          have heE : e ∈ G.toGraph.edgeSet := hlink.edge_mem
          have heT : e ∈ T := by
            apply Finset.mem_filter.mpr
            exact ⟨by simpa [E] using heE, heS⟩
          exact Relation.EqvGen.rel x y ⟨e, heT, hlink⟩
      | symm x y h ih =>
          exact Relation.EqvGen.symm x y ih
      | trans x y z h₁ h₂ ih₁ ih₂ =>
          exact Relation.EqvGen.trans x y z ih₁ ih₂
  have edge_map_eq_of_T (e : β) (heT : e ∈ T) :
      identifyEndsMap G S (G.source e) =
        identifyEndsMap G S (G.target e) := by
    exact identifyEndsMap_source_eq_target_of_mem G S e
      ⟨T_mem_edge e heT, T_mem_S e heT⟩
  have qrel_T_map_iff (x y : α) :
      Relation.EqvGen (edge_rel T) x y ↔
        identifyEndsMap G S x = identifyEndsMap G S y := by
    constructor
    · intro h
      induction h with
      | refl x => rfl
      | rel x y hxy =>
          rcases hxy with ⟨e, heT, hlink⟩
          rcases (G.isLink_source_target e (T_mem_edge e heT)).isLink_iff.mp
              hlink with
            ⟨hse, hte⟩ | ⟨hse, hte⟩
          · simpa [hse, hte] using edge_map_eq_of_T e heT
          · simpa [hse, hte] using (edge_map_eq_of_T e heT).symm
      | symm x y h ih => exact ih.symm
      | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro h
      change Quotient.mk _ x = Quotient.mk _ y at h
      apply (qrel_T_iff x y).mpr
      exact @Quotient.exact α
        ⟨identifyEndsRel G S, by
          simpa [identifyEndsRel] using
            (Relation.EqvGen.is_equivalence
              (r := fun u v => ∃ e ∈ S, G.toGraph.IsLink e u v))⟩
        x y h
  have cls_T_eq (v : α) :
      cls T v =
        V.filter (fun w =>
          identifyEndsMap G S w = identifyEndsMap G S v) := by
    ext w
    simp only [cls, Finset.mem_filter, qrel_T_map_iff]
  have good_T :
      ∀ v : α, Finset.sum (cls T v) d = 0 := by
    intro v
    rw [cls_T_eq v]
    exact fiber_balance v
  have cls_eq_of_qrel (U : Finset β) {v w : α}
      (h : Relation.EqvGen (edge_rel U) v w) :
      cls U v = cls U w := by
    ext z
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hzv⟩
      exact ⟨hz, Relation.EqvGen.trans _ _ _ hzv h⟩
    · rintro ⟨hz, hzw⟩
      exact ⟨hz, Relation.EqvGen.trans _ _ _ hzw
        (Relation.EqvGen.symm _ _ h)⟩
  have cls_insert_same (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) {v : α}
      (hst : Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      cls (insert e U) v = cls U v := by
    ext w
    simp only [cls, Finset.mem_filter]
    rw [qrel_insert_iff U e heE w v]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact ⟨hw, hq⟩
      · exact ⟨hw, Relation.EqvGen.trans _ _ _ hq.1
          (Relation.EqvGen.trans _ _ _ hst hq.2)⟩
      · exact ⟨hw, Relation.EqvGen.trans _ _ _ hq.1
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hst) hq.2)⟩
    · rintro ⟨hw, hq⟩
      exact ⟨hw, Or.inl hq⟩
  have cls_insert_source (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet)
      (hst : ¬ Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      cls (insert e U) (G.source e) =
        cls U (G.source e) ∪ cls U (G.target e) := by
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_union]
    rw [qrel_insert_iff U e heE w (G.source e)]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact Or.inl ⟨hw, hq⟩
      · exact Or.inl ⟨hw, hq.1⟩
      · exact Or.inr ⟨hw, hq.1⟩
    · intro h
      rcases h with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact
          ⟨h.1, Or.inr (Or.inr ⟨h.2, Relation.EqvGen.refl _⟩)⟩
  have cls_insert_target (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet)
      (hst : ¬ Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      cls (insert e U) (G.target e) =
        cls U (G.source e) ∪ cls U (G.target e) := by
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_union]
    rw [qrel_insert_iff U e heE w (G.target e)]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact Or.inr ⟨hw, hq⟩
      · exact Or.inl ⟨hw, hq.1⟩
      · exact Or.inr ⟨hw, hq.1⟩
    · intro h
      rcases h with h | h
      · exact
          ⟨h.1, Or.inr (Or.inl ⟨h.2, Relation.EqvGen.refl _⟩)⟩
      · exact ⟨h.1, Or.inl h.2⟩
  have cls_insert_other (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) {v : α}
      (hvs : ¬ Relation.EqvGen (edge_rel U) v (G.source e))
      (hvt : ¬ Relation.EqvGen (edge_rel U) v (G.target e)) :
      cls (insert e U) v = cls U v := by
    ext w
    simp only [cls, Finset.mem_filter]
    rw [qrel_insert_iff U e heE w v]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact ⟨hw, hq⟩
      · exact False.elim (hvt (Relation.EqvGen.symm _ _ hq.2))
      · exact False.elim (hvs (Relation.EqvGen.symm _ _ hq.2))
    · rintro ⟨hw, hq⟩
      exact ⟨hw, Or.inl hq⟩
  have cls_disjoint (U : Finset β) (e : β)
      (hst : ¬ Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      Disjoint (cls U (G.source e)) (cls U (G.target e)) := by
    refine Finset.disjoint_left.2 ?_
    intro w hws hwt
    simp only [cls, Finset.mem_filter] at hws hwt
    exact hst (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hws.2) hwt.2)
  have qrel_empty (x y : α)
      (h : Relation.EqvGen (edge_rel (∅ : Finset β)) x y) : x = y := by
    induction h with
    | refl x => rfl
    | rel x y hxy =>
        have hfalse : False := by
          simp [edge_rel] at hxy
        exact hfalse.elim
    | symm x y h ih => exact ih.symm
    | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  have source_mem_V (e : β) (heE : e ∈ G.toGraph.edgeSet) :
      G.source e ∈ V := by
    have hv := (G.isLink_source_target e heE).left_mem
    simpa [V] using hv
  have target_mem_V (e : β) (heE : e ∈ G.toGraph.edgeSet) :
      G.target e ∈ V := by
    have hv := (G.isLink_source_target e heE).right_mem
    simpa [V] using hv
  have sum_if_eq (C : Finset α) (x : α) (a : A) :
      Finset.sum C (fun y => if y = x then a else 0) =
        if x ∈ C then a else 0 := by
    by_cases hx : x ∈ C
    · rw [Finset.sum_eq_single x]
      · simp [hx]
      · intro y hy hyx
        simp [hyx]
      · intro hx'
        exact (hx' hx).elim
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro y hy
      have hyx : y ≠ x := by
        intro hxy
        apply hx
        simpa [hxy] using hy
      simp [hyx]
  have balance_induction :
      ∀ (U : Finset β),
        (∀ e ∈ U, e ∈ E) →
        ∀ r : α → A,
          (∀ v : α, Finset.sum (cls U v) r = 0) →
          (∀ v : α, v ∉ V → r v = 0) →
          ∃ h : β → A,
            (∀ e, e ∉ U → h e = 0) ∧
              (∀ v : α, flow_divergence G h v = -r v) := by
    let P : Finset β → Prop := fun U =>
      (∀ e ∈ U, e ∈ E) →
        ∀ r : α → A,
          (∀ v : α, Finset.sum (cls U v) r = 0) →
          (∀ v : α, v ∉ V → r v = 0) →
          ∃ h : β → A,
            (∀ e, e ∉ U → h e = 0) ∧
              (∀ v : α, flow_divergence G h v = -r v)
    have hP : ∀ U : Finset β, P U := by
      intro U
      refine Finset.eraseInduction (p := P) ?_ U
      intro U ih
      dsimp [P]
      by_cases hempty : U = ∅
      · subst U
        intro hUE r hgood hsupport
        let h : β → A := 0
        refine ⟨h, ?_, ?_⟩
        · intro e he
          simp [h]
        · intro v
          have hr : r v = 0 := by
            by_cases hv : v ∈ V
            · have hcls : cls (∅ : Finset β) v = {v} := by
                ext w
                simp only [cls, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hw, hq⟩
                  exact qrel_empty w v hq
                · intro hw
                  subst w
                  exact ⟨hv, Relation.EqvGen.refl v⟩
              have hz := hgood v
              rw [hcls] at hz
              calc
                r v = Finset.sum ({v} : Finset α) r := by
                  rw [show ({v} : Finset α) = insert v (∅ : Finset α) by simp]
                  rw [Finset.sum_insert (by simp)]
                  simp
                _ = 0 := hz
            · exact hsupport v hv
          simp [h, flow_divergence, hr]
      · intro hUE r hgood hsupport
        obtain ⟨e, heU⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have heE : e ∈ G.toGraph.edgeSet := by
          simpa [E] using hUE e heU
        have hUE0 : ∀ e' ∈ U.erase e, e' ∈ E := by
          intro e' he'
          exact hUE e' (Finset.mem_of_mem_erase he')
        have hst_or :
            Relation.EqvGen (edge_rel (U.erase e)) (G.source e) (G.target e) ∨
              ¬ Relation.EqvGen (edge_rel (U.erase e))
                (G.source e) (G.target e) := by
          exact Classical.em _
        let b : A := Finset.sum (cls (U.erase e) (G.source e)) r
        let a : A :=
          if Relation.EqvGen (edge_rel (U.erase e)) (G.source e) (G.target e)
          then 0 else -b
        let r' : α → A := fun v =>
          r v + (if v = G.source e then a else 0) -
            (if v = G.target e then a else 0)
        have hgood' :
            ∀ v : α, Finset.sum (cls (U.erase e) v) r' = 0 := by
          intro v
          rcases hst_or with hst | hst
          · have hclass : cls U v = cls (U.erase e) v := by
              calc
                cls U v = cls (insert e (U.erase e)) v := by
                  rw [Finset.insert_erase heU]
                _ = cls (U.erase e) v :=
                  cls_insert_same (U.erase e) e heE hst
            rw [← hclass]
            simpa [r', a, hst] using hgood v
          · by_cases hvs :
                Relation.EqvGen (edge_rel (U.erase e)) v (G.source e)
            · have hclass_v :
                  cls (U.erase e) v = cls (U.erase e) (G.source e) :=
                cls_eq_of_qrel (U.erase e) hvs
              have hclass_s :
                  cls U (G.source e) =
                    cls (U.erase e) (G.source e) ∪
                      cls (U.erase e) (G.target e) := by
                calc
                  cls U (G.source e) =
                      cls (insert e (U.erase e)) (G.source e) := by
                    rw [Finset.insert_erase heU]
                  _ = _ := cls_insert_source (U.erase e) e heE hst
              have hdis := cls_disjoint (U.erase e) e hst
              have hsum_union :
                  Finset.sum (cls (U.erase e) (G.source e)) r +
                      Finset.sum (cls (U.erase e) (G.target e)) r = 0 := by
                rw [← Finset.sum_union hdis, ← hclass_s]
                exact hgood (G.source e)
              have htarget_sum :
                  Finset.sum (cls (U.erase e) (G.target e)) r = -b := by
                exact eq_neg_of_add_eq_zero_right (by simpa [b] using hsum_union)
              have hsource_mem :
                  G.source e ∈ cls (U.erase e) (G.source e) := by
                simp only [cls, Finset.mem_filter]
                exact ⟨source_mem_V e heE, Relation.EqvGen.refl _⟩
              have htarget_not :
                  G.target e ∉ cls (U.erase e) (G.source e) := by
                intro ht
                simp only [cls, Finset.mem_filter] at ht
                exact hst (Relation.EqvGen.symm _ _ ht.2)
              have hsum_source :
                  Finset.sum (cls (U.erase e) (G.source e)) r' = 0 := by
                calc
                  Finset.sum (cls (U.erase e) (G.source e)) r' =
                      Finset.sum (cls (U.erase e) (G.source e)) r +
                        Finset.sum (cls (U.erase e) (G.source e))
                          (fun w => if w = G.source e then a else 0) -
                        Finset.sum (cls (U.erase e) (G.source e))
                          (fun w => if w = G.target e then a else 0) := by
                    simp only [r']
                    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                  _ = 0 := by
                    rw [sum_if_eq, sum_if_eq]
                    simp [b, a, hst, hsource_mem, htarget_not]
              rw [hclass_v]
              exact hsum_source
            · by_cases hvt :
                  Relation.EqvGen (edge_rel (U.erase e)) v (G.target e)
              · have hclass_v :
                    cls (U.erase e) v = cls (U.erase e) (G.target e) :=
                  cls_eq_of_qrel (U.erase e) hvt
                have hclass_t :
                    cls U (G.target e) =
                      cls (U.erase e) (G.source e) ∪
                        cls (U.erase e) (G.target e) := by
                  calc
                    cls U (G.target e) =
                        cls (insert e (U.erase e)) (G.target e) := by
                      rw [Finset.insert_erase heU]
                    _ = _ := cls_insert_target (U.erase e) e heE hst
                have hdis := cls_disjoint (U.erase e) e hst
                have hsum_union :
                    Finset.sum (cls (U.erase e) (G.source e)) r +
                        Finset.sum (cls (U.erase e) (G.target e)) r = 0 := by
                  rw [← Finset.sum_union hdis, ← hclass_t]
                  exact hgood (G.target e)
                have htarget_sum :
                    Finset.sum (cls (U.erase e) (G.target e)) r = -b := by
                  exact eq_neg_of_add_eq_zero_right
                    (by simpa [b] using hsum_union)
                have hsource_not :
                    G.source e ∉ cls (U.erase e) (G.target e) := by
                  intro hs
                  simp only [cls, Finset.mem_filter] at hs
                  exact hst hs.2
                have htarget_mem :
                    G.target e ∈ cls (U.erase e) (G.target e) := by
                  simp only [cls, Finset.mem_filter]
                  exact ⟨target_mem_V e heE, Relation.EqvGen.refl _⟩
                have hsum_target :
                    Finset.sum (cls (U.erase e) (G.target e)) r' = 0 := by
                  calc
                    Finset.sum (cls (U.erase e) (G.target e)) r' =
                        Finset.sum (cls (U.erase e) (G.target e)) r +
                          Finset.sum (cls (U.erase e) (G.target e))
                            (fun w => if w = G.source e then a else 0) -
                          Finset.sum (cls (U.erase e) (G.target e))
                            (fun w => if w = G.target e then a else 0) := by
                      simp only [r']
                      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                    _ = 0 := by
                      rw [sum_if_eq, sum_if_eq]
                      simp [b, a, hst, hsource_not, htarget_mem,
                        htarget_sum]
                rw [hclass_v]
                exact hsum_target
              · have hclass_other :
                    cls U v = cls (U.erase e) v := by
                  calc
                    cls U v = cls (insert e (U.erase e)) v := by
                      rw [Finset.insert_erase heU]
                    _ = cls (U.erase e) v :=
                      cls_insert_other (U.erase e) e heE hvs hvt
                have hsum_same :
                    Finset.sum (cls (U.erase e) v) r' =
                      Finset.sum (cls (U.erase e) v) r := by
                  apply Finset.sum_congr rfl
                  intro w hw
                  simp only [cls, Finset.mem_filter] at hw
                  have hws : w ≠ G.source e := by
                    intro hws
                    apply hvs
                    subst w
                    exact Relation.EqvGen.symm _ _ hw.2
                  have hwt : w ≠ G.target e := by
                    intro hwt
                    apply hvt
                    subst w
                    exact Relation.EqvGen.symm _ _ hw.2
                  simp [r', hws, hwt]
                rw [hsum_same, ← hclass_other]
                exact hgood v
        have hsupport' : ∀ v : α, v ∉ V → r' v = 0 := by
          intro v hv
          have hvs : v ≠ G.source e := by
            intro hvs
            apply hv
            simpa [hvs] using source_mem_V e heE
          have hvt : v ≠ G.target e := by
            intro hvt
            apply hv
            simpa [hvt] using target_mem_V e heE
          simp [r', hvs, hvt, hsupport v hv]
        have ih' := ih e heU
        dsimp [P] at ih'
        rcases ih' hUE0 r' hgood' hsupport' with
          ⟨hrest, hrest_support, hrest_div⟩
        let h : β → A := fun x =>
          hrest x + Function.update (0 : β → A) e a x
        have hsupport_final : ∀ e', e' ∉ U → h e' = 0 := by
          intro e' he'
          have hne : e' ≠ e := by
            intro heq
            apply he'
            simpa [heq] using heU
          have hnoterase : e' ∉ U.erase e := by
            intro heerase
            exact he' (Finset.mem_of_mem_erase heerase)
          simp [h, hne, hrest_support e' hnoterase]
        have hdiv_final : ∀ v : α, flow_divergence G h v = -r v := by
          intro v
          have hdivh :
              flow_divergence G h v =
                flow_divergence G hrest v +
                  (if G.source e = v then a else 0) -
                    (if G.target e = v then a else 0) := by
            dsimp [h]
            rw [div_add hrest (Function.update (0 : β → A) e a) v]
            rw [div_update e a heE v]
            simp only [sub_eq_add_neg]
            ac_rfl
          rw [hdivh, hrest_div v]
          rcases hst_or with hst | hst
          · simp [r', a, hst]
          · by_cases hvs : v = G.source e <;>
              by_cases hvt : v = G.target e <;>
              simp [r', a, hst, hvs, hvt, eq_comm, sub_eq_add_neg,
                add_assoc, add_comm, add_left_comm]
        exact ⟨h, hsupport_final, hdiv_final⟩
    intro U
    exact hP U
  have d_zero_of_not_mem (v : α) (hv : v ∉ V) : d v = 0 := by
    have hvV : v ∉ G.toGraph.vertexSet := by
      intro hvv
      apply hv
      simpa [V] using hvv
    have hout_empty : outStar G v = ∅ := by
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet ∧ G.source e = v := by
          simpa [outStar] using he
        have hv' : v ∈ G.toGraph.vertexSet := by
          simpa [he'.2] using (G.isLink_source_target e he'.1).left_mem
        exact (hvV hv').elim
      · simp
    have hin_empty : inStar G v = ∅ := by
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet ∧ G.target e = v := by
          simpa [inStar] using he
        have hv' : v ∈ G.toGraph.vertexSet := by
          simpa [he'.2] using (G.isLink_source_target e he'.1).right_mem
        exact (hvV hv').elim
      · simp
    have hout_fin :
        Set.Finite.toFinset (finite_outStar G v) = ∅ := by
      ext e
      simp [hout_empty]
    have hin_fin :
        Set.Finite.toFinset (finite_inStar G v) = ∅ := by
      ext e
      simp [hin_empty]
    simp [d, flow_divergence, hout_fin, hin_fin]
  have hT_edge : ∀ e ∈ T, e ∈ E := by
    intro e he
    exact (Finset.mem_filter.mp (by simpa [T] using he)).1
  obtain ⟨h, hh_support, hh_div⟩ :=
    balance_induction T hT_edge d good_T
      (fun v hv => d_zero_of_not_mem v hv)
  let g : β → A := fun e => f0 e + h e
  have hg_agree :
      ∀ e ∈ G.toGraph.edgeSet \ S, g e = f e := by
    intro e he
    have heS : e ∉ S := he.2
    have heT : e ∉ T := by
      intro heT
      exact heS (T_mem_S e heT)
    simp [g, f0, heS, hh_support e heT]
  have hg_div : ∀ v : α, flow_divergence G g v = 0 := by
    intro v
    change flow_divergence G (fun e => f0 e + h e) v = 0
    rw [div_add f0 h v, hh_div v]
    simp [d]
  exact ⟨g, hg_agree, hg_div⟩

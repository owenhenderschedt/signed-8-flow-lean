-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every root vertex u : α,
every vertex set U ⊆ α, and every edge set H ⊆ β, assume the following.

- U is nonempty and u ∉ U.
- H consists of actual edges of G, and every e ∈ H has both G.source(e) and G.target(e) in U. The
endpoint region is explicitly closed under the contracted edges: for every e ∈ H, G.source(e) ∈ U if
and only if G.target(e) ∈ U. Also H ∩ incidentEdges(G, u) = ∅.
- For every v ∈ U, the H-incidence number, namely the number of edges of H counted once at their
source and once at their target,
  |{e ∈ H : G.source(e) = v}| + |{e ∈ H : G.target(e) = v}|,
  is even. Thus a loop contributes twice to this incidence number.
- Let Ḡ = contractEdgeSet(G, H). There is a quotient vertex w of Ḡ such that identifyEndsMap(G,
H)(v) = w for every v ∈ U. Write ū = identifyEndsMap(G, H)(u).
- A function a : β → ZMod 2 is a ZMod 2-flow on Ḡ, namely IsAFlow(Ḡ, a), and its support avoids
both relevant quotient-side incident sets:
  incidentEdges(Ḡ, ū) ∩ support(a) = ∅
  and
  incidentEdges(Ḡ, w) ∩ support(a) = ∅.

Define a⁺ : β → ZMod 2 by a⁺(e) = 1 for e ∈ H and a⁺(e) = a(e) for e ∉ H. Then a⁺ is a ZMod 2-flow
on G, namely IsAFlow(G, a⁺), and it retains the exact root support avoidance
incidentEdges(G, u) ∩ support(a⁺) = ∅.
-/
lemma pathUnion_extend_one {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (U : Set α) (H : Set β)
    (hU_nonempty : U.Nonempty) (hu_not_mem_U : u ∉ U)
    (hH_edges : ∀ e ∈ H, e ∈ G.toGraph.edgeSet)
    (hH_ends :
      ∀ e ∈ H,
        G.source e ∈ U ∧ G.target e ∈ U)
    (hH_closed :
      ∀ e ∈ H, G.source e ∈ U ↔ G.target e ∈ U)
    (hH_root : H ∩ incidentEdges G u = ∅)
    (hH_even :
      ∀ v ∈ U,
        Even
          ((H ∩ {e : β | G.source e = v}).ncard +
            (H ∩ {e : β | G.target e = v}).ncard))
    (w : (contractEdgeSet G H).toGraph.vertexSet)
    (hw : ∀ v ∈ U, identifyEndsMap G H v = w.1)
    (a : β → ZMod 2)
    (hflow : IsAFlow (contractEdgeSet G H) a)
    (hroot_u :
    incidentEdges (contractEdgeSet G H) (identifyEndsMap G H u) ∩
        support a = ∅)
    (hroot_w :
      incidentEdges (contractEdgeSet G H) w.1 ∩ support a = ∅) :
    letI : DecidablePred (fun e : β => e ∈ H) := Classical.decPred _
    IsAFlow G
        (fun e => if e ∈ H then (1 : ZMod 2) else a e) ∧
      incidentEdges G u ∩
          support (fun e => if e ∈ H then (1 : ZMod 2) else a e) =
        ∅ := by
  classical
  let fplus : β → ZMod 2 := fun e => if e ∈ H then (1 : ZMod 2) else a e
  change IsAFlow G fplus ∧ incidentEdges G u ∩ support fplus = ∅
  have hH_finite : H.Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact hH_edges e he
  have hfiber :
      ∀ v : α, identifyEndsMap G H v = w.1 ↔ v ∈ U :=
    identifyEndsMap_fiber_eq_of_closed G H U w.1 hU_nonempty hH_closed hw
  have hstar_out :
      outStar (contractEdgeSet G H) w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ U} :=
    contractEdgeSet_outStar_eq_of_fiber G H U w.1
      hU_nonempty hH_closed hw
  have hstar_in :
      inStar (contractEdgeSet G H) w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ U} :=
    contractEdgeSet_inStar_eq_of_fiber G H U w.1
      hU_nonempty hH_closed hw
  have hHout_finite (v : α) :
      (H ∩ {e : β | G.source e = v}).Finite := by
    apply hH_finite.subset
    intro e he
    exact he.1
  have hHin_finite (v : α) :
      (H ∩ {e : β | G.target e = v}).Finite := by
    apply hH_finite.subset
    intro e he
    exact he.1
  have hRetout_finite (v : α) :
      ({e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v}).Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact he.1
  have hRetin_finite (v : α) :
      ({e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v}).Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact he.1
  have hout_decomp (v : α) :
      outStar G v =
        (H ∩ {e : β | G.source e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
    ext e
    rw [mem_outStar]
    constructor
    · intro he
      by_cases heH : e ∈ H
      · exact Or.inl ⟨heH, he.2⟩
      · exact Or.inr ⟨he.1, heH, he.2⟩
    · intro he
      rcases he with he | he
      · exact ⟨hH_edges e he.1, he.2⟩
      · exact ⟨he.1, he.2.2⟩
  have hin_decomp (v : α) :
      inStar G v =
        (H ∩ {e : β | G.target e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
    ext e
    rw [mem_inStar]
    constructor
    · intro he
      by_cases heH : e ∈ H
      · exact Or.inl ⟨heH, he.2⟩
      · exact Or.inr ⟨he.1, heH, he.2⟩
    · intro he
      rcases he with he | he
      · exact ⟨hH_edges e he.1, he.2⟩
      · exact ⟨he.1, he.2.2⟩
  have hout_finset (v : α) :
      (finite_outStar G v).toFinset =
        (hHout_finite v).toFinset ∪ (hRetout_finite v).toFinset := by
    ext e
    have hset :
        e ∈ outStar G v ↔
          e ∈ H ∩ {e : β | G.source e = v} ∨
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
      change e ∈ outStar G v ↔
        e ∈ (H ∩ {e : β | G.source e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v}
      exact (Set.ext_iff.mp (hout_decomp v) e)
    simpa only [Set.Finite.mem_toFinset, Finset.mem_union] using
      hset
  have hin_finset (v : α) :
      (finite_inStar G v).toFinset =
        (hHin_finite v).toFinset ∪ (hRetin_finite v).toFinset := by
    ext e
    have hset :
        e ∈ inStar G v ↔
          e ∈ H ∩ {e : β | G.target e = v} ∨
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
      change e ∈ inStar G v ↔
        e ∈ (H ∩ {e : β | G.target e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v}
      exact (Set.ext_iff.mp (hin_decomp v) e)
    simpa only [Set.Finite.mem_toFinset, Finset.mem_union] using
      hset
  have hout_disjoint (v : α) :
      Disjoint (hHout_finite v).toFinset (hRetout_finite v).toFinset := by
    refine Finset.disjoint_left.2 ?_
    intro e heH heRet
    have heH' : e ∈ H ∩ {e : β | G.source e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heH
    have heRet' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heRet
    exact heRet'.2.1 heH'.1
  have hin_disjoint (v : α) :
      Disjoint (hHin_finite v).toFinset (hRetin_finite v).toFinset := by
    refine Finset.disjoint_left.2 ?_
    intro e heH heRet
    have heH' : e ∈ H ∩ {e : β | G.target e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heH
    have heRet' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heRet
    exact heRet'.2.1 heH'.1
  have hzero_out {v : α} (hv : v ∈ U) {e : β}
      (he : e ∈ outStar G v) (heH : e ∉ H) : a e = 0 := by
    have he' : e ∈ G.toGraph.edgeSet ∧ G.source e = v :=
      (mem_outStar G v e).mp he
    have hebar : e ∈ outStar (contractEdgeSet G H) w.1 := by
      rw [hstar_out]
      exact ⟨he'.1, heH, by simpa [he'.2] using hv⟩
    have hebar' :
        e ∈ (contractEdgeSet G H).toGraph.edgeSet ∧
          (contractEdgeSet G H).source e = w.1 :=
      (mem_outStar (contractEdgeSet G H) w.1 e).mp hebar
    have hinc : e ∈ incidentEdges (contractEdgeSet G H) w.1 := by
      change ∃ y, (contractEdgeSet G H).toGraph.IsLink e w.1 y
      refine ⟨(contractEdgeSet G H).target e, ?_⟩
      have hlink :=
        (contractEdgeSet G H).isLink_source_target e hebar'.1
      simpa [hebar'.2] using hlink
    have hnot : e ∉ support a := by
      intro hea
      have heint :
          e ∈ incidentEdges (contractEdgeSet G H) w.1 ∩ support a :=
        ⟨hinc, hea⟩
      rw [hroot_w] at heint
      exact heint.elim
    by_contra hne
    apply hnot
    change a e ≠ 0
    exact hne
  have hzero_in {v : α} (hv : v ∈ U) {e : β}
      (he : e ∈ inStar G v) (heH : e ∉ H) : a e = 0 := by
    have he' : e ∈ G.toGraph.edgeSet ∧ G.target e = v :=
      (mem_inStar G v e).mp he
    have hebar : e ∈ inStar (contractEdgeSet G H) w.1 := by
      rw [hstar_in]
      exact ⟨he'.1, heH, by simpa [he'.2] using hv⟩
    have hebar' :
        e ∈ (contractEdgeSet G H).toGraph.edgeSet ∧
          (contractEdgeSet G H).target e = w.1 :=
      (mem_inStar (contractEdgeSet G H) w.1 e).mp hebar
    have hinc : e ∈ incidentEdges (contractEdgeSet G H) w.1 := by
      change ∃ y, (contractEdgeSet G H).toGraph.IsLink e w.1 y
      refine ⟨(contractEdgeSet G H).source e, ?_⟩
      have hlink :=
        (contractEdgeSet G H).isLink_source_target e hebar'.1
      simpa [hebar'.2] using hlink.symm
    have hnot : e ∉ support a := by
      intro hea
      have heint :
          e ∈ incidentEdges (contractEdgeSet G H) w.1 ∩ support a :=
        ⟨hinc, hea⟩
      rw [hroot_w] at heint
      exact heint.elim
    by_contra hne
    apply hnot
    change a e ≠ 0
    exact hne
  have hsum_Hout (v : α) :
      Finset.sum (hHout_finite v).toFinset fplus =
        (hHout_finite v).toFinset.card • (1 : ZMod 2) := by
    calc
      Finset.sum (hHout_finite v).toFinset fplus =
          Finset.sum (hHout_finite v).toFinset
            (fun _ : β => (1 : ZMod 2)) := by
        apply Finset.sum_congr rfl
        intro e he
        have he' : e ∈ H ∩ {e : β | G.source e = v} := by
          simpa only [Set.Finite.mem_toFinset] using he
        simp [fplus, he'.1]
      _ = (hHout_finite v).toFinset.card • (1 : ZMod 2) := by
        exact Finset.sum_const (s := (hHout_finite v).toFinset)
          (b := (1 : ZMod 2))
  have hsum_Hin (v : α) :
      Finset.sum (hHin_finite v).toFinset fplus =
        (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
    calc
      Finset.sum (hHin_finite v).toFinset fplus =
          Finset.sum (hHin_finite v).toFinset
            (fun _ : β => (1 : ZMod 2)) := by
        apply Finset.sum_congr rfl
        intro e he
        have he' : e ∈ H ∩ {e : β | G.target e = v} := by
          simpa only [Set.Finite.mem_toFinset] using he
        simp [fplus, he'.1]
      _ = (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
        exact Finset.sum_const (s := (hHin_finite v).toFinset)
          (b := (1 : ZMod 2))
  have hsum_Rout (v : α) (hv : v ∈ U) :
      Finset.sum (hRetout_finite v).toFinset fplus = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have he' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
      simpa only [Set.Finite.mem_toFinset] using he
    have heout : e ∈ outStar G v :=
      (mem_outStar G v e).mpr ⟨he'.1, he'.2.2⟩
    have hezero : a e = 0 := hzero_out hv heout he'.2.1
    simp [he'.2.1, hezero]
  have hsum_Rin (v : α) (hv : v ∈ U) :
      Finset.sum (hRetin_finite v).toFinset fplus = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have he' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
      simpa only [Set.Finite.mem_toFinset] using he
    have hein : e ∈ inStar G v :=
      (mem_inStar G v e).mpr ⟨he'.1, he'.2.2⟩
    have hezero : a e = 0 := hzero_in hv hein he'.2.1
    simp [he'.2.1, hezero]
  have hsum_out_decomp (v : α) :
      Finset.sum (finite_outStar G v).toFinset fplus =
        Finset.sum (hHout_finite v).toFinset fplus +
          Finset.sum (hRetout_finite v).toFinset fplus := by
    calc
      Finset.sum (finite_outStar G v).toFinset fplus =
          Finset.sum
            ((hHout_finite v).toFinset ∪ (hRetout_finite v).toFinset) fplus := by
        rw [hout_finset v]
      _ = Finset.sum (hHout_finite v).toFinset fplus +
          Finset.sum (hRetout_finite v).toFinset fplus :=
        Finset.sum_union (hout_disjoint v)
  have hsum_in_decomp (v : α) :
      Finset.sum (finite_inStar G v).toFinset fplus =
        Finset.sum (hHin_finite v).toFinset fplus +
          Finset.sum (hRetin_finite v).toFinset fplus := by
    calc
      Finset.sum (finite_inStar G v).toFinset fplus =
          Finset.sum
            ((hHin_finite v).toFinset ∪ (hRetin_finite v).toFinset) fplus := by
        rw [hin_finset v]
      _ = Finset.sum (hHin_finite v).toFinset fplus +
          Finset.sum (hRetin_finite v).toFinset fplus :=
        Finset.sum_union (hin_disjoint v)
  have hsum_out (v : α) (hv : v ∈ U) :
      Finset.sum (finite_outStar G v).toFinset fplus =
        (hHout_finite v).toFinset.card • (1 : ZMod 2) := by
    rw [hsum_out_decomp, hsum_Hout, hsum_Rout v hv, add_zero]
  have hsum_in (v : α) (hv : v ∈ U) :
      Finset.sum (finite_inStar G v).toFinset fplus =
        (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
    rw [hsum_in_decomp, hsum_Hin, hsum_Rin v hv, add_zero]
  have hU_even_cards (v : α) (hv : v ∈ U) :
      Even ((hHout_finite v).toFinset.card +
        (hHin_finite v).toFinset.card) := by
    have hout_ncard :=
      Set.ncard_eq_toFinset_card
        (H ∩ {e : β | G.source e = v}) (hHout_finite v)
    have hin_ncard :=
      Set.ncard_eq_toFinset_card
        (H ∩ {e : β | G.target e = v}) (hHin_finite v)
    rw [← hout_ncard, ← hin_ncard]
    exact hH_even v hv
  have hU_card_sum_zero (v : α) (hv : v ∈ U) :
      (hHout_finite v).toFinset.card • (1 : ZMod 2) +
          (hHin_finite v).toFinset.card • (1 : ZMod 2) = 0 := by
    have hcast :
        (((hHout_finite v).toFinset.card +
          (hHin_finite v).toFinset.card : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff_even).2 (hU_even_cards v hv)
    calc
      (hHout_finite v).toFinset.card • (1 : ZMod 2) +
          (hHin_finite v).toFinset.card • (1 : ZMod 2) =
          ((hHout_finite v).toFinset.card +
            (hHin_finite v).toFinset.card) • (1 : ZMod 2) := by
        rw [add_nsmul]
      _ = (((hHout_finite v).toFinset.card +
          (hHin_finite v).toFinset.card : ℕ) : ZMod 2) :=
        Nat.smul_one_eq_cast _
      _ = 0 := hcast
  have hU_card_eq (v : α) (hv : v ∈ U) :
      (hHout_finite v).toFinset.card • (1 : ZMod 2) =
        (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
    calc
      (hHout_finite v).toFinset.card • (1 : ZMod 2) =
          -((hHin_finite v).toFinset.card • (1 : ZMod 2)) :=
        eq_neg_of_add_eq_zero_left (hU_card_sum_zero v hv)
      _ = (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
        exact ZMod.neg_eq_self_mod_two _
  have hsingleton_closed {v : α} (hv : v ∉ U) :
      ∀ e ∈ H,
        G.source e ∈ ({v} : Set α) ↔ G.target e ∈ ({v} : Set α) := by
    intro e he
    have hsource_not : G.source e ∉ ({v} : Set α) := by
      intro hsource
      apply hv
      have hsource_eq : G.source e = v := by simpa using hsource
      simpa [hsource_eq] using (hH_ends e he).1
    have htarget_not : G.target e ∉ ({v} : Set α) := by
      intro htarget
      apply hv
      have htarget_eq : G.target e = v := by simpa using htarget
      simpa [htarget_eq] using (hH_ends e he).2
    exact ⟨fun hsource => (hsource_not hsource).elim,
      fun htarget => (htarget_not htarget).elim⟩
  have hflow_plus : IsAFlow G fplus := by
    unfold IsAFlow
    intro v
    by_cases hv : v ∈ U
    · calc
        Finset.sum (finite_outStar G v).toFinset fplus =
            (hHout_finite v).toFinset.card • (1 : ZMod 2) :=
          hsum_out v hv
        _ = (hHin_finite v).toFinset.card • (1 : ZMod 2) :=
          hU_card_eq v hv
        _ = Finset.sum (finite_inStar G v).toFinset fplus :=
          (hsum_in v hv).symm
    · have hsingleton_nonempty : ({v} : Set α).Nonempty := by
        exact ⟨v, by simp⟩
      have hsingleton_w :
          ∀ x ∈ ({v} : Set α), identifyEndsMap G H x =
            identifyEndsMap G H v := by
        intro x hx
        have hxv : x = v := by simpa using hx
        rw [hxv]
      have hsingle_out :
          outStar (contractEdgeSet G H) (identifyEndsMap G H v) =
            outStar G v := by
        rw [contractEdgeSet_outStar_eq_of_fiber G H ({v} : Set α)
          (identifyEndsMap G H v) hsingleton_nonempty
          (hsingleton_closed hv) hsingleton_w]
        ext e
        constructor
        · intro he
          have hsource : G.source e = v := by simpa using he.2.2
          exact (mem_outStar G v e).mpr ⟨he.1, hsource⟩
        · intro he
          have he' : e ∈ G.toGraph.edgeSet ∧ G.source e = v :=
            (mem_outStar G v e).mp he
          have heH : e ∉ H := by
            intro heH
            apply hv
            have hsourceU := (hH_ends e heH).1
            rw [he'.2] at hsourceU
            exact hsourceU
          exact ⟨he'.1, heH, by simp [he'.2]⟩
      have hsingle_in :
          inStar (contractEdgeSet G H) (identifyEndsMap G H v) =
            inStar G v := by
        rw [contractEdgeSet_inStar_eq_of_fiber G H ({v} : Set α)
          (identifyEndsMap G H v) hsingleton_nonempty
          (hsingleton_closed hv) hsingleton_w]
        ext e
        constructor
        · intro he
          have htarget : G.target e = v := by simpa using he.2.2
          exact (mem_inStar G v e).mpr ⟨he.1, htarget⟩
        · intro he
          have he' : e ∈ G.toGraph.edgeSet ∧ G.target e = v :=
            (mem_inStar G v e).mp he
          have heH : e ∉ H := by
            intro heH
            apply hv
            have htargetU := (hH_ends e heH).2
            rw [he'.2] at htargetU
            exact htargetU
          exact ⟨he'.1, heH, by simp [he'.2]⟩
      have hsingle_out_fin :
          (finite_outStar (contractEdgeSet G H)
            (identifyEndsMap G H v)).toFinset =
            (finite_outStar G v).toFinset := by
        ext e
        have hset :
            e ∈ outStar (contractEdgeSet G H) (identifyEndsMap G H v) ↔
              e ∈ outStar G v := by
          exact Set.ext_iff.mp hsingle_out e
        simpa only [Set.Finite.mem_toFinset] using
          hset
      have hsingle_in_fin :
          (finite_inStar (contractEdgeSet G H)
            (identifyEndsMap G H v)).toFinset =
            (finite_inStar G v).toFinset := by
        ext e
        have hset :
            e ∈ inStar (contractEdgeSet G H) (identifyEndsMap G H v) ↔
              e ∈ inStar G v := by
          exact Set.ext_iff.mp hsingle_in e
        simpa only [Set.Finite.mem_toFinset] using
          hset
      have hplus_out_eq_a :
          Finset.sum (finite_outStar G v).toFinset fplus =
            Finset.sum (finite_outStar G v).toFinset a := by
        apply Finset.sum_congr rfl
        intro e he
        have heout : e ∈ outStar G v := by
          simpa only [Set.Finite.mem_toFinset] using he
        have he' := (mem_outStar G v e).mp heout
        have heH : e ∉ H := by
          intro heH
          apply hv
          simpa [he'.2] using (hH_ends e heH).1
        simp [fplus, heH]
      have hplus_in_eq_a :
          Finset.sum (finite_inStar G v).toFinset fplus =
            Finset.sum (finite_inStar G v).toFinset a := by
        apply Finset.sum_congr rfl
        intro e he
        have hein : e ∈ inStar G v := by
          simpa only [Set.Finite.mem_toFinset] using he
        have he' := (mem_inStar G v e).mp hein
        have heH : e ∉ H := by
          intro heH
          apply hv
          simpa [he'.2] using (hH_ends e heH).2
        simp [fplus, heH]
      have hquot_flow := hflow (identifyEndsMap G H v)
      rw [hsingle_out_fin, hsingle_in_fin] at hquot_flow
      calc
        Finset.sum (finite_outStar G v).toFinset fplus =
            Finset.sum (finite_outStar G v).toFinset a := hplus_out_eq_a
        _ = Finset.sum (finite_inStar G v).toFinset a := hquot_flow
        _ = Finset.sum (finite_inStar G v).toFinset fplus :=
          hplus_in_eq_a.symm
  refine ⟨hflow_plus, ?_⟩
  ext e
  constructor
  · rintro ⟨heinc, he_support⟩
    exfalso
    have heinc' := heinc
    change ∃ x, G.toGraph.IsLink e u x at heinc'
    rcases heinc' with ⟨x, hlink⟩
    have heH : e ∉ H := by
      intro heH
      have heint : e ∈ H ∩ incidentEdges G u := ⟨heH, heinc⟩
      rw [hH_root] at heint
      exact heint.elim
    have heE : e ∈ G.toGraph.edgeSet := by
      exact hlink.edge_mem
    have hbar_link :
        (contractEdgeSet G H).toGraph.IsLink e
          (identifyEndsMap G H (G.source e))
          (identifyEndsMap G H (G.target e)) :=
      contractEdgeSet_isLink_of_mem G H e ⟨heE, heH⟩
    have hbar_inc :
        e ∈ incidentEdges (contractEdgeSet G H)
          (identifyEndsMap G H u) := by
      change ∃ y, (contractEdgeSet G H).toGraph.IsLink e
        (identifyEndsMap G H u) y
      have hsource_target := G.isLink_source_target e heE
      rcases hlink.eq_and_eq_or_eq_and_eq hsource_target with h | h
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨identifyEndsMap G H (G.target e), hbar_link⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨identifyEndsMap G H (G.source e), hbar_link.symm⟩
    change fplus e ≠ 0 at he_support
    have ha_support : a e ≠ 0 := by
      simpa [fplus, heH] using he_support
    have ha_mem : e ∈ support a := by
      change a e ≠ 0
      exact ha_support
    have heint :
        e ∈ incidentEdges (contractEdgeSet G H)
          (identifyEndsMap G H u) ∩ support a :=
      ⟨hbar_inc, ha_mem⟩
    rw [hroot_u] at heint
    exact heint.elim
  · intro he
    exact he.elim

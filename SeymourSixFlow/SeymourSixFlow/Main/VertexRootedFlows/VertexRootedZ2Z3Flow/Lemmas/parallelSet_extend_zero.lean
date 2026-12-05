-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph G with vertex type α and global edge-label type β,
every edge set S ⊆ β, and distinct vertices a,b : α, assume the following.

- S ⊆ G.toGraph.edgeSet and IsParallelSet(G, S). Every e ∈ S has the canonical orientation-agnostic
link G.toGraph.IsLink e a b, so S is a parallel set of global edge labels joining the explicit
distinct vertices a and b.
- Let Ḡ = contractEdgeSet(G, S), and write w = identifyEndsMap(G, S)(a). The two S-contracted
endpoints have the same quotient image, identifyEndsMap(G, S)(b) = w.
- A global edge-label function f : β → ZMod 2 satisfies IsAFlow(Ḡ, f), and its support avoids the
identified contracted vertex: incidentEdges(Ḡ, w) ∩ support(f) = ∅.

Then there exists a global edge-label function g : β → ZMod 2 such that:

- g(e) = 0 for every e ∈ S;
- g(e) = f(e) for every retained global edge label e ∈ G.toGraph.edgeSet \\ S;
- IsAFlow(G, g);
- incidentEdges(G, a) ∩ support(g) = ∅ and incidentEdges(G, b) ∩ support(g) = ∅.

Thus g is the canonical zero-on-S extension of f from contractEdgeSet(G, S) to G, with the exact
retained-edge agreement and support avoidance at both original endpoints. The finite directed
multigraph and global edge-label representation are unchanged: loops and parallel edge labels remain
allowed, the links are orientation-agnostic, and no simple-graph, connectivity, path, or alternate
flow representation is assumed.
-/
lemma parallelSet_extend_zero {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (a b : α)
    (hab : a ≠ b)
    (hS_edges : S ⊆ G.toGraph.edgeSet)
    (hS : IsParallelSet G S)
    (hS_link : ∀ e ∈ S, G.toGraph.IsLink e a b)
    (hquot : identifyEndsMap G S b = identifyEndsMap G S a)
    (f : β → ZMod 2)
    (hf : IsAFlow (contractEdgeSet G S) f)
    (hroot :
      incidentEdges (contractEdgeSet G S) (identifyEndsMap G S a) ∩
          support f = ∅) :
    ∃ g : β → ZMod 2,
      (∀ e ∈ S, g e = 0) ∧
        (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧
        incidentEdges G a ∩ support g = ∅ ∧
        incidentEdges G b ∩ support g = ∅ := by
  classical
  have _hS_edges := hS_edges
  have _hS := hS
  let Q := contractEdgeSet G S
  let q := identifyEndsMap G S
  let U : Set α := {a, b}
  let w := q a
  let g : β → ZMod 2 := fun e => if e ∈ S then 0 else f e
  have hrootQ : incidentEdges Q w ∩ support f = ∅ := by
    simpa [Q, q, w] using hroot
  have hS_ends :
      ∀ e ∈ S, G.source e ∈ U ∧ G.target e ∈ U := by
    intro e he
    have hlink := hS_link e he
    have hst := G.isLink_source_target e hlink.edge_mem
    rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
    · constructor
      · rw [← h.1]
        simp [U]
      · rw [← h.2]
        simp [U]
    · constructor
      · rw [← h.2]
        simp [U]
      · rw [← h.1]
        simp [U]
  have hclosedU :
      ∀ e ∈ S, G.source e ∈ U ↔ G.target e ∈ U := by
    intro e he
    exact ⟨fun _ => (hS_ends e he).2, fun _ => (hS_ends e he).1⟩
  have hU_nonempty : U.Nonempty := by
    exact ⟨a, by simp [U]⟩
  have hwU : ∀ v ∈ U, q v = w := by
    intro v hv
    have hv' : v = a ∨ v = b := by
      simpa [U] using hv
    rcases hv' with rfl | rfl
    · rfl
    · exact hquot
  have hfiberU0 :
      ∀ v, identifyEndsMap G S v = identifyEndsMap G S a ↔ v ∈ U :=
    identifyEndsMap_fiber_eq_of_closed G S U (identifyEndsMap G S a)
      hU_nonempty hclosedU (by
        intro v hv
        simpa [q] using hwU v hv)
  have hfiberU : ∀ v, q v = w ↔ v ∈ U := by
    simpa [q, w] using hfiberU0
  have houtU0 :=
    contractEdgeSet_outStar_eq_of_fiber G S U
      (identifyEndsMap G S a) hU_nonempty hclosedU (by
        intro v hv
        simpa [q] using hwU v hv)
  have houtU :
      outStar Q w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U} := by
    simpa [Q, q, w] using houtU0
  have hinU0 :=
    contractEdgeSet_inStar_eq_of_fiber G S U
      (identifyEndsMap G S a) hU_nonempty hclosedU (by
        intro v hv
        simpa [q] using hwU v hv)
  have hinU :
      inStar Q w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U} := by
    simpa [Q, q, w] using hinU0
  have hgS : ∀ e ∈ S, g e = 0 := by
    intro e he
    simp [g, he]
  have hgRet :
      ∀ e ∈ G.toGraph.edgeSet \ S, g e = f e := by
    intro e he
    simp [g, he.2]
  have q_out_inc :
      ∀ {e : β}, e ∈ outStar Q w → e ∈ incidentEdges Q w := by
    intro e he
    have he' := (mem_outStar Q w e).mp he
    apply (mem_incidentEdges Q w e).1.mpr
    refine ⟨Q.target e, ?_⟩
    have hlink := Q.isLink_source_target e he'.1
    simpa [he'.2] using hlink
  have q_in_inc :
      ∀ {e : β}, e ∈ inStar Q w → e ∈ incidentEdges Q w := by
    intro e he
    have he' := (mem_inStar Q w e).mp he
    apply (mem_incidentEdges Q w e).1.mpr
    refine ⟨Q.source e, ?_⟩
    have hlink := Q.isLink_source_target e he'.1
    simpa [he'.2] using hlink.symm
  have hzero_of_incident :
      ∀ {e : β}, e ∈ incidentEdges Q w → f e = 0 := by
    intro e he
    by_contra hne
    have hfsupp : e ∈ support f := by
      change f e ≠ 0
      exact hne
    have hempty : e ∈ (∅ : Set β) := by
      rw [← hrootQ]
      exact ⟨he, hfsupp⟩
    simp at hempty
  have hzero_out_U :
      ∀ v ∈ U, ∀ e ∈ outStar G v, g e = 0 := by
    intro v hv e he
    by_cases heS : e ∈ S
    · exact hgS e heS
    · have heG := (mem_outStar G v e).mp he
      have heQ : e ∈ outStar Q w := by
        rw [houtU]
        exact ⟨heG.1, heS, by simpa [heG.2] using hv⟩
      have hfzero := hzero_of_incident (q_out_inc heQ)
      simp [g, heS, hfzero]
  have hzero_in_U :
      ∀ v ∈ U, ∀ e ∈ inStar G v, g e = 0 := by
    intro v hv e he
    by_cases heS : e ∈ S
    · exact hgS e heS
    · have heG := (mem_inStar G v e).mp he
      have heQ : e ∈ inStar Q w := by
        rw [hinU]
        exact ⟨heG.1, heS, by simpa [heG.2] using hv⟩
      have hfzero := hzero_of_incident (q_in_inc heQ)
      simp [g, heS, hfzero]
  have hstar_out_notU :
      ∀ v, v ∉ U → outStar G v = outStar Q (q v) := by
    intro v hv
    have hclosedv :
        ∀ e ∈ S,
          G.source e ∈ ({v} : Set α) ↔ G.target e ∈ ({v} : Set α) := by
      intro e he
      have hsU := (hS_ends e he).1
      have htU := (hS_ends e he).2
      have hsne : G.source e ≠ v := by
        intro hsource
        apply hv
        rw [← hsource]
        exact hsU
      have htne : G.target e ≠ v := by
        intro htarget
        apply hv
        rw [← htarget]
        exact htU
      simp [hsne, htne]
    have hwv :
        ∀ z ∈ ({v} : Set α),
          identifyEndsMap G S z = identifyEndsMap G S v := by
      intro z hz
      have hz' : z = v := by simpa using hz
      subst z
      rfl
    have houtv0 :=
      contractEdgeSet_outStar_eq_of_fiber G S ({v} : Set α)
        (identifyEndsMap G S v) ⟨v, by simp⟩ hclosedv hwv
    have houtv :
        outStar Q (q v) =
          {e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.source e ∈ ({v} : Set α)} := by
      simpa [Q, q] using houtv0
    ext e
    constructor
    · intro he
      have heG := (mem_outStar G v e).mp he
      have heS : e ∉ S := by
        intro heS
        apply hv
        rw [← heG.2]
        exact (hS_ends e heS).1
      rw [houtv]
      exact ⟨heG.1, heS, by simp [heG.2]⟩
    · intro he
      have heSet :
          e ∈ ({e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.source e ∈ ({v} : Set α)} : Set β) := by
        rw [← houtv]
        exact he
      have he' :
          e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
            G.source e ∈ ({v} : Set α) := heSet
      apply (mem_outStar G v e).2
      exact ⟨he'.1, by simpa using he'.2.2⟩
  have hstar_in_notU :
      ∀ v, v ∉ U → inStar G v = inStar Q (q v) := by
    intro v hv
    have hclosedv :
        ∀ e ∈ S,
          G.source e ∈ ({v} : Set α) ↔ G.target e ∈ ({v} : Set α) := by
      intro e he
      have hsU := (hS_ends e he).1
      have htU := (hS_ends e he).2
      have hsne : G.source e ≠ v := by
        intro hsource
        apply hv
        rw [← hsource]
        exact hsU
      have htne : G.target e ≠ v := by
        intro htarget
        apply hv
        rw [← htarget]
        exact htU
      simp [hsne, htne]
    have hwv :
        ∀ z ∈ ({v} : Set α),
          identifyEndsMap G S z = identifyEndsMap G S v := by
      intro z hz
      have hz' : z = v := by simpa using hz
      subst z
      rfl
    have hinv0 :=
      contractEdgeSet_inStar_eq_of_fiber G S ({v} : Set α)
        (identifyEndsMap G S v) ⟨v, by simp⟩ hclosedv hwv
    have hinv :
        inStar Q (q v) =
          {e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.target e ∈ ({v} : Set α)} := by
      simpa [Q, q] using hinv0
    ext e
    constructor
    · intro he
      have heG := (mem_inStar G v e).mp he
      have heS : e ∉ S := by
        intro heS
        apply hv
        rw [← heG.2]
        exact (hS_ends e heS).2
      rw [hinv]
      exact ⟨heG.1, heS, by simp [heG.2]⟩
    · intro he
      have heSet :
          e ∈ ({e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.target e ∈ ({v} : Set α)} : Set β) := by
        rw [← hinv]
        exact he
      have he' :
          e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
            G.target e ∈ ({v} : Set α) := heSet
      apply (mem_inStar G v e).2
      exact ⟨he'.1, by simpa using he'.2.2⟩
  have hsum_out_notU :
      ∀ v, v ∉ U →
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) g =
          Finset.sum (Set.Finite.toFinset (finite_outStar Q (q v))) f := by
    intro v hv
    have hstar := hstar_out_notU v hv
    have hfin :
        Set.Finite.toFinset (finite_outStar Q (q v)) =
          Set.Finite.toFinset (finite_outStar G v) := by
      ext e
      simp only [Set.Finite.mem_toFinset]
      rw [hstar]
    rw [hfin]
    refine Finset.sum_congr rfl ?_
    intro e he
    have heG : e ∈ outStar G v :=
      (finite_outStar G v).mem_toFinset.mp he
    have heG' := (mem_outStar G v e).mp heG
    have heS : e ∉ S := by
      intro heS
      apply hv
      rw [← heG'.2]
      exact (hS_ends e heS).1
    simp [g, heS]
  have hsum_in_notU :
      ∀ v, v ∉ U →
        Finset.sum (Set.Finite.toFinset (finite_inStar G v)) g =
          Finset.sum (Set.Finite.toFinset (finite_inStar Q (q v))) f := by
    intro v hv
    have hstar := hstar_in_notU v hv
    have hfin :
        Set.Finite.toFinset (finite_inStar Q (q v)) =
          Set.Finite.toFinset (finite_inStar G v) := by
      ext e
      simp only [Set.Finite.mem_toFinset]
      rw [hstar]
    rw [hfin]
    refine Finset.sum_congr rfl ?_
    intro e he
    have heG : e ∈ inStar G v :=
      (finite_inStar G v).mem_toFinset.mp he
    have heG' := (mem_inStar G v e).mp heG
    have heS : e ∉ S := by
      intro heS
      apply hv
      rw [← heG'.2]
      exact (hS_ends e heS).2
    simp [g, heS]
  have hfQ : IsAFlow Q f := by
    simpa [Q] using hf
  have hgflow : IsAFlow G g := by
    unfold IsAFlow
    intro v
    by_cases hv : v ∈ U
    · have hout_zero :
          Finset.sum (Set.Finite.toFinset (finite_outStar G v)) g = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        exact hzero_out_U v hv e
          ((finite_outStar G v).mem_toFinset.mp he)
      have hin_zero :
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) g = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        exact hzero_in_U v hv e
          ((finite_inStar G v).mem_toFinset.mp he)
      rw [hout_zero, hin_zero]
    · calc
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) g =
            Finset.sum (Set.Finite.toFinset (finite_outStar Q (q v))) f :=
          hsum_out_notU v hv
        _ = Finset.sum (Set.Finite.toFinset (finite_inStar Q (q v))) f :=
          hfQ (q v)
        _ = Finset.sum (Set.Finite.toFinset (finite_inStar G v)) g :=
          (hsum_in_notU v hv).symm
  have hsupport_at_U :
      ∀ v ∈ U, incidentEdges G v ∩ support g = ∅ := by
    intro v hv
    ext e
    constructor
    · intro he
      exfalso
      have hsupport : e ∈ support g := he.2
      have hgne : g e ≠ 0 := by
        change g e ≠ 0 at hsupport
        exact hsupport
      have heInc : G.toGraph.Inc e v :=
        (mem_incidentEdges G v e).1.mp he.1
      rcases heInc with ⟨z, hlink⟩
      have heG := hlink.edge_mem
      have hst := G.isLink_source_target e heG
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · have heOut : e ∈ outStar G v := by
          apply (mem_outStar G v e).2
          exact ⟨heG, h.1.symm⟩
        exact hgne (hzero_out_U v hv e heOut)
      · have heIn : e ∈ inStar G v := by
          apply (mem_inStar G v e).2
          exact ⟨heG, h.1.symm⟩
        exact hgne (hzero_in_U v hv e heIn)
    · intro he
      simp at he
  refine ⟨g, hgS, hgRet, hgflow, ?_, ?_⟩
  · exact hsupport_at_U a (by simp [U])
  · exact hsupport_at_U b (by simp [U])

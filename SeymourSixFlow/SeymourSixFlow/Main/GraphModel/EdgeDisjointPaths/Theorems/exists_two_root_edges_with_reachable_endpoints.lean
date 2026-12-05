-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.BooleanAlgebra.Set
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a finite directed multigraph and let `u` be a vertex of `G`. Assume `IsTwoEdgeConnected
G`, `u ∈ G.toGraph.vertexSet`, and `1 < (G.toGraph.vertexSet).ncard`. Set `H := deleteVertex G u`
and assume explicitly the no-one-edge-cut condition `∀ d, ¬ IsOneEdgeCut H d`.

Equivalently, no edge label `d` is the unique edge in the cut between two nonempty disjoint parts of
a bipartition of the vertex set of `H`, with that cut expressed by the committed `cutEdges`
relation; a zero-edge cut is not treated as a singleton cut.

Then there exist distinct global edge labels `e₁` and `e₂` and vertices `x` and `x′` in
`H.toGraph.vertexSet` such that `e₁` and `e₂` belong to `incidentEdges G u`. In the underlying graph
of `G`, the symmetric `Graph.IsLink` relation records incidence of `e₁` between `u` and `x`, and of
`e₂` between `u` and `x′`; the endpoints may coincide, so `x = x′` is allowed. Moreover, there is an
edge-labelled path `R : EdgePath H` whose first vertex is `x` and whose last vertex is `x′`.

The conclusion uses the canonical orientation-agnostic `EdgePath` representation over the deleted
finite directed multigraph, retaining global edge labels and thereby preserving loops and parallel
edges.
-/
theorem exists_two_root_edges_with_reachable_endpoints
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hcard : 1 < (G.toGraph.vertexSet).ncard)
    (hno_cut : ∀ d, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    let H := deleteVertex G u
    ∃ (e₁ e₂ : β) (x x' : α) (R : EdgePath H),
      e₁ ≠ e₂ ∧
        e₁ ∈ incidentEdges G u ∧
          e₂ ∈ incidentEdges G u ∧
            G.toGraph.IsLink e₁ u x ∧
              G.toGraph.IsLink e₂ u x' ∧
                x ∈ H.toGraph.vertexSet ∧
                  x' ∈ H.toGraph.vertexSet ∧
                      R.1.1.head? = some x ∧
                      R.1.1.getLast? = some x' := by
  classical
  let H : FiniteDirectedMultigraph α β := deleteVertex G u
  change ∃ (e₁ e₂ : β) (x x' : α) (R : EdgePath H),
    e₁ ≠ e₂ ∧
      e₁ ∈ incidentEdges G u ∧
        e₂ ∈ incidentEdges G u ∧
          G.toGraph.IsLink e₁ u x ∧
            G.toGraph.IsLink e₂ u x' ∧
              x ∈ H.toGraph.vertexSet ∧
                x' ∈ H.toGraph.vertexSet ∧
                  R.1.1.head? = some x ∧
                    R.1.1.getLast? = some x'
  have concat_zip : ∀ (vs : List α) (es : List β) (ws : List α)
      (fs : List β),
      vs.length = es.length + 1 → ws.head? = vs.getLast? →
      (es ++ fs).zip ((vs ++ ws.tail).zip (vs ++ ws.tail).tail) =
        es.zip (vs.zip vs.tail) ++ fs.zip (ws.zip ws.tail) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro ws fs hlen hhead
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil =>
                cases ws with
                | nil => simp at hhead
                | cons w ws =>
                    simp at hhead
                    subst w
                    simp
            | cons v' vs => simp at hlen
    | cons e es ih =>
        intro ws fs hlen hhead
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil => simp at hlen
            | cons v' vs =>
                have hlen' : (v' :: vs).length = es.length + 1 := by
                  simp at hlen ⊢
                  omega
                have h := ih (vs := v' :: vs) ws fs hlen' hhead
                simpa [List.tail_cons] using congrArg
                  (fun z => (e, (v, v')) :: z) h
  have concat_exists : ∀ (p q : EdgePath H),
      p.1.1.getLast? = q.1.1.head? →
      ∃ r : EdgePath H,
        r.1.1 = p.1.1 ++ q.1.1.tail ∧
          r.1.2 = p.1.2 ++ q.1.2 ∧
            r.1.2.zip (r.1.1.zip r.1.1.tail) =
              p.1.2.zip (p.1.1.zip p.1.1.tail) ++
                q.1.2.zip (q.1.1.zip q.1.1.tail) ∧
              r.1.1.head? = p.1.1.head? ∧
                r.1.1.getLast? = q.1.1.getLast? := by
    intro p q hjoin
    rcases p with ⟨⟨vs, es⟩, hp⟩
    rcases q with ⟨⟨ws, fs⟩, hq⟩
    change vs.getLast? = ws.head? at hjoin
    have hplen : vs.length = es.length + 1 := hp.1
    have hzip := concat_zip vs es ws fs hplen hjoin.symm
    have hpath :
        (vs ++ ws.tail).length = (es ++ fs).length + 1 ∧
          (∀ v ∈ vs ++ ws.tail, v ∈ H.toGraph.vertexSet) ∧
            (∀ e ∈ es ++ fs, e ∈ H.toGraph.edgeSet) ∧
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                ((es ++ fs).zip
                  ((vs ++ ws.tail).zip (vs ++ ws.tail).tail)) := by
      constructor
      · have hlen := hp.1
        have hlen' := hq.1
        simp at hlen hlen' ⊢
        omega
      constructor
      · intro v hv
        simp only [List.mem_append] at hv
        cases hv with
        | inl hv => exact hp.2.1 v hv
        | inr hv => exact hq.2.1 v (List.mem_of_mem_tail hv)
      constructor
      · intro e he
        simp only [List.mem_append] at he
        cases he with
        | inl he => exact hp.2.2.1 e he
        | inr he => exact hq.2.2.1 e he
      · rw [hzip]
        simpa using And.intro hp.2.2.2 hq.2.2.2
    have hhead : (vs ++ ws.tail).head? = vs.head? := by
      cases vs with
      | nil => contradiction
      | cons v vs => simp
    have hlast : (vs ++ ws.tail).getLast? = ws.getLast? := by
      cases ws with
      | nil => simp at hq
      | cons w ws =>
          cases ws with
          | nil =>
              simp only [List.tail_cons, List.append_nil,
                List.getLast?_singleton] at hjoin ⊢
              exact hjoin
          | cons w' ws =>
              cases vs with
              | nil => contradiction
              | cons v vs =>
                  change ((v :: vs) ++ (w' :: ws)).getLast? =
                    (w' :: ws).getLast?
                  rw [List.getLast?_append]
                  simp [List.getLast?_cons]
    refine ⟨⟨(vs ++ ws.tail, es ++ fs), hpath⟩, rfl, rfl, hzip,
      hhead, hlast⟩
  have one_path : ∀ (a b : α) (e : β), H.toGraph.IsLink e a b →
      ∃ p : EdgePath H,
        p.1.1.head? = some a ∧ p.1.1.getLast? = some b := by
    intro a b e hlink
    refine ⟨⟨([a, b], [e]), ?_⟩, rfl, rfl⟩
    constructor
    · simp
    constructor
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hlink.left_mem
      · exact hlink.right_mem
    constructor
    · intro e' he'
      have heq : e' = e := by simpa using he'
      subst e'
      exact hlink.edge_mem
    · simpa
  have concat_endpoints : ∀ (p q : EdgePath H),
      p.1.1.getLast? = q.1.1.head? →
      ∃ r : EdgePath H,
        r.1.1.head? = p.1.1.head? ∧
          r.1.1.getLast? = q.1.1.getLast? := by
    intro p q hjoin
    rcases concat_exists p q hjoin with ⟨r, _, _, _, hs, he⟩
    exact ⟨r, hs, he⟩
  have hH_vertex : H.toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    change (G.toGraph.deleteVerts {u}).vertexSet =
      G.toGraph.vertexSet \ {u}
    exact Graph.vertexSet_deleteVerts G.toGraph {u}
  have hnonroot : ∃ v ∈ G.toGraph.vertexSet, v ≠ u := by
    rcases (Set.one_lt_ncard G.vertexSet_finite).1 hcard with
      ⟨a, ha, b, hb, hab⟩
    by_cases hau : a = u
    · refine ⟨b, hb, ?_⟩
      intro hbu
      apply hab
      rw [hau, hbu]
    · exact ⟨a, ha, hau⟩
  rcases hnonroot with ⟨v, hv, hvu⟩
  have hvH : v ∈ H.toGraph.vertexSet := by
    rw [hH_vertex]
    exact ⟨hv, by simp [hvu]⟩
  have huH : u ∉ H.toGraph.vertexSet := by
    rw [hH_vertex]
    simp
  have hH_sub : H.toGraph.vertexSet ⊆ G.toGraph.vertexSet := by
    rw [hH_vertex]
    exact Set.sdiff_subset
  let Reach : α → Prop := fun y =>
    ∃ p q : EdgePath H,
      p.1.1.head? = some v ∧
        p.1.1.getLast? = some y ∧
          q.1.1.head? = some y ∧
            q.1.1.getLast? = some v
  have reach_step : ∀ {a b : α} {e : β},
      Reach a → H.toGraph.IsLink e a b → Reach b := by
    intro a b e ha hlink
    rcases ha with ⟨p, q, hp_start, hp_end, hq_start, hq_end⟩
    rcases one_path a b e hlink with ⟨r, hr_start, hr_end⟩
    rcases concat_endpoints p r (hp_end.trans hr_start.symm) with
      ⟨p', hp'_start, hp'_end⟩
    rcases one_path b a e hlink.symm with ⟨s, hs_start, hs_end⟩
    rcases concat_endpoints s q (hs_end.trans hq_start.symm) with
      ⟨q', hq'_start, hq'_end⟩
    exact ⟨p', q', hp'_start.trans hp_start, hp'_end.trans hr_end,
      hq'_start.trans hs_start, hq'_end.trans hq_end⟩
  have hz : Reach v := by
    have hzero :
        ([v] : List α).length = ([] : List β).length + 1 ∧
          (∀ z ∈ ([v] : List α), z ∈ H.toGraph.vertexSet) ∧
            (∀ e ∈ ([] : List β), e ∈ H.toGraph.edgeSet) ∧
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                (([] : List β).zip
                  (([v] : List α).zip ([v] : List α).tail)) := by
      constructor
      · simp
      constructor
      · intro z hz'
        have hz'' : z = v := by simpa using hz'
        rw [hz'']
        exact hvH
      constructor
      · intro e he
        simp at he
      · simp
    exact ⟨⟨([v], []), hzero⟩, ⟨([v], []), hzero⟩,
      rfl, rfl, rfl, rfl⟩
  let C : Set α := {y | y ∈ H.toGraph.vertexSet ∧ Reach y}
  let D : Set α := G.toGraph.vertexSet \ C
  have hvC : v ∈ C := ⟨hvH, hz⟩
  have hC_sub : C ⊆ G.toGraph.vertexSet := by
    intro y hy
    exact hH_sub hy.1
  have huD : u ∈ D := by
    refine ⟨hu, ?_⟩
    intro huC
    exact huH huC.1
  have hCD_disjoint : Disjoint C D := by
    refine Set.disjoint_left.2 ?_
    intro y hyC hyD
    exact hyD.2 hyC
  have hCD_union : C ∪ D = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro y hy
      rcases hy with hyC | hyD
      · exact hC_sub hyC
      · exact hyD.1
    · intro y hy
      by_cases hyC : y ∈ C
      · exact Or.inl hyC
      · exact Or.inr ⟨hy, hyC⟩
  have hcut_card : 2 ≤ (cutEdges G C D).ncard := by
    exact hG C D ⟨v, hvC⟩ ⟨u, huD⟩ hCD_disjoint hCD_union
  have hcut_finite : (cutEdges G C D).Finite := by
    apply Set.Finite.subset G.edgeSet_finite
    intro e he
    change ∃ a b, G.toGraph.IsLink e a b ∧ a ∈ C ∧ b ∈ D at he
    rcases he with ⟨a, b, hlink, ha, hb⟩
    exact hlink.edge_mem
  have hcut_one_lt : 1 < (cutEdges G C D).ncard :=
    lt_of_lt_of_le (by decide) hcut_card
  rcases (Set.one_lt_ncard hcut_finite).1 hcut_one_lt with
    ⟨e₁, he₁, e₂, he₂, he_ne⟩
  change ∃ a b, G.toGraph.IsLink e₁ a b ∧ a ∈ C ∧ b ∈ D at he₁
  change ∃ a b, G.toGraph.IsLink e₂ a b ∧ a ∈ C ∧ b ∈ D at he₂
  rcases he₁ with ⟨x, y, hxy, hxC, hyD⟩
  rcases he₂ with ⟨x', y', hxy', hx'C, hy'D⟩
  have hy_eq : y = u := by
    by_contra hy_ne
    have hyH : y ∈ H.toGraph.vertexSet := by
      rw [hH_vertex]
      exact ⟨hyD.1, by simp [hy_ne]⟩
    have hxyH : H.toGraph.IsLink e₁ x y := by
      change (G.toGraph.deleteVerts {u}).IsLink e₁ x y
      rw [Graph.deleteVerts_isLink]
      have hx_ne : x ≠ u := by
        intro hxu
        apply huH
        simpa [hxu] using hxC.1
      exact ⟨hxy, by simp [hx_ne], by simp [hy_ne]⟩
    have hyC : y ∈ C := ⟨hyH, reach_step hxC.2 hxyH⟩
    exact hyD.2 hyC
  have hy'_eq : y' = u := by
    by_contra hy_ne
    have hyH : y' ∈ H.toGraph.vertexSet := by
      rw [hH_vertex]
      exact ⟨hy'D.1, by simp [hy_ne]⟩
    have hxyH : H.toGraph.IsLink e₂ x' y' := by
      change (G.toGraph.deleteVerts {u}).IsLink e₂ x' y'
      rw [Graph.deleteVerts_isLink]
      have hx_ne : x' ≠ u := by
        intro hxu
        apply huH
        simpa [hxu] using hx'C.1
      exact ⟨hxy', by simp [hx_ne], by simp [hy_ne]⟩
    have hyC : y' ∈ C := ⟨hyH, reach_step hx'C.2 hxyH⟩
    exact hy'D.2 hyC
  have hroot : G.toGraph.IsLink e₁ u x := by
    rw [hy_eq] at hxy
    exact hxy.symm
  have hroot' : G.toGraph.IsLink e₂ u x' := by
    rw [hy'_eq] at hxy'
    exact hxy'.symm
  have he₁_inc : e₁ ∈ incidentEdges G u := by
    change e₁ ∈ G.toGraph.incidenceSet u
    rw [Graph.mem_incidenceSet]
    rw [hy_eq] at hxy
    exact hxy.inc_right
  have he₂_inc : e₂ ∈ incidentEdges G u := by
    change e₂ ∈ G.toGraph.incidenceSet u
    rw [Graph.mem_incidenceSet]
    rw [hy'_eq] at hxy'
    exact hxy'.inc_right
  rcases hxC with ⟨hxH, hxReach⟩
  rcases hx'C with ⟨hx'H, hx'Reach⟩
  rcases hxReach with ⟨p, q, hp_start, hp_end, hq_start, hq_end⟩
  rcases hx'Reach with ⟨p', q', hp'_start, hp'_end, hq'_start,
    hq'_end⟩
  rcases concat_endpoints q p' (hq_end.trans hp'_start.symm) with
    ⟨R₀, hR₀_start, hR₀_end⟩
  have hnoH : ∀ d, ¬ IsOneEdgeCut H d := by
    simpa [H] using hno_cut
  rcases exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut
      H x x' hxH hx'H R₀
      (hR₀_start.trans hq_start)
      (hR₀_end.trans hp'_end) hnoH with
    ⟨R, R', hR_start, hR_end, hR'_start, hR'_end, hdisj⟩
  exact ⟨e₁, e₂, x, x', R, he_ne, he₁_inc, he₂_inc, hroot, hroot',
    hxH, hx'H, hR_start, hR_end⟩

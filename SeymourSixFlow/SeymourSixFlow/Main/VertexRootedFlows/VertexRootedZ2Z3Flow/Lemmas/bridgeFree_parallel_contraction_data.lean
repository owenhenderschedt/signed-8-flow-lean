-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_path_union_data
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_isTwoEdgeConnected
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertexSet_ncard_lt
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertex_mem
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph (G) with vertex type (alpha) and global edge-label
type (eta), take a root vertex (u : alpha) and the canonical bridge-free path-union package
supplied by the proved (operatorname{bridgeFree_path_union_data}) helper. Thus
(operatorname{IsTwoEdgeConnected}(G)), (u in G.toGraph.vertexSet), and the selected data include
distinct global labels (e_1,e_2 : eta), vertices (x,x' : alpha), and EdgePaths (R,P,P') in
(G-u=operatorname{deleteVertex}(G,u)), with (e_1,e_2 in operatorname{incidentEdges}(G,u)),
(G.toGraph.operatorname{IsLink}(e_1,u,x)), (G.toGraph.operatorname{IsLink}(e_2,u,x')), (x,x' in
(G-u).toGraph.vertexSet), matching vertex-list endpoints (x,x') for (R,P,P'), and
(operatorname{EdgeDisjoint}(P,P')). The possibility (x=x') is retained.

Let
[
H=operatorname{pathEdgeSet}(P)cupoperatorname{pathEdgeSet}(P'),qquad
U=operatorname{pathVertexSet}(P)cupoperatorname{pathVertexSet}(P'),
]
[
G_1=operatorname{contractEdgeSet}(G,H),qquad
w=operatorname{identifyEndsMap}(G,H)(x),qquad
u_1=operatorname{identifyEndsMap}(G,H)(u),
]
with the proved package conclusions that (U) is nonempty, (u
otin U), (Hsubseteq G.toGraph.edgeSet) has both endpoints in (U) and no edge incident with (u), the
(w)-fiber of (operatorname{identifyEndsMap}(G,H)) is exactly (U), (u_1
e w), (u_1in G_1.toGraph.vertexSet), (operatorname{IsTwoEdgeConnected}(G_1)), and
(G_1.toGraph.vertexSet.ncardleq G.toGraph.vertexSet.ncard).

Define the source's root-to-(U) edge set, using orientation-agnostic links and the original global
labels, by
[
S={ein G.toGraph.edgeSet: exists vin U, G.toGraph.operatorname{IsLink}(e,u,v)},
]
and define
[
G_2=operatorname{contractEdgeSet}(G_1,S),qquad
u_2=operatorname{identifyEndsMap}(G_1,S)(u_1).
]

Then:

- (S) consists only of surviving labels: (Ssubseteq G.toGraph.edgeSetsetminus H), hence (Ssubseteq
G_1.toGraph.edgeSet). The two selected labels satisfy (e_1in S), (e_2in S), and (e_1
e e_2).
- The original-root image and the (H)-fiber vertex are distinct vertices of (G_1), and every (ein S)
has the orientation-agnostic link (G_1.toGraph.operatorname{IsLink}(e,u_1,w)). Consequently (S) is a
loopless parallel set in (G_1): (operatorname{IsParallelSet}(G_1,S)), with all parallel edge labels
retained separately.
- The second quotient has the exact retained-edge description (ein G_2.toGraph.edgeSet) if and only
if (ein G_1.toGraph.edgeSet) and (e
otin S). The final root is the common image of the two pre-contraction vertices:
  [
  operatorname{identifyEndsMap}(G_1,S)(u_1)
  =operatorname{identifyEndsMap}(G_1,S)(w)
  =u_2,
  ]
  the (u_2)-fiber is exactly ({u_1,w}), and (u_2in G_2.toGraph.vertexSet).
- (G_2) is two-edge-connected. The two selected labels provide a surviving non-loop witness between
the distinct vertices (u_1,w), so
  [
  G_2.toGraph.vertexSet.ncard
  <G_1.toGraph.vertexSet.ncard
  leq G.toGraph.vertexSet.ncard,
  ]
  and hence (G_2.toGraph.vertexSet.ncard<G.toGraph.vertexSet.ncard).
- For every retained label (ein G.toGraph.edgeSetsetminus H), the canonical star correspondences at
the two pre-contraction vertices are
  [
  einoperatorname{inStar}(G_1,u_1)iff einoperatorname{inStar}(G,u),
  qquad
  einoperatorname{outStar}(G_1,u_1)iff einoperatorname{outStar}(G,u),
  ]
  [
  einoperatorname{inStar}(G_1,w)iff G.target(e)in U,
  qquad
  einoperatorname{outStar}(G_1,w)iff G.source(e)in U.
  ]
  Equivalently, on retained labels,
  [
  einoperatorname{incidentEdges}(G_1,u_1)
  iff einoperatorname{incidentEdges}(G,u),
  ]
  and
  [
  einoperatorname{incidentEdges}(G_1,w)
  iff G.source(e)in U lor G.target(e)in U.
  ]
- For every retained label (ein G_1.toGraph.edgeSetsetminus S), the final-root star and incidence
correspondences are
  [
  einoperatorname{inStar}(G_2,u_2)
  iff einoperatorname{inStar}(G_1,u_1) lor einoperatorname{inStar}(G_1,w),
  ]
  [
  einoperatorname{outStar}(G_2,u_2)
  iff einoperatorname{outStar}(G_1,u_1) lor einoperatorname{outStar}(G_1,w),
  ]
  and
  [
  einoperatorname{incidentEdges}(G_2,u_2)
  iff einoperatorname{incidentEdges}(G_1,u_1) lor einoperatorname{incidentEdges}(G_1,w).
  ]

All sets use the canonical finite directed multigraph and global edge-label representation; loops
and parallel labels in (G), (H), and the retained edge sets are not simplified or replaced. No
nonempty or non-loop hypothesis is imposed on (H); only the derived set (S) is nonempty and loopless
because it contains the two distinct selected root labels and links them between (u_1) and (w).
-/
lemma bridgeFree_parallel_contraction_data {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (e1 e2 : β) (x x' : α)
    (R P P' : EdgePath (deleteVertex G u))
    (he12 : e1 ≠ e2)
    (he1 : e1 ∈ incidentEdges G u)
    (he2 : e2 ∈ incidentEdges G u)
    (hlink1 : G.toGraph.IsLink e1 u x)
    (hlink2 : G.toGraph.IsLink e2 u x')
    (hx : x ∈ (deleteVertex G u).toGraph.vertexSet)
    (hx' : x' ∈ (deleteVertex G u).toGraph.vertexSet)
    (hRhead : R.1.1.head? = some x)
    (hRlast : R.1.1.getLast? = some x')
    (hPhead : P.1.1.head? = some x)
    (hPlast : P.1.1.getLast? = some x')
    (hP'head : P'.1.1.head? = some x)
    (hP'last : P'.1.1.getLast? = some x')
    (hdisj : EdgeDisjoint P P') :
    letI : DecidableEq α := Classical.decEq α
    let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
    let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
    let G1 := contractEdgeSet G H
    let u1 := identifyEndsMap G H u
    let occurrences : Multiset α :=
      Multiset.ofList
        ((P.1.2.zip (P.1.1.zip P.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]) ++
          (P'.1.2.zip (P'.1.1.zip P'.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]))
    (∃ w : G1.toGraph.vertexSet,
      w.1 = identifyEndsMap G H x ∧
        H.Finite ∧
        U.Finite ∧
        x ∈ U ∧
        x' ∈ U ∧
        U ⊆ (deleteVertex G u).toGraph.vertexSet ∧
        (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet ∧
        u ∉ U ∧
        (∀ e ∈ H, e ∈ G.toGraph.edgeSet) ∧
        (∀ e ∈ H,
          G.source e ∈ U ∧ G.target e ∈ U) ∧
        (∀ e ∈ H,
          G.source e ∈ U ↔ G.target e ∈ U) ∧
        H ∩ incidentEdges G u = ∅ ∧
        (∀ v ∈ U,
          Even (Multiset.countP (fun z => z = v) occurrences)) ∧
        (∀ v,
          identifyEndsMap G H v = w.1 ↔ v ∈ U) ∧
        u1 ≠ w.1 ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        IsTwoEdgeConnected G1 ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard) →
    let S : Set β :=
      {e : β | e ∈ G.toGraph.edgeSet ∧
        ∃ v ∈ U, G.toGraph.IsLink e u v}
    let G2 := contractEdgeSet G1 S
    let u2 := identifyEndsMap G1 S u1
    ∃ w : G1.toGraph.vertexSet,
      w.1 = identifyEndsMap G H x ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        u1 ≠ w.1 ∧
        S.Nonempty ∧
        S ⊆ G.toGraph.edgeSet \ H ∧
        S ⊆ G1.toGraph.edgeSet ∧
        (e1 ≠ e2 ∧ e1 ∈ S ∧ e2 ∈ S) ∧
        (∀ e ∈ S, G1.toGraph.IsLink e u1 w.1) ∧
        IsParallelSet G1 S ∧
        (∀ e,
          e ∈ G2.toGraph.edgeSet ↔
            e ∈ G1.toGraph.edgeSet ∧ e ∉ S) ∧
        identifyEndsMap G1 S u1 = u2 ∧
        identifyEndsMap G1 S w.1 = u2 ∧
        (∀ z,
          identifyEndsMap G1 S z = u2 ↔ z = u1 ∨ z = w.1) ∧
        u2 ∈ G2.toGraph.vertexSet ∧
        IsTwoEdgeConnected G2 ∧
        G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard ∧
        G2.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard ∧
        (∀ e ∈ G.toGraph.edgeSet \ H,
          (e ∈ inStar G1 u1 ↔ e ∈ inStar G u) ∧
            (e ∈ outStar G1 u1 ↔ e ∈ outStar G u) ∧
            (e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u) ∧
            (e ∈ inStar G1 w.1 ↔ G.target e ∈ U) ∧
            (e ∈ outStar G1 w.1 ↔ G.source e ∈ U) ∧
            (e ∈ incidentEdges G1 w.1 ↔
              G.source e ∈ U ∨ G.target e ∈ U)) ∧
        (∀ e ∈ G1.toGraph.edgeSet \ S,
          (e ∈ inStar G2 u2 ↔
            e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1) ∧
            (e ∈ outStar G2 u2 ↔
              e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1) ∧
            (e ∈ incidentEdges G2 u2 ↔
              e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1)) := by
  classical
  dsimp only
  have _hG := hG
  have _hu := hu
  have _he1 := he1
  have _he2 := he2
  have _hx := hx
  have _hx' := hx'
  have _hRhead := hRhead
  have _hRlast := hRlast
  have _hPhead := hPhead
  have _hPlast := hPlast
  have _hP'head := hP'head
  have _hP'last := hP'last
  have _hdisj := hdisj
  intro hdata
  rcases hdata with ⟨w, hwx, hHfinite, hUfinite, hxU, hx'U, hUdel,
    hdelG, huU, hHedge, hHend, hclosed, hHroot, hparity, hfiber,
    hu1neq, hu1mem, hG1, hmeasure⟩
  let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
  let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
  let q := identifyEndsMap G H
  let G1 := contractEdgeSet G H
  let u1 := q u
  have hwx' : w.1 = q x := by
    simpa [q, H] using hwx
  have hHfinite' : H.Finite := by
    exact hHfinite
  have hUfinite' : U.Finite := by
    exact hUfinite
  have hxU' : x ∈ U := by
    simpa [U] using hxU
  have hx'U' : x' ∈ U := by
    simpa [U] using hx'U
  have hUdel' : U ⊆ (deleteVertex G u).toGraph.vertexSet := by
    simpa [U] using hUdel
  have hdelG' : (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet :=
    hdelG
  have huU' : u ∉ U := by
    simpa [U] using huU
  have hHedge' : ∀ e ∈ H, e ∈ G.toGraph.edgeSet := by
    simpa [H] using hHedge
  have hHend' : ∀ e ∈ H,
      G.source e ∈ U ∧ G.target e ∈ U := by
    simpa [H, U] using hHend
  have hclosed' : ∀ e ∈ H,
      G.source e ∈ U ↔ G.target e ∈ U := by
    simpa [H, U] using hclosed
  have hHroot' : H ∩ incidentEdges G u = ∅ := by
    simpa [H] using hHroot
  have hfiber' : ∀ v, q v = w.1 ↔ v ∈ U := by
    simpa [q, H, U] using hfiber
  have hu1neq' : u1 ≠ w.1 := by
    simpa [u1, q] using hu1neq
  have hu1mem' : u1 ∈ G1.toGraph.vertexSet := by
    simpa [u1, q, G1] using hu1mem
  have hG1' : IsTwoEdgeConnected G1 := by
    simpa [G1, H] using hG1
  have hmeasure' : G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard := by
    simpa [G1, H] using hmeasure
  let S : Set β :=
    {e : β | e ∈ G.toGraph.edgeSet ∧ ∃ v ∈ U, G.toGraph.IsLink e u v}
  let G2 := contractEdgeSet G1 S
  let u2 := identifyEndsMap G1 S u1
  have hSsub : S ⊆ G.toGraph.edgeSet \ H := by
    intro e he
    rcases he with ⟨heG, v, hvU, hlink⟩
    refine ⟨heG, ?_⟩
    intro heH
    have hinc : e ∈ incidentEdges G u := by
      apply (mem_incidentEdges G u e).1.mpr
      exact ⟨v, hlink⟩
    have hempty : e ∈ (∅ : Set β) := by
      rw [← hHroot']
      exact ⟨heH, hinc⟩
    simp at hempty
  have hSsubG1 : S ⊆ G1.toGraph.edgeSet := by
    intro e he
    exact (contractEdgeSet_edge_mem_iff G H e).2 (hSsub he)
  have he1G : e1 ∈ G.toGraph.edgeSet := hlink1.edge_mem
  have he2G : e2 ∈ G.toGraph.edgeSet := hlink2.edge_mem
  have hS1 : e1 ∈ S := by
    exact ⟨he1G, x, hxU', hlink1⟩
  have hS2 : e2 ∈ S := by
    exact ⟨he2G, x', hx'U', hlink2⟩
  have hSnonempty : S.Nonempty := ⟨e1, hS1⟩
  have hSlink : ∀ e ∈ S, G1.toGraph.IsLink e u1 w.1 := by
    intro e he
    rcases he with ⟨heG, v, hvU, hlink⟩
    have heH : e ∉ H := (hSsub ⟨heG, v, hvU, hlink⟩).2
    have hlink' :
        (contractEdgeSet G H).toGraph.IsLink e
          (identifyEndsMap G H (G.source e))
          (identifyEndsMap G H (G.target e)) :=
      contractEdgeSet_isLink_of_mem G H e ⟨heG, heH⟩
    have hvq : identifyEndsMap G H v = w.1 := by
      exact (hfiber' v).2 hvU
    have hst := G.isLink_source_target e heG
    rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
    · rw [← h.1, ← h.2, hvq] at hlink'
      change (contractEdgeSet G H).toGraph.IsLink e
        (identifyEndsMap G H u) w.1
      exact hlink'
    · rw [← h.1, ← h.2, hvq] at hlink'
      change (contractEdgeSet G H).toGraph.IsLink e
        (identifyEndsMap G H u) w.1
      exact hlink'.symm
  have hSfinite : S.Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact (hSsub he).1
  have hSparallel : IsParallelSet G1 S := by
    unfold IsParallelSet
    refine ⟨hSsubG1, ?_, u1, w.1, hu1neq', hSlink⟩
    apply (Set.one_lt_ncard hSfinite).2
    exact ⟨e1, hS1, e2, hS2, he12⟩
  have incident_iff_stars_G :
      ∀ (e : β) (v : α), e ∈ G.toGraph.edgeSet →
        (e ∈ incidentEdges G v ↔
          e ∈ inStar G v ∨ e ∈ outStar G v) := by
    intro e v he
    constructor
    · intro hi
      have hinc := (mem_incidentEdges G v e).1.mp hi
      rcases hinc with ⟨z, hlink⟩
      have hst := G.isLink_source_target e he
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · exact Or.inr ((mem_outStar G v e).2 ⟨he, h.1.symm⟩)
      · exact Or.inl ((mem_inStar G v e).2 ⟨he, h.1.symm⟩)
    · intro hi
      rcases hi with hi | hi
      · have hi' := (mem_inStar G v e).1 hi
        apply (mem_incidentEdges G v e).1.mpr
        exact ⟨G.source e, by
          simpa [hi'.2] using (G.isLink_source_target e he).symm⟩
      · have hi' := (mem_outStar G v e).1 hi
        apply (mem_incidentEdges G v e).1.mpr
        exact ⟨G.target e, by
          simpa [hi'.2] using G.isLink_source_target e he⟩
  have incident_iff_stars_G1 :
      ∀ (e : β) (v : _), e ∈ G1.toGraph.edgeSet →
        (e ∈ incidentEdges G1 v ↔
          e ∈ inStar G1 v ∨ e ∈ outStar G1 v) := by
    intro e v he
    constructor
    · intro hi
      have hinc := (mem_incidentEdges G1 v e).1.mp hi
      rcases hinc with ⟨z, hlink⟩
      have hst := G1.isLink_source_target e he
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · exact Or.inr ((mem_outStar G1 v e).2 ⟨he, h.1.symm⟩)
      · exact Or.inl ((mem_inStar G1 v e).2 ⟨he, h.1.symm⟩)
    · intro hi
      rcases hi with hi | hi
      · have hi' := (mem_inStar G1 v e).1 hi
        apply (mem_incidentEdges G1 v e).1.mpr
        exact ⟨G1.source e, by
          simpa [hi'.2] using (G1.isLink_source_target e he).symm⟩
      · have hi' := (mem_outStar G1 v e).1 hi
        apply (mem_incidentEdges G1 v e).1.mpr
        exact ⟨G1.target e, by
          simpa [hi'.2] using G1.isLink_source_target e he⟩
  have incident_iff_stars_G2 :
      ∀ (e : β) (v : _), e ∈ G2.toGraph.edgeSet →
        (e ∈ incidentEdges G2 v ↔
          e ∈ inStar G2 v ∨ e ∈ outStar G2 v) := by
    intro e v he
    constructor
    · intro hi
      have hinc := (mem_incidentEdges G2 v e).1.mp hi
      rcases hinc with ⟨z, hlink⟩
      have hst := G2.isLink_source_target e he
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · exact Or.inr ((mem_outStar G2 v e).2 ⟨he, h.1.symm⟩)
      · exact Or.inl ((mem_inStar G2 v e).2 ⟨he, h.1.symm⟩)
    · intro hi
      rcases hi with hi | hi
      · have hi' := (mem_inStar G2 v e).1 hi
        apply (mem_incidentEdges G2 v e).1.mpr
        exact ⟨G2.source e, by
          simpa [hi'.2] using (G2.isLink_source_target e he).symm⟩
      · have hi' := (mem_outStar G2 v e).1 hi
        apply (mem_incidentEdges G2 v e).1.mpr
        exact ⟨G2.target e, by
          simpa [hi'.2] using G2.isLink_source_target e he⟩
  have hG2edge : ∀ e,
      e ∈ G2.toGraph.edgeSet ↔ e ∈ G1.toGraph.edgeSet ∧ e ∉ S := by
    intro e
    simpa [G2] using contractEdgeSet_edge_mem_iff G1 S e
  have hqS :
      identifyEndsMap G1 S u1 = identifyEndsMap G1 S w.1 := by
    have hqsource := identifyEndsMap_source_eq_target_of_mem G1 S e1
      ⟨hSsubG1 hS1, hS1⟩
    have hst := G1.isLink_source_target e1 (hSsubG1 hS1)
    rcases (hSlink e1 hS1).eq_and_eq_or_eq_and_eq hst with h | h
    · simpa [h.1, h.2] using hqsource
    · simpa [h.1, h.2] using hqsource.symm
  have hpairclosed :
      ∀ e ∈ S,
        G1.source e ∈ ({u1, w.1} : Set _) ↔
          G1.target e ∈ ({u1, w.1} : Set _) := by
    intro e he
    have hst := G1.isLink_source_target e (hSsubG1 he)
    rcases (hSlink e he).eq_and_eq_or_eq_and_eq hst with h | h
    · rw [← h.1, ← h.2]
      simp
    · rw [← h.1, ← h.2]
      simp
  have hfiber2 : ∀ z,
      identifyEndsMap G1 S z = u2 ↔ z = u1 ∨ z = w.1 := by
    have hpair_nonempty : ({u1, w.1} : Set _).Nonempty :=
      ⟨u1, by simp⟩
    have hpair_map : ∀ z ∈ ({u1, w.1} : Set _),
        identifyEndsMap G1 S z = u2 := by
      intro z hz
      rcases (Set.mem_insert_iff.mp hz) with rfl | hz
      · rfl
      · have hz' : z = w.1 := by simpa using hz
        subst z
        simpa [u2] using hqS.symm
    have hf := identifyEndsMap_fiber_eq_of_closed G1 S
      ({u1, w.1} : Set _) u2 hpair_nonempty hpairclosed hpair_map
    intro z
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hf z
  have hu2mem : u2 ∈ G2.toGraph.vertexSet := by
    simpa [u2, G2] using contract_vertex_mem G1 S u1 hu1mem'
  have hG2 : IsTwoEdgeConnected G2 := by
    simpa [G2] using contract_isTwoEdgeConnected G1 S hG1'
  have hG2lt : G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard := by
    apply contract_vertexSet_ncard_lt G1 S
    refine ⟨e1, hS1, u1, w.1, hu1neq', hSsubG1 hS1, hSlink e1 hS1⟩
  have hG2measure : G2.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard :=
    hG2lt.trans_le hmeasure'
  have hHunitclosed :
      ∀ e ∈ H,
        G.source e ∈ ({u} : Set α) ↔ G.target e ∈ ({u} : Set α) := by
    intro e he
    constructor
    · intro hsource
      have hsource' : G.source e = u := by simpa using hsource
      have hu' : u ∈ U := by simpa [hsource'] using (hHend' e he).1
      exact (huU' hu').elim
    · intro htarget
      have htarget' : G.target e = u := by simpa using htarget
      have hu' : u ∈ U := by simpa [htarget'] using (hHend' e he).2
      exact (huU' hu').elim
  have hq_unit : ∀ v ∈ ({u} : Set α),
      identifyEndsMap G H v = u1 := by
    intro v hv
    have hv' : v = u := by simpa using hv
    subst v
    rfl
  have hq_U : ∀ v ∈ U, identifyEndsMap G H v = w.1 := by
    intro v hv
    exact (hfiber' v).2 hv
  have hin_u_eq :
      inStar G1 u1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ ({u} : Set α)} := by
    have h := contractEdgeSet_inStar_eq_of_fiber G H ({u} : Set α) u1
      ⟨u, by simp⟩ hHunitclosed hq_unit
    simpa [G1] using h
  have hout_u_eq :
      outStar G1 u1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ ({u} : Set α)} := by
    have h := contractEdgeSet_outStar_eq_of_fiber G H ({u} : Set α) u1
      ⟨u, by simp⟩ hHunitclosed hq_unit
    simpa [G1] using h
  have hin_w_eq :
      inStar G1 w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ U} := by
    have h := contractEdgeSet_inStar_eq_of_fiber G H U w.1
      ⟨x, hxU'⟩ hclosed' hq_U
    simpa [G1] using h
  have hout_w_eq :
      outStar G1 w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ U} := by
    have h := contractEdgeSet_outStar_eq_of_fiber G H U w.1
      ⟨x, hxU'⟩ hclosed' hq_U
    simpa [G1] using h
  have hin_2_eq :
      inStar G2 u2 =
        {e : β | e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          G1.target e ∈ ({u1, w.1} : Set _)} := by
    have h := contractEdgeSet_inStar_eq_of_fiber G1 S
      ({u1, w.1} : Set _) u2 ⟨u1, by simp⟩ hpairclosed
      (by
        intro z hz
        rcases (Set.mem_insert_iff.mp hz) with rfl | hz
        · rfl
        · have hz' : z = w.1 := by simpa using hz
          subst z
          simpa [u2] using hqS.symm)
    simpa [G2] using h
  have hout_2_eq :
      outStar G2 u2 =
        {e : β | e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          G1.source e ∈ ({u1, w.1} : Set _)} := by
    have h := contractEdgeSet_outStar_eq_of_fiber G1 S
      ({u1, w.1} : Set _) u2 ⟨u1, by simp⟩ hpairclosed
      (by
        intro z hz
        rcases (Set.mem_insert_iff.mp hz) with rfl | hz
        · rfl
        · have hz' : z = w.1 := by simpa using hz
          subst z
          simpa [u2] using hqS.symm)
    simpa [G2] using h
  have hin_u_mem (e : β) :
      e ∈ inStar G1 u1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = u := by
    rw [hin_u_eq]
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hout_u_mem (e : β) :
      e ∈ outStar G1 u1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = u := by
    rw [hout_u_eq]
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hin_w_mem (e : β) :
      e ∈ inStar G1 w.1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ U := by
    rw [hin_w_eq]
    rfl
  have hout_w_mem (e : β) :
      e ∈ outStar G1 w.1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ U := by
    rw [hout_w_eq]
    rfl
  have hin_2_mem (e : β) :
      e ∈ inStar G2 u2 ↔
        e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          (G1.target e = u1 ∨ G1.target e = w.1) := by
    rw [hin_2_eq]
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hout_2_mem (e : β) :
      e ∈ outStar G2 u2 ↔
        e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          (G1.source e = u1 ∨ G1.source e = w.1) := by
    rw [hout_2_eq]
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hstar1 : ∀ e ∈ G.toGraph.edgeSet \ H,
      (e ∈ inStar G1 u1 ↔ e ∈ inStar G u) ∧
        (e ∈ outStar G1 u1 ↔ e ∈ outStar G u) ∧
        (e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u) ∧
        (e ∈ inStar G1 w.1 ↔ G.target e ∈ U) ∧
        (e ∈ outStar G1 w.1 ↔ G.source e ∈ U) ∧
        (e ∈ incidentEdges G1 w.1 ↔
          G.source e ∈ U ∨ G.target e ∈ U) := by
    intro e he
    have heG1 : e ∈ G1.toGraph.edgeSet :=
      (contractEdgeSet_edge_mem_iff G H e).2 he
    have hinu : e ∈ inStar G1 u1 ↔ G.target e = u := by
      simpa [he.1, he.2] using hin_u_mem e
    have houtu : e ∈ outStar G1 u1 ↔ G.source e = u := by
      simpa [he.1, he.2] using hout_u_mem e
    have hinG : e ∈ inStar G u ↔ G.target e = u := by
      rw [mem_inStar]
      simp [he.1]
    have houtG : e ∈ outStar G u ↔ G.source e = u := by
      rw [mem_outStar]
      simp [he.1]
    have hinw : e ∈ inStar G1 w.1 ↔ G.target e ∈ U := by
      simpa [he.1, he.2] using hin_w_mem e
    have houtw : e ∈ outStar G1 w.1 ↔ G.source e ∈ U := by
      simpa [he.1, he.2] using hout_w_mem e
    have hincu : e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u := by
      have h1 : e ∈ incidentEdges G1 u1 ↔
          e ∈ inStar G1 u1 ∨ e ∈ outStar G1 u1 := by
        exact incident_iff_stars_G1 e u1 heG1
      have h0 : e ∈ incidentEdges G u ↔
          e ∈ inStar G u ∨ e ∈ outStar G u := by
        exact incident_iff_stars_G e u he.1
      constructor
      · intro h
        rcases h1.mp h with h | h
        · exact h0.mpr (Or.inl (hinG.mpr (hinu.mp h)))
        · exact h0.mpr (Or.inr (houtG.mpr (houtu.mp h)))
      · intro h
        rcases h0.mp h with h | h
        · exact h1.mpr (Or.inl (hinu.mpr (hinG.mp h)))
        · exact h1.mpr (Or.inr (houtu.mpr (houtG.mp h)))
    have hincw : e ∈ incidentEdges G1 w.1 ↔
        G.source e ∈ U ∨ G.target e ∈ U := by
      have h1 : e ∈ incidentEdges G1 w.1 ↔
          e ∈ inStar G1 w.1 ∨ e ∈ outStar G1 w.1 := by
        exact incident_iff_stars_G1 e w.1 heG1
      constructor
      · intro h
        rcases h1.mp h with h | h
        · exact Or.inr (hinw.mp h)
        · exact Or.inl (houtw.mp h)
      · intro h
        rcases h with h | h
        · exact h1.mpr (Or.inr (houtw.mpr h))
        · exact h1.mpr (Or.inl (hinw.mpr h))
    exact ⟨hinu.trans hinG.symm, houtu.trans houtG.symm, hincu,
      hinw, houtw, hincw⟩
  have hstar2 : ∀ e ∈ G1.toGraph.edgeSet \ S,
      (e ∈ inStar G2 u2 ↔
        e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1) ∧
        (e ∈ outStar G2 u2 ↔
          e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1) ∧
        (e ∈ incidentEdges G2 u2 ↔
          e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1) := by
    intro e he
    have heG2 : e ∈ G2.toGraph.edgeSet := (hG2edge e).2 he
    have heinu : e ∈ inStar G1 u1 ↔ G1.target e = u1 := by
      rw [mem_inStar]
      simp [he.1]
    have heinw : e ∈ inStar G1 w.1 ↔ G1.target e = w.1 := by
      rw [mem_inStar]
      simp [he.1]
    have heoutu : e ∈ outStar G1 u1 ↔ G1.source e = u1 := by
      rw [mem_outStar]
      simp [he.1]
    have heoutw : e ∈ outStar G1 w.1 ↔ G1.source e = w.1 := by
      rw [mem_outStar]
      simp [he.1]
    have hinfinal : e ∈ inStar G2 u2 ↔
        e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1 := by
      constructor
      · intro h
        rcases (hin_2_mem e).mp h with ⟨_, _, h⟩
        rcases h with h | h
        · exact Or.inl (heinu.mpr h)
        · exact Or.inr (heinw.mpr h)
      · intro h
        rcases h with h | h
        · exact (hin_2_mem e).mpr ⟨he.1, he.2, Or.inl (heinu.mp h)⟩
        · exact (hin_2_mem e).mpr ⟨he.1, he.2, Or.inr (heinw.mp h)⟩
    have houtfinal : e ∈ outStar G2 u2 ↔
        e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1 := by
      constructor
      · intro h
        rcases (hout_2_mem e).mp h with ⟨_, _, h⟩
        rcases h with h | h
        · exact Or.inl (heoutu.mpr h)
        · exact Or.inr (heoutw.mpr h)
      · intro h
        rcases h with h | h
        · exact (hout_2_mem e).mpr ⟨he.1, he.2, Or.inl (heoutu.mp h)⟩
        · exact (hout_2_mem e).mpr ⟨he.1, he.2, Or.inr (heoutw.mp h)⟩
    have hincfinal : e ∈ incidentEdges G2 u2 ↔
        e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1 := by
      have h2 : e ∈ incidentEdges G2 u2 ↔
          e ∈ inStar G2 u2 ∨ e ∈ outStar G2 u2 := by
        exact incident_iff_stars_G2 e u2 heG2
      have h1u : e ∈ incidentEdges G1 u1 ↔
          e ∈ inStar G1 u1 ∨ e ∈ outStar G1 u1 := by
        exact incident_iff_stars_G1 e u1 he.1
      have h1w : e ∈ incidentEdges G1 w.1 ↔
          e ∈ inStar G1 w.1 ∨ e ∈ outStar G1 w.1 := by
        exact incident_iff_stars_G1 e w.1 he.1
      constructor
      · intro h
        rcases h2.mp h with h | h
        · rcases (hin_2_mem e).mp h with ⟨_, _, h⟩
          rcases h with h | h
          · exact Or.inl (h1u.mpr (Or.inl (heinu.mpr h)))
          · exact Or.inr (h1w.mpr (Or.inl (heinw.mpr h)))
        · rcases (hout_2_mem e).mp h with ⟨_, _, h⟩
          rcases h with h | h
          · exact Or.inl (h1u.mpr (Or.inr (heoutu.mpr h)))
          · exact Or.inr (h1w.mpr (Or.inr (heoutw.mpr h)))
      · intro h
        rcases h with h | h
        · rcases h1u.mp h with h | h
          · exact h2.mpr (Or.inl ((hin_2_mem e).mpr
              ⟨he.1, he.2, Or.inl (heinu.mp h)⟩))
          · exact h2.mpr (Or.inr ((hout_2_mem e).mpr
              ⟨he.1, he.2, Or.inl (heoutu.mp h)⟩))
        · rcases h1w.mp h with h | h
          · exact h2.mpr (Or.inl ((hin_2_mem e).mpr
              ⟨he.1, he.2, Or.inr (heinw.mp h)⟩))
          · exact h2.mpr (Or.inr ((hout_2_mem e).mpr
              ⟨he.1, he.2, Or.inr (heoutw.mp h)⟩))
    exact ⟨hinfinal, houtfinal, hincfinal⟩
  have hfinal :
      w.1 = q x ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        u1 ≠ w.1 ∧
        S.Nonempty ∧
        S ⊆ G.toGraph.edgeSet \ H ∧
        S ⊆ G1.toGraph.edgeSet ∧
        (e1 ≠ e2 ∧ e1 ∈ S ∧ e2 ∈ S) ∧
        (∀ e ∈ S, G1.toGraph.IsLink e u1 w.1) ∧
        IsParallelSet G1 S ∧
        (∀ e, e ∈ G2.toGraph.edgeSet ↔
          e ∈ G1.toGraph.edgeSet ∧ e ∉ S) ∧
        identifyEndsMap G1 S u1 = u2 ∧
        identifyEndsMap G1 S w.1 = u2 ∧
        (∀ z, identifyEndsMap G1 S z = u2 ↔
          z = u1 ∨ z = w.1) ∧
        u2 ∈ G2.toGraph.vertexSet ∧
        IsTwoEdgeConnected G2 ∧
        G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard ∧
        G2.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard ∧
        (∀ e ∈ G.toGraph.edgeSet \ H,
          (e ∈ inStar G1 u1 ↔ e ∈ inStar G u) ∧
            (e ∈ outStar G1 u1 ↔ e ∈ outStar G u) ∧
            (e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u) ∧
            (e ∈ inStar G1 w.1 ↔ G.target e ∈ U) ∧
            (e ∈ outStar G1 w.1 ↔ G.source e ∈ U) ∧
            (e ∈ incidentEdges G1 w.1 ↔
              G.source e ∈ U ∨ G.target e ∈ U)) ∧
        (∀ e ∈ G1.toGraph.edgeSet \ S,
          (e ∈ inStar G2 u2 ↔
            e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1) ∧
            (e ∈ outStar G2 u2 ↔
              e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1) ∧
            (e ∈ incidentEdges G2 u2 ↔
              e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1)) := by
    refine ⟨hwx', hu1mem', hu1neq', hSnonempty, hSsub, hSsubG1,
      ⟨he12, hS1, hS2⟩, hSlink, hSparallel, hG2edge, ?_, ?_, hfiber2,
      hu2mem, hG2, hG2lt, hmeasure', hG2measure, hstar1, hstar2⟩
    · rfl
    · simpa [u2] using hqS.symm
  refine ⟨w, ?_⟩
  simpa [H, U, G1, q, u1, S, G2, u2] using hfinal

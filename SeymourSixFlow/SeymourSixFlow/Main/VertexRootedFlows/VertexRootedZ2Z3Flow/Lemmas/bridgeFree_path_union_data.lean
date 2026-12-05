-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.Group.Even
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_path_selection
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_isTwoEdgeConnected
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertex_mem
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph (G) with vertex type (alpha) and global edge-label
type (eta), and every root vertex (u : alpha), assume (operatorname{IsTwoEdgeConnected}(G)) and (u
in G.toGraph.vertexSet). Suppose the bridge-free path-selection data consist of distinct global edge
labels (e_1,e_2 : eta), vertices (x,x' : alpha), and EdgePaths (R,P,P') in (G-u =
operatorname{deleteVertex}(G,u)) such that (e_1,e_2 in operatorname{incidentEdges}(G,u)),
(G.toGraph.operatorname{IsLink}(e_1,u,x)), (G.toGraph.operatorname{IsLink}(e_2,u,x')), and (x,x' in
(G-u).toGraph.vertexSet). The vertex-list endpoints of each of (R,P,P') are (x) and (x'), and
(operatorname{EdgeDisjoint}(P,P')). The selected paths additionally satisfy List.Nodup P.1.2 and
List.Nodup P'.1.2. No distinctness condition is imposed on (x) and (x'), so (x=x') is allowed.

Define the finite global edge-label set
[
H = operatorname{pathEdgeSet}(P) cup operatorname{pathEdgeSet}(P')
]
and the finite visited-vertex set
[
U = operatorname{pathVertexSet}(P) cup operatorname{pathVertexSet}(P'),
]
and write (G_1 = operatorname{contractEdgeSet}(G,H)), (w = operatorname{identifyEndsMap}(G,H)(x)),
and (u_1 = operatorname{identifyEndsMap}(G,H)(u)).

Then:

- (U) is nonempty, (U subseteq (G-u).toGraph.vertexSet subseteq G.toGraph.vertexSet), and (u
otin U).
- (H subseteq G.toGraph.edgeSet), and every (e in H) has both (G.source(e)) and (G.target(e)) in
(U). Equivalently, the endpoint region is closed under (H): (G.source(e) in U) if and only if
(G.target(e) in U). Moreover (H) has no edge incident with (u), i.e. (H cap
operatorname{incidentEdges}(G,u)=
arnothing).
- For every (v in U), consider the canonical endpoint-occurrence multiset used by
(operatorname{pathUnion_even_incidence}): it contains, with path-occurrence multiplicity, both
endpoint occurrences of every edge occurrence traversed by (P) and by (P'). The number of
occurrences equal to (v), namely (operatorname{Multiset.countP}(lambda z, z=v,       ext{that
endpoint-occurrence multiset})), is even. Thus repeated edge labels within a path are retained with
their occurrence multiplicity, a loop contributes two endpoint occurrences, and this parity
assertion is not a claim about the cardinality of the deduplicated global-label set (H).
- For every (v in U), the exact set-incidence proposition needed by the extension step is:
  [
  Even (Set.ncard (↑(H.filter (fun e => G.source e = v)) : Set β) +
    Set.ncard (↑(H.filter (fun e => G.target e = v)) : Set β))
  ]
  Thus the source-filter and target-filter cardinalities of the finite global edge-label set H have
even sum, with a loop contributing through both filters.
- The (w)-fiber of the canonical quotient map is exactly (U): every (v in U) satisfies
(operatorname{identifyEndsMap}(G,H)(v)=w), and conversely every vertex mapped to (w) belongs to (U).
In particular (u_1
e w), and (u_1 in G_1.toGraph.vertexSet).
- (G_1) is two-edge-connected and its finite vertex-set measure is non-increasing:
  [
  G_1.toGraph.vertexSet.ncard leq G.toGraph.vertexSet.ncard.
  ]

All edge and vertex sets above use the canonical finite directed multigraph, EdgePath, pathEdgeSet,
and pathVertexSet representations; no alternative simple-graph representation is introduced. The
endpoint-occurrence multiset is only the canonical multiplicity-aware incidence object supplied by
pathUnion_even_incidence, not a new graph or path representation. No nonempty or non-loop hypothesis
on (H) is assumed.
-/
lemma bridgeFree_path_union_data {α β : Type*}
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
    (hdisj : EdgeDisjoint P P')
    (hP_nodup : List.Nodup P.1.2)
    (hP'_nodup : List.Nodup P'.1.2) :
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
    ∃ w : G1.toGraph.vertexSet,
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
          Even
            ((H ∩ {e : β | G.source e = v}).ncard +
              (H ∩ {e : β | G.target e = v}).ncard)) ∧
        (∀ v,
          identifyEndsMap G H v = w.1 ↔ v ∈ U) ∧
        u1 ≠ w.1 ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        IsTwoEdgeConnected G1 ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard := by
  classical
  dsimp only
  have _he12 := he12
  have _he1 := he1
  have _he2 := he2
  have _hlink1 := hlink1
  have _hlink2 := hlink2
  have _hx' := hx'
  have _hRhead := hRhead
  have _hRlast := hRlast
  have path_vertex_mem :
      ∀ (p : EdgePath (deleteVertex G u)) {v : α},
        v ∈ (pathVertexSet p : Set α) →
          v ∈ (deleteVertex G u).toGraph.vertexSet := by
    intro p v hv
    have hne : p.1.1 ≠ [] := by
      intro h
      have hlen := p.2.1
      simp [h] at hlen
    have hv' :
        v = p.1.1.head hne ∨ v = p.1.1.getLast hne ∨ v ∈ p.1.1 := by
      simpa only [pathVertexSet, Finset.mem_coe, Finset.mem_insert,
        List.mem_toFinset] using hv
    rcases hv' with rfl | rfl | hv'
    · exact p.2.2.1 _ (List.head_mem hne)
    · exact p.2.2.1 _ (List.getLast_mem hne)
    · exact p.2.2.1 _ hv'
  have path_vertex_of_list :
      ∀ (p : EdgePath (deleteVertex G u)) {v : α},
        v ∈ p.1.1 → v ∈ (pathVertexSet p : Set α) := by
    intro p v hv
    simpa [pathVertexSet] using hv
  have path_vertex_list_mem :
      ∀ (p : EdgePath (deleteVertex G u)) {v : α},
        v ∈ (pathVertexSet p : Set α) → v ∈ p.1.1 := by
    intro p v hv
    have hne : p.1.1 ≠ [] := by
      intro h
      have hlen := p.2.1
      simp [h] at hlen
    have hv' :
        v = p.1.1.head hne ∨ v = p.1.1.getLast hne ∨ v ∈ p.1.1 := by
      simpa only [pathVertexSet, Finset.mem_coe, Finset.mem_insert,
        List.mem_toFinset] using hv
    rcases hv' with rfl | rfl | hv'
    · exact List.head_mem hne
    · exact List.getLast_mem hne
    · exact hv'
  have list_head_mem :
      ∀ (l : List α) {v : α}, l.head? = some v → v ∈ l := by
    intro l
    cases l with
    | nil =>
        intro v hv
        simp at hv
    | cons a l =>
        intro v hv
        simp at hv
        simp [hv]
  have list_last_mem :
      ∀ (l : List α) {v : α}, l.getLast? = some v → v ∈ l := by
    intro l
    induction l with
    | nil =>
        intro v hv
        simp at hv
    | cons a l ih =>
        intro v hv
        cases l with
        | nil =>
            simp at hv
            simp [hv]
        | cons b l =>
            have hv' : (b :: l).getLast? = some v := by
              simpa using hv
            have hmem := ih hv'
            simp [hmem]
  let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
  let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
  let q := identifyEndsMap G H
  let G1 := contractEdgeSet G H
  let u1 := q u
  let occurrences : Multiset α :=
    Multiset.ofList
      ((P.1.2.zip (P.1.1.zip P.1.1.tail)).flatMap
          (fun step => [step.2.1, step.2.2]) ++
        (P'.1.2.zip (P'.1.1.zip P'.1.1.tail)).flatMap
          (fun step => [step.2.1, step.2.2]))
  have path_edge_mem :
      ∀ (p : EdgePath (deleteVertex G u)) {e : β},
        e ∈ (pathEdgeSet p : Set β) →
          e ∈ (deleteVertex G u).toGraph.edgeSet := by
    intro p e he
    apply p.2.2.2.1 e
    simpa [pathEdgeSet] using he
  have list_link_of_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ step ∈ es.zip (vs.zip vs.tail),
          (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2) →
        ∀ e ∈ es, ∃ a b, a ∈ vs ∧ b ∈ vs ∧
          (deleteVertex G u).toGraph.IsLink e a b := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hfor e he
        simp at he
    | cons e es ih =>
        intro hlen hfor e' he'
        cases vs with
        | nil =>
            simp at hlen
        | cons a vs =>
            cases vs with
            | nil =>
                simp at hlen
            | cons b vs =>
                have hlen' : (b :: vs).length = es.length + 1 := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hfirst :
                    (deleteVertex G u).toGraph.IsLink e a b := by
                  apply hfor (e, (a, b))
                  simp
                have htail :
                    ∀ step ∈ es.zip ((b :: vs).zip (b :: vs).tail),
                      (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
                  intro step hstep
                  apply hfor step
                  have hmem :
                      step = (e, (a, b)) ∨
                        step ∈ es.zip ((b :: vs).zip (b :: vs).tail) :=
                    Or.inr hstep
                  simpa using hmem
                simp only [List.mem_cons] at he'
                rcases he' with rfl | he'
                · exact ⟨a, b, by simp, by simp, hfirst⟩
                · rcases ih (b :: vs) hlen' htail e' he' with
                    ⟨a', b', ha', hb', hlink'⟩
                  exact ⟨a', b', by simp [ha'], by simp [hb'], hlink'⟩
  have path_edge_endpoints :
      ∀ (p : EdgePath (deleteVertex G u)) {e : β},
        e ∈ (pathEdgeSet p : Set β) →
          G.source e ∈ (pathVertexSet p : Set α) ∧
            G.target e ∈ (pathVertexSet p : Set α) := by
    intro p e he
    have helist : e ∈ p.1.2 := by
      simpa [pathEdgeSet] using he
    have hfor :
        ∀ step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail),
          (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
      intro step hstep
      exact (List.forall_iff_forall_mem.mp p.2.2.2.2) step hstep
    rcases list_link_of_mem p.1.1 p.1.2 p.2.1 hfor e helist with
      ⟨a, b, ha, hb, hab⟩
    have habG : G.toGraph.IsLink e a b := by
      have hab' := hab
      rw [deleteVertex, Graph.deleteVerts_isLink] at hab'
      exact hab'.1
    have hedge : e ∈ G.toGraph.edgeSet := habG.edge_mem
    have hst := G.isLink_source_target e hedge
    rcases habG.eq_and_eq_or_eq_and_eq hst with h | h
    · exact ⟨h.1 ▸ path_vertex_of_list p ha,
        h.2 ▸ path_vertex_of_list p hb⟩
    · exact ⟨h.2 ▸ path_vertex_of_list p hb,
        h.1 ▸ path_vertex_of_list p ha⟩
  have head_value_eq :
      ∀ (l : List α) {v : α} (hne : l ≠ []),
        l.head? = some v → l.head hne = v := by
    intro l v hne hv
    cases l with
    | nil =>
        exact False.elim (hne rfl)
    | cons a as =>
        simpa using hv
  have q_eq_of_link :
      ∀ {e : β} {a b : α}, e ∈ H →
        (deleteVertex G u).toGraph.IsLink e a b → q a = q b := by
    intro e a b he hab
    have hab' := hab
    rw [deleteVertex, Graph.deleteVerts_isLink] at hab'
    have hedge : e ∈ G.toGraph.edgeSet := hab'.1.edge_mem
    have hst := G.isLink_source_target e hedge
    have hqst := identifyEndsMap_source_eq_target_of_mem G H e ⟨hedge, he⟩
    rcases hab'.1.eq_and_eq_or_eq_and_eq hst with h | h
    · simpa [q, h.1, h.2] using hqst
    · simpa [q, h.1, h.2] using hqst.symm
  have list_q_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ step ∈ es.zip (vs.zip vs.tail),
          (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2) →
        (∀ e ∈ es, e ∈ H) →
        ∀ (hne : vs ≠ []), ∀ v ∈ vs,
          q v = q (vs.head hne) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hfor hes hne v hv
        cases vs with
        | nil =>
            exact False.elim (hne rfl)
        | cons a vs =>
            cases vs with
            | nil =>
                have hv' : v = a := by
                  simpa using hv
                subst v
                rfl
            | cons b vs =>
                simp at hlen
    | cons e es ih =>
        intro hlen hfor hes hne v hv
        cases vs with
        | nil =>
            simp at hlen
        | cons a vs =>
            cases vs with
            | nil =>
                simp at hlen
            | cons b vs =>
                have hlen' : (b :: vs).length = es.length + 1 := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hfirst :
                    (deleteVertex G u).toGraph.IsLink e a b := by
                  apply hfor (e, (a, b))
                  simp
                have hqfirst : q a = q b :=
                  q_eq_of_link (hes e (by simp)) hfirst
                have htail :
                    ∀ step ∈ es.zip ((b :: vs).zip (b :: vs).tail),
                      (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
                  intro step hstep
                  apply hfor step
                  have hmem :
                      step = (e, (a, b)) ∨
                        step ∈ es.zip ((b :: vs).zip (b :: vs).tail) :=
                    Or.inr hstep
                  simpa using hmem
                have hEstail : ∀ e' ∈ es, e' ∈ H := by
                  intro e' he'
                  apply hes e'
                  simp [he']
                simp only [List.mem_cons] at hv
                rcases hv with rfl | hv
                · rfl
                · have hqv := ih (b :: vs) hlen' htail hEstail
                    (by simp) v (by simpa using hv)
                  have hqv' : q v = q b := by
                    simpa using hqv
                  simpa using hqv'.trans hqfirst.symm
  have hPhead_mem : x ∈ (pathVertexSet P : Set α) := by
    exact path_vertex_of_list P (list_head_mem P.1.1 hPhead)
  have hPlast_mem : x' ∈ (pathVertexSet P : Set α) := by
    exact path_vertex_of_list P (list_last_mem P.1.1 hPlast)
  have hP'head_mem : x ∈ (pathVertexSet P' : Set α) := by
    exact path_vertex_of_list P' (list_head_mem P'.1.1 hP'head)
  have hP'last_mem : x' ∈ (pathVertexSet P' : Set α) := by
    exact path_vertex_of_list P' (list_last_mem P'.1.1 hP'last)
  have hxU : x ∈ U := by
    change x ∈ (pathVertexSet P : Set α) ∪ (pathVertexSet P' : Set α)
    exact Or.inl hPhead_mem
  have hx'U : x' ∈ U := by
    change x' ∈ (pathVertexSet P : Set α) ∪ (pathVertexSet P' : Set α)
    exact Or.inl hPlast_mem
  have hdel_vertex_subset :
      (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet := by
    intro v hv
    have hv' : v ∈ G.toGraph.vertexSet \ ({u} : Set α) := by
      simpa [deleteVertex] using hv
    exact hv'.1
  have hu_not_del : u ∉ (deleteVertex G u).toGraph.vertexSet := by
    intro hu'
    rw [deleteVertex, Graph.vertexSet_deleteVerts] at hu'
    exact hu'.2 rfl
  have hUdel : U ⊆ (deleteVertex G u).toGraph.vertexSet := by
    intro v hv
    change v ∈ (pathVertexSet P : Set α) ∪ (pathVertexSet P' : Set α) at hv
    rcases hv with hv | hv
    · exact path_vertex_mem P hv
    · exact path_vertex_mem P' hv
  have hUsubG : U ⊆ G.toGraph.vertexSet := hUdel.trans hdel_vertex_subset
  have hu_not_U : u ∉ U := by
    intro hu'
    exact hu_not_del (hUdel hu')
  have hdel_edge_subset :
      (deleteVertex G u).toGraph.edgeSet ⊆ G.toGraph.edgeSet := by
    intro e he
    have he' : e ∈ (G.toGraph.deleteVerts ({u} : Set α)).edgeSet := by
      simpa [deleteVertex] using he
    rw [Graph.edgeSet_deleteVerts] at he'
    rcases he' with ⟨a, b, hab, ha, hb⟩
    exact hab.edge_mem
  have hHedge : H ⊆ G.toGraph.edgeSet := by
    intro e he
    have he' : e ∈ (pathEdgeSet P : Set β) ∨
        e ∈ (pathEdgeSet P' : Set β) := by
      simpa [H] using he
    rcases he' with he' | he'
    · exact hdel_edge_subset (path_edge_mem P he')
    · exact hdel_edge_subset (path_edge_mem P' he')
  have hHend :
      ∀ e ∈ H, G.source e ∈ U ∧ G.target e ∈ U := by
    intro e he
    have he' : e ∈ (pathEdgeSet P : Set β) ∨
        e ∈ (pathEdgeSet P' : Set β) := by
      simpa [H] using he
    rcases he' with he' | he'
    · have hend := path_edge_endpoints P he'
      exact ⟨by
          change G.source e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inl hend.1,
        by
          change G.target e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inl hend.2⟩
    · have hend := path_edge_endpoints P' he'
      exact ⟨by
          change G.source e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inr hend.1,
        by
          change G.target e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inr hend.2⟩
  have hclosed : ∀ e ∈ H,
      G.source e ∈ U ↔ G.target e ∈ U := by
    intro e he
    exact ⟨fun _ => (hHend e he).2, fun _ => (hHend e he).1⟩
  have hHroot : H ∩ incidentEdges G u = ∅ := by
    ext e
    constructor
    · intro he
      exfalso
      have heH : e ∈ H := he.1
      have heInc : G.toGraph.Inc e u := by
        simpa [incidentEdges] using he.2
      rcases heInc with ⟨v, hlink⟩
      have hst := G.isLink_source_target e (hHedge heH)
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · have huU : u ∈ U := by
          rw [h.1]
          exact (hHend e heH).1
        exact hu_not_U huU
      · have huU : u ∈ U := by
          rw [h.1]
          exact (hHend e heH).2
        exact hu_not_U huU
    · intro he
      simp at he
  have hfirst : P.1.1.head? = P'.1.1.head? := by
    calc
      P.1.1.head? = some x := hPhead
      _ = P'.1.1.head? := hP'head.symm
  have hlast : P.1.1.getLast? = P'.1.1.getLast? := by
    calc
      P.1.1.getLast? = some x' := hPlast
      _ = P'.1.1.getLast? := hP'last.symm
  have hparity :
      ∀ v ∈ U, Even (Multiset.countP (fun z => z = v) occurrences) := by
    intro v hv
    have hp := pathUnion_even_incidence P P' hfirst hlast hdisj
    dsimp only at hp
    apply hp v
    simpa [U] using hv
  have hset_even :
      ∀ v,
        Even
          ((H ∩ {e : β | G.source e = v}).ncard +
            (H ∩ {e : β | G.target e = v}).ncard) := by
    intro v
    have hprovider :=
      pathUnion_even_set_incidence P P' hfirst hlast hdisj hP_nodup hP'_nodup
    dsimp only at hprovider
    have hsource :
        (↑((pathEdgeSet P ∪ pathEdgeSet P').filter
          (fun e => (deleteVertex G u).source e = v)) : Set β) =
          H ∩ {e : β | G.source e = v} := by
      ext e
      simp only [H, deleteVertex, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe]
      erw [Finset.mem_filter,Finset.mem_union]
    have htarget :
        (↑((pathEdgeSet P ∪ pathEdgeSet P').filter
          (fun e => (deleteVertex G u).target e = v)) : Set β) =
          H ∩ {e : β | G.target e = v} := by
      ext e
      simp only [H, deleteVertex, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe]
      erw [Finset.mem_filter,Finset.mem_union]
    rw [← hsource, ← htarget]
    exact hprovider v
  have hEsP : ∀ e ∈ P.1.2, e ∈ H := by
    intro e he
    change e ∈ (pathEdgeSet P : Set β) ∪ (pathEdgeSet P' : Set β)
    exact Or.inl (by simpa [pathEdgeSet] using he)
  have hEsP' : ∀ e ∈ P'.1.2, e ∈ H := by
    intro e he
    change e ∈ (pathEdgeSet P : Set β) ∪ (pathEdgeSet P' : Set β)
    exact Or.inr (by simpa [pathEdgeSet] using he)
  have hforP :
      ∀ step ∈ P.1.2.zip (P.1.1.zip P.1.1.tail),
        (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
    intro step hstep
    exact (List.forall_iff_forall_mem.mp P.2.2.2.2) step hstep
  have hforP' :
      ∀ step ∈ P'.1.2.zip (P'.1.1.zip P'.1.1.tail),
        (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
    intro step hstep
    exact (List.forall_iff_forall_mem.mp P'.2.2.2.2) step hstep
  have hneP : P.1.1 ≠ [] := by
    intro h
    have hlen := P.2.1
    simp [h] at hlen
  have hneP' : P'.1.1 ≠ [] := by
    intro h
    have hlen := P'.2.1
    simp [h] at hlen
  have hqP : ∀ v ∈ P.1.1, q v = q x := by
    intro v hv
    have hqv := list_q_mem P.1.1 P.1.2 P.2.1 hforP hEsP hneP v hv
    have hhead := head_value_eq P.1.1 hneP hPhead
    calc
      q v = q (P.1.1.head hneP) := hqv
      _ = q x := by rw [hhead]
  have hqP' : ∀ v ∈ P'.1.1, q v = q x := by
    intro v hv
    have hqv := list_q_mem P'.1.1 P'.1.2 P'.2.1 hforP' hEsP' hneP' v hv
    have hhead := head_value_eq P'.1.1 hneP' hP'head
    calc
      q v = q (P'.1.1.head hneP') := hqv
      _ = q x := by rw [hhead]
  have hw : ∀ v ∈ U, q v = q x := by
    intro v hv
    change v ∈ (pathVertexSet P : Set α) ∪
      (pathVertexSet P' : Set α) at hv
    rcases hv with hv | hv
    · exact hqP v (path_vertex_list_mem P hv)
    · exact hqP' v (path_vertex_list_mem P' hv)
  have hHfinite : H.Finite := G.edgeSet_finite.subset hHedge
  have hUfinite : U.Finite :=
    (deleteVertex G u).vertexSet_finite.subset hUdel
  have hxG : x ∈ G.toGraph.vertexSet := hdel_vertex_subset hx
  have hxG1 : q x ∈ G1.toGraph.vertexSet := by
    simpa [q, G1] using contract_vertex_mem G H x hxG
  let w : G1.toGraph.vertexSet := ⟨q x, hxG1⟩
  have hfiber : ∀ v, q v = w.1 ↔ v ∈ U := by
    have hf := identifyEndsMap_fiber_eq_of_closed G H U (q x)
      ⟨x, hxU⟩ hclosed hw
    simpa [w] using hf
  have hu1neq : u1 ≠ w.1 := by
    intro h
    have huU : u ∈ U := by
      apply (hfiber u).mp
      simpa [u1] using h
    exact hu_not_U huU
  have hu1mem : u1 ∈ G1.toGraph.vertexSet := by
    simpa [u1, q, G1] using contract_vertex_mem G H u hu
  have hG1 : IsTwoEdgeConnected G1 := by
    simpa [G1] using contract_isTwoEdgeConnected G H hG
  have hvertex :
      G1.toGraph.vertexSet = q '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges (Graph.map q G.toGraph) H).vertexSet =
      q '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  have hmeasure :
      G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard := by
    rw [hvertex]
    exact Set.ncard_image_le G.vertexSet_finite
  refine ⟨w, ?_, hHfinite, hUfinite, hxU, hx'U, hUdel,
    hdel_vertex_subset, hu_not_U, hHedge, hHend, hclosed, hHroot,
    hparity, hset_even, hfiber, hu1neq, hu1mem, hG1, hmeasure⟩
  rfl

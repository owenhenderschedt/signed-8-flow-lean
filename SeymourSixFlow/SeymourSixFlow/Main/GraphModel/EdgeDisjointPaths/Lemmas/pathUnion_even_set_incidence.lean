-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Algebra.Group.Even
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgeDisjoint
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathVertexSet
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Lemmas.pathUnion_even_incidence
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

private lemma pathUnion_even_set_incidence_forall_head {γ : Type*}
    {p : γ → Prop} {a : γ} {l : List γ} (h : (a :: l).Forall p) : p a :=
  ((List.forall_cons p a l).mp h).1

private lemma pathUnion_even_set_incidence_forall_tail {γ : Type*}
    {p : γ → Prop} {a : γ} {l : List γ} (h : (a :: l).Forall p) : l.Forall p :=
  ((List.forall_cons p a l).mp h).2

/--
# lean-constellation target

Let G be a finite directed multigraph, and let P and P′ be canonical `EdgePath`s over G with the
same first (head/start) vertex and the same last (end) vertex; the common endpoints may coincide.
Assume `EdgeDisjoint P P′`, and assume that the global edge-label list components `P.1.2` and
`P′.1.2` are each `List.Nodup`. Define the finite global-label support

`H := pathEdgeSet P ∪ pathEdgeSet P′`.

For every queried vertex v of G, let Sᵥ(H) be the finite set of labels e in H whose directed source
(initial vertex) in G is v, and let Tᵥ(H) be the finite set of labels e in H whose directed target
(terminal vertex) in G is v. Equivalently, these are the source and target `Finset.filter`
collections of H, regarded as finite sets for `Set.ncard`. Then the exact parity conclusion is

`Even (Set.ncard Sᵥ(H) + Set.ncard Tᵥ(H))`.

The source and target collections are separate incidence-slot sets: a loop label with both ends at v
belongs once to each collection and contributes two to the sum, while distinct parallel labels
remain distinct global elements. The paths and H retain the canonical orientation-agnostic
`Graph.IsLink` multigraph semantics; no simplicity, nonempty-path, connectivity, flow, contraction,
or SimpleGraph assumption is added.
-/
lemma pathUnion_even_set_incidence {α β : Type*}
    {G : FiniteDirectedMultigraph α β}
    (p q : EdgePath G)
    (hfirst : p.1.1.head? = q.1.1.head?)
    (hlast : p.1.1.getLast? = q.1.1.getLast?)
    (hdisjoint : EdgeDisjoint p q)
    (hp_nodup : List.Nodup p.1.2)
    (hq_nodup : List.Nodup q.1.2) :
    letI : DecidableEq α := Classical.decEq α
    letI : DecidableEq β := Classical.decEq β
    let H : Finset β := pathEdgeSet p ∪ pathEdgeSet q
    ∀ v : α,
      Even
        (Set.ncard (↑(H.filter (fun e => G.source e = v)) : Set β) +
          Set.ncard (↑(H.filter (fun e => G.target e = v)) : Set β)) := by
  classical
  dsimp only
  have hcount :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (es.zip (vs.zip vs.tail)).Forall
          (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) →
        List.Nodup es →
        ∀ v : α,
          (List.filter (fun e => decide (G.source e = v)) es).length +
              (List.filter (fun e => decide (G.target e = v)) es).length =
            Multiset.countP (fun w => w = v)
              (Multiset.ofList
                ((es.zip (vs.zip vs.tail)).flatMap
                  (fun step => [step.2.1, step.2.2]))) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hsteps hnodup v
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest => simp at hlen
    | cons e es ih =>
        intro hlen hsteps hnodup v
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp at hlen
            | cons b rest =>
                have hlen' : (b :: rest).length = es.length + 1 := by
                  simpa using congrArg Nat.succ hlen
                have hhead : G.toGraph.IsLink e a b := by
                  simpa using
                    pathUnion_even_set_incidence_forall_head hsteps
                have htail0 :=
                  pathUnion_even_set_incidence_forall_tail hsteps
                change (es.zip ((b :: rest).zip (b :: rest).tail)).Forall
                  (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) at htail0
                have htail := htail0
                have hnodup' : List.Nodup es := hnodup.tail
                have hcount' := ih (b :: rest) hlen' htail hnodup' v
                have hst : G.toGraph.IsLink e (G.source e) (G.target e) :=
                  G.isLink_source_target e hhead.edge_mem
                rcases hhead.eq_and_eq_or_eq_and_eq hst with
                  ⟨hsa, htb⟩ | ⟨hta, hsb⟩
                · subst a
                  subst b
                  by_cases hs : G.source e = v
                  all_goals by_cases htarget : G.target e = v
                  all_goals simp [List.tail_cons, List.zip_cons_cons,
                    List.flatMap_cons, List.cons_append, List.nil_append,
                    hs, htarget] at *
                  all_goals omega
                · subst a
                  subst b
                  by_cases hs : G.source e = v
                  all_goals by_cases htarget : G.target e = v
                  all_goals simp [List.tail_cons, List.zip_cons_cons,
                    List.flatMap_cons, List.cons_append, List.nil_append,
                    hs, htarget, Nat.add_comm] at *
                  all_goals omega
  have hocc_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        ∀ x ∈ (es.zip (vs.zip vs.tail)).flatMap
            (fun step => [step.2.1, step.2.2]),
          x ∈ vs := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen x hx
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp at hx
            | cons b rest => simp at hlen
    | cons e es ih =>
        intro hlen x hx
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp at hlen
            | cons b rest =>
                have hlen' : (b :: rest).length = es.length + 1 := by
                  simpa using congrArg Nat.succ hlen
                have hx' : x = a ∨ x = b ∨
                    x ∈ (es.zip ((b :: rest).zip (b :: rest).tail)).flatMap
                      (fun step => [step.2.1, step.2.2]) := by
                  simpa [List.tail_cons, List.zip_cons_cons, List.flatMap_cons,
                    List.cons_append, List.nil_append] using hx
                rcases hx' with rfl | rfl | hx'
                · simp
                · simp
                · exact List.mem_cons_of_mem a (ih (b :: rest) hlen' x hx')
  have hset_ncard (s : Finset β) : Set.ncard (↑s : Set β) = s.card := by
    simp [Set.ncard_eq_toFinset_card]
  have hbridge :
      ∀ (r : EdgePath G) (hr : List.Nodup r.1.2) (w : α),
        Set.ncard (↑((pathEdgeSet r).filter (fun e => G.source e = w)) : Set β) +
            Set.ncard (↑((pathEdgeSet r).filter (fun e => G.target e = w)) : Set β) =
          Multiset.countP (fun z => z = w)
            (Multiset.ofList
              ((r.1.2.zip (r.1.1.zip r.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2]))) := by
    intro r hr w
    have hc := hcount r.1.1 r.1.2 r.2.1 r.2.2.2.2 hr w
    have hsfilter :
        (pathEdgeSet r).filter (fun e => G.source e = w) =
          (r.1.2.filter (fun e => decide (G.source e = w))).toFinset := by
      unfold pathEdgeSet
      ext e
      simp
    have htfilter :
        (pathEdgeSet r).filter (fun e => G.target e = w) =
          (r.1.2.filter (fun e => decide (G.target e = w))).toFinset := by
      unfold pathEdgeSet
      ext e
      simp
    rw [hset_ncard, hset_ncard, hsfilter, htfilter,
      List.toFinset_card_of_nodup (hr.filter _),
      List.toFinset_card_of_nodup (hr.filter _)]
    exact hc
  intro v
  have hs_union :
      (pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.source e = v) =
        (pathEdgeSet p).filter (fun e => G.source e = v) ∪
          (pathEdgeSet q).filter (fun e => G.source e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hep | heq, hv⟩
      · exact Or.inl ⟨hep, hv⟩
      · exact Or.inr ⟨heq, hv⟩
    · rintro (⟨hep, hv⟩ | ⟨heq, hv⟩)
      · exact ⟨Or.inl hep, hv⟩
      · exact ⟨Or.inr heq, hv⟩
  have ht_union :
      (pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.target e = v) =
        (pathEdgeSet p).filter (fun e => G.target e = v) ∪
          (pathEdgeSet q).filter (fun e => G.target e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hep | heq, hv⟩
      · exact Or.inl ⟨hep, hv⟩
      · exact Or.inr ⟨heq, hv⟩
    · rintro (⟨hep, hv⟩ | ⟨heq, hv⟩)
      · exact ⟨Or.inl hep, hv⟩
      · exact ⟨Or.inr heq, hv⟩
  have hab : Disjoint (pathEdgeSet p) (pathEdgeSet q) := hdisjoint
  have hs_disjoint :
      Disjoint ((pathEdgeSet p).filter (fun e => G.source e = v))
        ((pathEdgeSet q).filter (fun e => G.source e = v)) := by
    rw [Finset.disjoint_left] at hab ⊢
    intro e hep heq
    exact hab (Finset.mem_filter.mp hep).1 (Finset.mem_filter.mp heq).1
  have ht_disjoint :
      Disjoint ((pathEdgeSet p).filter (fun e => G.target e = v))
        ((pathEdgeSet q).filter (fun e => G.target e = v)) := by
    rw [Finset.disjoint_left] at hab ⊢
    intro e hep heq
    exact hab (Finset.mem_filter.mp hep).1 (Finset.mem_filter.mp heq).1
  have hs_card :
      ((pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.source e = v)).card =
        ((pathEdgeSet p).filter (fun e => G.source e = v)).card +
          ((pathEdgeSet q).filter (fun e => G.source e = v)).card := by
    rw [hs_union]
    exact (Finset.card_union_eq_card_add_card).2 hs_disjoint
  have ht_card :
      ((pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.target e = v)).card =
        ((pathEdgeSet p).filter (fun e => G.target e = v)).card +
          ((pathEdgeSet q).filter (fun e => G.target e = v)).card := by
    rw [ht_union]
    exact (Finset.card_union_eq_card_add_card).2 ht_disjoint
  have hp_card :
      ((pathEdgeSet p).filter (fun e => G.source e = v)).card +
          ((pathEdgeSet p).filter (fun e => G.target e = v)).card =
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) := by
    rw [← hset_ncard, ← hset_ncard]
    exact hbridge p hp_nodup v
  have hq_card :
      ((pathEdgeSet q).filter (fun e => G.source e = v)).card +
          ((pathEdgeSet q).filter (fun e => G.target e = v)).card =
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) := by
    rw [← hset_ncard, ← hset_ncard]
    exact hbridge q hq_nodup v
  have hidentity :
      Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
        (fun e => G.source e = v)) : Set β) +
          Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
            (fun e => G.target e = v)) : Set β) =
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            (((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])) ++
              ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) := by
    calc
      Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
          (fun e => G.source e = v)) : Set β) +
            Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
              (fun e => G.target e = v)) : Set β) =
          ((pathEdgeSet p ∪ pathEdgeSet q).filter
              (fun e => G.source e = v)).card +
            ((pathEdgeSet p ∪ pathEdgeSet q).filter
              (fun e => G.target e = v)).card := by
            rw [hset_ncard, hset_ncard]
      _ = ((pathEdgeSet p).filter (fun e => G.source e = v)).card +
            ((pathEdgeSet q).filter (fun e => G.source e = v)).card +
            (((pathEdgeSet p).filter (fun e => G.target e = v)).card +
              ((pathEdgeSet q).filter (fun e => G.target e = v)).card) := by
            rw [hs_card, ht_card]
      _ = (((pathEdgeSet p).filter (fun e => G.source e = v)).card +
            ((pathEdgeSet p).filter (fun e => G.target e = v)).card) +
            (((pathEdgeSet q).filter (fun e => G.source e = v)).card +
              ((pathEdgeSet q).filter (fun e => G.target e = v)).card) := by
            omega
      _ = Multiset.countP (fun z => z = v)
            (Multiset.ofList
              ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2]))) +
            Multiset.countP (fun z => z = v)
              (Multiset.ofList
                ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                  (fun step => [step.2.1, step.2.2]))) := by
            rw [hp_card, hq_card]
      _ = Multiset.countP (fun z => z = v)
          (Multiset.ofList
            (((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])) ++
              ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) := by
            rw [← Multiset.coe_add, Multiset.countP_add]
  have hpar := pathUnion_even_incidence p q hfirst hlast hdisjoint
  dsimp only at hpar
  by_cases hv : v ∈ pathVertexSet p ∪ pathVertexSet q
  · rw [hidentity]
    exact hpar v hv
  · have hvp : v ∉ pathVertexSet p := by
      intro hvp
      exact hv (Finset.mem_union.mpr (Or.inl hvp))
    have hvq : v ∉ pathVertexSet q := by
      intro hvq
      exact hv (Finset.mem_union.mpr (Or.inr hvq))
    have hvp_list : v ∉ p.1.1 := by
      intro hvlist
      apply hvp
      simp only [pathVertexSet]
      simp [List.mem_toFinset, hvlist]
    have hvq_list : v ∉ q.1.1 := by
      intro hvlist
      apply hvq
      simp only [pathVertexSet]
      simp [List.mem_toFinset, hvlist]
    have hp_zero :
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) = 0 := by
      apply (Multiset.countP_eq_zero).2
      intro x hx hxeq
      apply hvp_list
      have hxlist : x ∈
          ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2])) := by
        simpa using hx
      have hxmem := hocc_mem p.1.1 p.1.2 p.2.1 x hxlist
      simpa [hxeq] using hxmem
    have hq_zero :
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) = 0 := by
      apply (Multiset.countP_eq_zero).2
      intro x hx hxeq
      apply hvq_list
      have hxlist : x ∈
          ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2])) := by
        simpa using hx
      have hxmem := hocc_mem q.1.1 q.1.2 q.2.1 x hxlist
      simpa [hxeq] using hxmem
    have hzero :
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            (((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])) ++
              ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) = 0 := by
      rw [← Multiset.coe_add, Multiset.countP_add, hp_zero, hq_zero]
    rw [hidentity, hzero]
    exact Even.zero

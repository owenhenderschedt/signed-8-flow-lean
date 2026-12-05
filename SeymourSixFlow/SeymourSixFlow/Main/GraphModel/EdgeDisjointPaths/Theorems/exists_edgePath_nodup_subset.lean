-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Find
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

private def edgePath_singleton
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    {v : α} (hv : v ∈ G.toGraph.vertexSet) : EdgePath G := by
  refine ⟨([v], []), ?_⟩
  refine ⟨by simp, ?_, by simp, by simp⟩
  intro w hw
  have hwv : w = v := by simpa using hw
  subst w
  exact hv

private lemma list_forall_head
    {γ : Type*} {p : γ → Prop} {a : γ} {l : List γ}
    (h : List.Forall p (a :: l)) : p a := by
  exact ((List.forall_cons p a l).mp h).1

private lemma list_forall_tail
    {γ : Type*} {p : γ → Prop} {a : γ} {l : List γ}
    (h : List.Forall p (a :: l)) : List.Forall p l := by
  exact ((List.forall_cons p a l).mp h).2

private lemma list_forall_cons
    {γ : Type*} {p : γ → Prop} {a : γ} {l : List γ}
    (ha : p a) (hl : List.Forall p l) : List.Forall p (a :: l) := by
  exact (List.forall_cons p a l).mpr ⟨ha, hl⟩

private lemma edgePath_tail_of_data
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    {v w : α} {vs : List α} {e : β} {es : List β}
    (hlen : (v :: w :: vs).length = (e :: es).length + 1)
    (hvmem : ∀ x ∈ v :: w :: vs, x ∈ G.toGraph.vertexSet)
    (hemem : ∀ d ∈ e :: es, d ∈ G.toGraph.edgeSet)
    (hsteps :
      ((e :: es).zip ((v :: w :: vs).zip (v :: w :: vs).tail)).Forall
        (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2)) :
    (w :: vs).length = es.length + 1 ∧
      (∀ x ∈ w :: vs, x ∈ G.toGraph.vertexSet) ∧
        (∀ d ∈ es, d ∈ G.toGraph.edgeSet) ∧
          (es.zip ((w :: vs).zip (w :: vs).tail)).Forall
            (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
  · intro x hx
    apply hvmem x
    change x ∈ w :: vs at hx
    exact List.mem_cons_of_mem v hx
  · intro d hd
    apply hemem d
    exact List.mem_cons_of_mem e hd
  · exact list_forall_tail
      (p := fun step : β × (α × α) =>
        G.toGraph.IsLink step.1 step.2.1 step.2.2)
      (a := (e, (v, w))) hsteps

private lemma edgePath_prepend
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (q : EdgePath G) {v w : α} {e : β}
    (hhead : q.1.1.head? = some w)
    (hlink : G.toGraph.IsLink e v w) :
    ∃ r : EdgePath G,
      r.1.1.head? = some v ∧
        r.1.1.getLast? = q.1.1.getLast? ∧
          r.1.2 = e :: q.1.2 := by
  cases hq : q.1.1 with
  | nil =>
      simp [hq] at hhead
  | cons x xs =>
      have hx : x = w := by
        rw [hq] at hhead
        simpa using hhead
      subst x
      have hlen := q.2.1
      have hvmem := q.2.2.1
      have hemem := q.2.2.2.1
      have hsteps := q.2.2.2.2
      rw [hq] at hlen hvmem hsteps
      refine ⟨⟨(v :: w :: xs, e :: q.1.2), ?_⟩, by simp, ?_, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hlink.left_mem
          · apply hvmem z
            simpa only [List.mem_cons] using hz
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact hlink.edge_mem
          · exact hemem d hd
        · change List.Forall _
            ((e, (v, w)) ::
              (q.1.2.zip ((w :: xs).zip (w :: xs).tail)))
          exact list_forall_cons hlink hsteps
      · change (v :: w :: xs).getLast? = (w :: xs).getLast?
        simp only [List.getLast?_cons_cons]

private lemma edgePath_split_edge_aux
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (e : β) :
    ∀ (vs : List α) (es : List β),
      vs.length = es.length + 1 →
        (∀ x ∈ vs, x ∈ G.toGraph.vertexSet) →
          (∀ d ∈ es, d ∈ G.toGraph.edgeSet) →
            (es.zip (vs.zip vs.tail)).Forall
                (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) →
              e ∈ es →
                ∃ (a b : α) (r : EdgePath G) (pre : List β),
                  G.toGraph.IsLink e a b ∧
                    r.1.1.head? = some b ∧
                      r.1.1.getLast? = vs.getLast? ∧
                        es = pre ++ [e] ++ r.1.2 := by
  intro vs es
  induction es generalizing vs with
  | nil =>
      intro hlen hvmem hemem hsteps he
      simp at he
  | cons d ds ih =>
      intro hlen hvmem hemem hsteps he
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              simp at hlen
          | cons w ws =>
              have hlen' : (w :: ws).length = ds.length + 1 := by
                simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
              have hvmem' :
                  ∀ x ∈ w :: ws, x ∈ G.toGraph.vertexSet := by
                intro x hx
                apply hvmem x
                exact List.mem_cons_of_mem v hx
              have hemem' :
                  ∀ d' ∈ ds, d' ∈ G.toGraph.edgeSet := by
                intro d' hd'
                apply hemem d'
                exact List.mem_cons_of_mem d hd'
              have hsteps' :
                  (ds.zip ((w :: ws).zip (w :: ws).tail)).Forall
                    (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) := by
                exact list_forall_tail
                  (p := fun step : β × (α × α) =>
                    G.toGraph.IsLink step.1 step.2.1 step.2.2)
                  (a := (d, (v, w))) hsteps
              simp only [List.mem_cons] at he
              rcases he with hde | heds
              · subst d
                have hlink : G.toGraph.IsLink e v w := by
                  exact list_forall_head
                    (p := fun step : β × (α × α) =>
                      G.toGraph.IsLink step.1 step.2.1 step.2.2)
                    (a := (e, (v, w))) hsteps
                refine
                  ⟨v, w, ⟨(w :: ws, ds),
                    edgePath_tail_of_data hlen hvmem hemem hsteps⟩, [],
                    hlink, ?_, ?_, ?_⟩
                · simp
                · simp only [List.getLast?_cons_cons]
                · simp
              · obtain ⟨a, b, r, pre, hab, hhead, hlast, hdecomp⟩ :=
                  ih (vs := w :: ws) hlen' hvmem' hemem' hsteps' heds
                refine ⟨a, b, r, d :: pre, hab, hhead, ?_, ?_⟩
                · simpa only [List.getLast?_cons_cons] using hlast
                · simp [hdecomp, List.append_assoc]

private lemma edgePath_split_edge
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (p : EdgePath G) (e : β) (he : e ∈ p.1.2) :
    ∃ (a b : α) (r : EdgePath G) (pre : List β),
      G.toGraph.IsLink e a b ∧
        r.1.1.head? = some b ∧
          r.1.1.getLast? = p.1.1.getLast? ∧
            p.1.2 = pre ++ [e] ++ r.1.2 := by
  exact edgePath_split_edge_aux e p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1
    p.2.2.2.2 he

private lemma list_sublist_append_right
    {γ : Type*} (pre suffix : List γ) :
    suffix.Sublist (pre ++ suffix) := by
  induction pre with
  | nil =>
      exact List.Sublist.refl suffix
  | cons a pre ih =>
      exact List.Sublist.cons a ih

private lemma edgePath_nodup_aux
    {α β : Type*} {G : FiniteDirectedMultigraph α β} :
    ∀ (vs : List α) (es : List β),
      vs.length = es.length + 1 →
        (∀ x ∈ vs, x ∈ G.toGraph.vertexSet) →
          (∀ d ∈ es, d ∈ G.toGraph.edgeSet) →
            (es.zip (vs.zip vs.tail)).Forall
                (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) →
              ∃ q : EdgePath G,
                q.1.1.head? = vs.head? ∧
                q.1.1.getLast? = vs.getLast? ∧
                  List.Nodup q.1.2 ∧
                      (∀ d ∈ q.1.2, d ∈ es) ∧
                        q.1.2.Sublist es := by
  intro vs es
  induction es generalizing vs with
  | nil =>
      intro hlen hvmem hemem hsteps
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              refine
                ⟨edgePath_singleton (hvmem v (by simp)),
                  by simp [edgePath_singleton],
                  by simp [edgePath_singleton],
                  by simp [edgePath_singleton], ?_, ?_⟩
              · intro d hd
                simp [edgePath_singleton] at hd
              · exact List.Sublist.slnil
          | cons w ws =>
              simp at hlen
  | cons d ds ih =>
      intro hlen hvmem hemem hsteps
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              simp at hlen
          | cons w ws =>
              have hlen' : (w :: ws).length = ds.length + 1 := by
                simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
              have hvmem' :
                  ∀ x ∈ w :: ws, x ∈ G.toGraph.vertexSet := by
                intro x hx
                apply hvmem x
                exact List.mem_cons_of_mem v hx
              have hemem' :
                  ∀ d' ∈ ds, d' ∈ G.toGraph.edgeSet := by
                intro d' hd'
                apply hemem d'
                exact List.mem_cons_of_mem d hd'
              have hsteps' :
                  (ds.zip ((w :: ws).zip (w :: ws).tail)).Forall
                    (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) := by
                exact list_forall_tail
                  (p := fun step : β × (α × α) =>
                    G.toGraph.IsLink step.1 step.2.1 step.2.2)
                  (a := (d, (v, w))) hsteps
              have hlink : G.toGraph.IsLink d v w := by
                exact list_forall_head
                  (p := fun step : β × (α × α) =>
                    G.toGraph.IsLink step.1 step.2.1 step.2.2)
                  (a := (d, (v, w))) hsteps
              obtain ⟨t, ht_head, ht_last, ht_nodup, ht_mem, ht_sub⟩ :=
                ih (vs := w :: ws) hlen' hvmem' hemem' hsteps'
              by_cases hd_absent : d ∉ t.1.2
              · obtain ⟨q, hq_head, hq_last, hq_edges⟩ :=
                  edgePath_prepend t ht_head hlink
                refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
                · simpa using hq_head
                · simpa only [List.getLast?_cons_cons] using hq_last.trans ht_last
                · rw [hq_edges]
                  exact List.Nodup.cons hd_absent ht_nodup
                · intro d' hd'
                  rw [hq_edges] at hd'
                  simp only [List.mem_cons] at hd'
                  rcases hd' with rfl | hd'
                  · simp
                  · exact List.mem_cons_of_mem d (ht_mem d' hd')
                · rw [hq_edges]
                  exact List.Sublist.cons_cons d ht_sub
              · have hd_mem : d ∈ t.1.2 := by
                  by_contra h
                  exact hd_absent h
                obtain ⟨a, b, r, pre, hab, hr_head, hr_last, hdecomp⟩ :=
                  edgePath_split_edge t d hd_mem
                have hwhole :
                    List.Nodup (pre ++ [d] ++ r.1.2) := by
                  simpa [hdecomp] using ht_nodup
                have her : List.Nodup (d :: r.1.2) := by
                  apply List.Nodup.of_append_right
                  simpa [List.append_assoc] using hwhole
                have hr_nodup : List.Nodup r.1.2 :=
                  List.Nodup.of_cons her
                have hedge_mem_r :
                    ∀ d' ∈ r.1.2, d' ∈ ds := by
                  intro d' hd'
                  exact ht_mem d' (by
                    rw [hdecomp]
                    simp only [List.mem_append, List.mem_cons]
                    exact Or.inr hd')
                have hr_sub_t : r.1.2.Sublist t.1.2 := by
                  rw [hdecomp]
                  exact list_sublist_append_right (pre ++ [d]) r.1.2
                have hr_sub_ds : r.1.2.Sublist ds :=
                  hr_sub_t.trans ht_sub
                rcases hlink.eq_and_eq_or_eq_and_eq hab with
                  ⟨hva, hwb⟩ | ⟨hvb, hwa⟩
                · have hr_head' : r.1.1.head? = some w := by
                    simpa [hwb] using hr_head
                  obtain ⟨q, hq_head, hq_last, hq_edges⟩ :=
                    edgePath_prepend r hr_head' hlink
                  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
                  · simpa using hq_head
                  · simpa only [List.getLast?_cons_cons] using
                      hq_last.trans (hr_last.trans ht_last)
                  · rw [hq_edges]
                    exact her
                  · intro d' hd'
                    rw [hq_edges] at hd'
                    simp only [List.mem_cons] at hd'
                    rcases hd' with rfl | hd'
                    · simp
                    · exact List.mem_cons_of_mem d (hedge_mem_r d' hd')
                  · rw [hq_edges]
                    exact List.Sublist.cons_cons d hr_sub_ds
                · have hr_head' : r.1.1.head? = some v := by
                    simpa [hvb] using hr_head
                  refine ⟨r, ?_, ?_, hr_nodup, ?_, ?_⟩
                  · exact hr_head'
                  · exact hr_last.trans ht_last
                  · intro d' hd'
                    exact List.mem_cons_of_mem d (hedge_mem_r d' hd')
                  · exact List.Sublist.cons d hr_sub_ds

private lemma edgePath_shorter_of_duplicate
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (p : EdgePath G) {e : β} {i j : Fin p.1.2.length}
    (hij : i < j) (hei : e = p.1.2.get i) (hej : e = p.1.2.get j) :
    ∃ q : EdgePath G,
      q.1.1.head? = p.1.1.head? ∧
        q.1.1.getLast? = p.1.1.getLast? ∧
          List.Nodup q.1.2 ∧
            (∀ d ∈ q.1.2, d ∈ p.1.2) ∧
                q.1.2.Sublist p.1.2 ∧
                q.1.2.length < p.1.2.length := by
  have hdup : p.1.2.Duplicate e :=
    (List.duplicate_iff_exists_distinct_get).2 ⟨i, j, hij, hei, hej⟩
  obtain ⟨q, hhead, hlast, hnodup, hmem, hsub⟩ :=
    edgePath_nodup_aux p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hle : q.1.2.length ≤ p.1.2.length := hsub.length_le
  have hne : ¬q.1.2.length = p.1.2.length := by
    intro heq
    have hlists : q.1.2 = p.1.2 := hsub.eq_of_length heq
    apply hdup.not_nodup
    rw [← hlists]
    exact hnodup
  refine ⟨q, hhead, hlast, hnodup, hmem, hsub, ?_⟩
  exact Nat.lt_of_le_of_ne hle hne

/--
# lean-constellation target

For every finite directed multigraph G and every canonical `EdgePath` P in G, there exists a
canonical `EdgePath` Q in G such that:

1. Q has the same initial (head/start) vertex and the same terminal (last/end) vertex as P,
including when the two endpoints coincide.
2. The list of global edge labels traversed by Q is `List.Nodup`.
3. The canonical finite global-label support of Q is contained in that of P: `pathEdgeSet Q ⊆
pathEdgeSet P`.

The conclusion remains in the canonical orientation-agnostic `Graph.IsLink` path carrier, so global
edge-label identity is preserved, including for loops and parallel edge labels; no simplicity,
connectivity, or other additional hypotheses are assumed.
-/
theorem exists_edgePath_nodup_subset
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (P : EdgePath G) :
    ∃ Q : EdgePath G,
      Q.1.1.head? = P.1.1.head? ∧
        Q.1.1.getLast? = P.1.1.getLast? ∧
            List.Nodup Q.1.2 ∧
            pathEdgeSet Q ⊆ pathEdgeSet P := by
  classical
  let admissible : EdgePath G → Prop := fun S =>
    S.1.1.head? = P.1.1.head? ∧
      S.1.1.getLast? = P.1.1.getLast? ∧
        pathEdgeSet S ⊆ pathEdgeSet P
  have hP_admissible : admissible P := by
    dsimp [admissible]
    exact ⟨rfl, rfl, by intro d hd; exact hd⟩
  have hlengths :
      ∃ n : ℕ, ∃ S : EdgePath G, admissible S ∧ S.1.2.length = n := by
    exact ⟨P.1.2.length, P, hP_admissible, rfl⟩
  let n : ℕ := Nat.find hlengths
  have hmin_exists :
      ∃ Q : EdgePath G, admissible Q ∧ Q.1.2.length = n := by
    simpa [n] using (Nat.find_spec hlengths)
  obtain ⟨Q, hQ_admissible, hQ_length⟩ := hmin_exists
  have hmin : ∀ S : EdgePath G, admissible S → n ≤ S.1.2.length := by
    intro S hS
    simpa [n] using (Nat.find_min' hlengths ⟨S, hS, rfl⟩)
  by_cases hnodup : List.Nodup Q.1.2
  · exact ⟨Q, hQ_admissible.1, hQ_admissible.2.1, hnodup,
      hQ_admissible.2.2⟩
  · obtain ⟨e, hdup⟩ :=
      (List.exists_duplicate_iff_not_nodup).2 hnodup
    obtain ⟨i, j, hij, hei, hej⟩ :=
      (List.duplicate_iff_exists_distinct_get).1 hdup
    obtain ⟨R, hR_head, hR_last, hR_nodup, hR_mem, hR_sub, hR_short⟩ :=
      edgePath_shorter_of_duplicate Q hij hei hej
    have hR_support : pathEdgeSet R ⊆ pathEdgeSet P := by
      intro d hd
      have hdR : d ∈ R.1.2 := by
        simpa [pathEdgeSet] using hd
      have hdQ : d ∈ Q.1.2 := hR_mem d hdR
      have hdQ_support : d ∈ pathEdgeSet Q := by
        simpa [pathEdgeSet] using hdQ
      exact hQ_admissible.2.2 hdQ_support
    have hR_admissible : admissible R := by
      exact ⟨hR_head.trans hQ_admissible.1,
        hR_last.trans hQ_admissible.2.1, hR_support⟩
    have hR_min : n ≤ R.1.2.length := hmin R hR_admissible
    have hR_lt_n : R.1.2.length < n := by
      rw [hQ_length] at hR_short
      exact hR_short
    exact False.elim ((Nat.not_le_of_lt hR_lt_n) hR_min)

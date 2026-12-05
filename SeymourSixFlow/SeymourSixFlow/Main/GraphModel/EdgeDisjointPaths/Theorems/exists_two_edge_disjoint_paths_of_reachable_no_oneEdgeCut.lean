-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgeDisjoint
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let H be a finite directed multigraph, let x and x′ be vertices of H, and allow x = x′. Assume there
is an explicit reachability witness R : EdgePath H whose first vertex is x and whose last vertex is
x′; its consecutive edge-labelled steps use the symmetric underlying Graph.IsLink incidence of H.
Assume the explicit edge-quantified no-one-edge-cut condition ∀ e, ¬ IsOneEdgeCut H e, meaning that
for every global edge label e there is no nonempty disjoint bipartition A, B of the vertex set of H
with cutEdges H A B = {e}; an empty cut is not thereby treated as a singleton cut. Then there exist
EdgePaths P and P′ over exactly H such that P starts at x and ends at x′, P′ starts at x and ends at
x′, and EdgeDisjoint P P′ holds for their global edge-label supports. The construction preserves H's
global edge labels, loops, parallel edges, and orientation-agnostic steps, and introduces no
simplicity, connectivity predicate, SimpleGraph, Menger, flow, or contraction assumption. This
theorem is the bridge-free reachable-pair core and does not include any deleteVertex or
IsTwoEdgeConnected wrapper.
-/
theorem exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut
    {α β : Type*} (H : FiniteDirectedMultigraph α β) (x x' : α)
    (hx : x ∈ H.toGraph.vertexSet)
    (hx' : x' ∈ H.toGraph.vertexSet)
    (R : EdgePath H)
    (hR_start : R.1.1.head? = some x)
    (hR_end : R.1.1.getLast? = some x')
    (hno_cut : ∀ e : β, ¬ IsOneEdgeCut H e) :
    ∃ P P' : EdgePath H,
      P.1.1.head? = some x ∧
        P.1.1.getLast? = some x' ∧
          P'.1.1.head? = some x ∧
              P'.1.1.getLast? = some x' ∧
              EdgeDisjoint P P' := by
  classical
  have concat_zip : ∀ (vs : List α) (es : List β) (ws : List α) (fs : List β),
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
                simpa [List.tail_cons] using congrArg (fun z => (e, (v, v')) :: z) h
  have forall_append :
      ∀ (p : (β × (α × α)) → Prop) (l₁ l₂ : List (β × (α × α))),
      List.Forall p (l₁ ++ l₂) ↔ List.Forall p l₁ ∧ List.Forall p l₂ := by
    intro p l₁
    induction l₁ with
    | nil => intro l₂; simp
    | cons a l ih =>
        intro l₂
        simp only [List.cons_append, List.forall_cons, ih, and_assoc]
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
                ((es ++ fs).zip ((vs ++ ws.tail).zip (vs ++ ws.tail).tail)) := by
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
    refine ⟨⟨(vs ++ ws.tail, es ++ fs), hpath⟩, rfl, rfl, hzip, hhead, hlast⟩
  have prepend_exists : ∀ (a b : α) (e : β), H.toGraph.IsLink e a b →
      ∀ (q : EdgePath H), q.1.1.head? = some b →
      ∃ r : EdgePath H, r.1.1 = a :: q.1.1 ∧ r.1.2 = e :: q.1.2 := by
    intro a b e hl q hqhead
    rcases q with ⟨⟨vs, es⟩, hq⟩
    change vs.head? = some b at hqhead
    cases vs with
    | nil => simp at hqhead
    | cons w vs =>
        have hw : w = b := by simpa using hqhead
        subst b
        refine ⟨⟨(a :: w :: vs, e :: es), ?_⟩, rfl, rfl⟩
        constructor
        · have hlen := hq.1
          simp at hlen ⊢
          omega
        constructor
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact hl.left_mem
          · exact hq.2.1 _ (by simp)
          · exact hq.2.1 z (by simp [hz])
        constructor
        · intro e' he'
          simp only [List.mem_cons] at he'
          rcases he' with rfl | he'
          · exact hl.edge_mem
          · exact hq.2.2.1 e' he'
        · have hcons : List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                ((e, (a, w)) :: es.zip ((w :: vs).zip vs)) :=
              (List.forall_cons _ _ _).mpr ⟨hl, hq.2.2.2⟩
          simpa using hcons
  have split_raw :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ v ∈ vs, v ∈ H.toGraph.vertexSet) →
        (∀ e ∈ es, e ∈ H.toGraph.edgeSet) →
        List.Forall
          (fun step : β × (α × α) =>
            H.toGraph.IsLink step.1 step.2.1 step.2.2)
          (es.zip (vs.zip vs.tail)) →
        ∀ f, f ∈ es →
        ∃ (a b : α) (p q : EdgePath H),
          p.1.1.head? = vs.head? ∧
            p.1.1.getLast? = some a ∧
              q.1.1.head? = some b ∧
                q.1.1.getLast? = vs.getLast? ∧
                  H.toGraph.IsLink f a b ∧
                    f ∉ p.1.2 ∧
                      vs = p.1.1 ++ b :: q.1.1.tail ∧
                        es = p.1.2 ++ f :: q.1.2 := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hv he hs f hf
        simp at hf
    | cons e es ih =>
        intro hlen hv he hs f hf
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil => simp at hlen
            | cons w vs =>
                have hlen' : (w :: vs).length = es.length + 1 := by
                  simp at hlen ⊢
                  omega
                have hv' : ∀ z ∈ w :: vs, z ∈ H.toGraph.vertexSet := by
                  intro z hz
                  exact hv z (by simp [hz])
                have he' : ∀ z ∈ es, z ∈ H.toGraph.edgeSet := by
                  intro z hz
                  exact he z (by simp [hz])
                have hcons : H.toGraph.IsLink e v w ∧ List.Forall
                      (fun step : β × (α × α) =>
                        H.toGraph.IsLink step.1 step.2.1 step.2.2)
                      (es.zip ((w :: vs).zip vs)) := by
                  have h0 : List.Forall
                      (fun step : β × (α × α) =>
                        H.toGraph.IsLink step.1 step.2.1 step.2.2)
                      ((e, (v, w)) :: es.zip ((w :: vs).zip vs)) := by
                    simpa using hs
                  exact (List.forall_cons _ _ _).mp h0
                have htail : List.Forall
                      (fun step : β × (α × α) =>
                        H.toGraph.IsLink step.1 step.2.1 step.2.2)
                      (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                  simpa using hcons.2
                let ptail : EdgePath H :=
                  ⟨(w :: vs, es), hlen', hv', he', htail⟩
                by_cases hfe : f = e
                · subst f
                  have hpzero :
                      ([v] : List α).length = ([ ] : List β).length + 1 ∧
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
                    · intro z hz
                      have hz' : z = v := by simpa using hz
                      subst z
                      exact hv _ (by simp)
                    constructor
                    · intro e he
                      contradiction
                    · simp
                  let pzero : EdgePath H := ⟨([v], []), hpzero⟩
                  refine ⟨v, w, pzero, ptail, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [pzero]
                  · simp [pzero]
                  · simp [ptail]
                  · simp [ptail, List.getLast?_cons]
                  · exact hcons.1
                  · simp [pzero]
                  · simp [pzero, ptail]
                  · simp [pzero, ptail]
                · have hf_tail : f ∈ es := by
                    have hfm : f = e ∨ f ∈ es := by simpa using hf
                    exact hfm.resolve_left hfe
                  rcases ih (vs := w :: vs) hlen' hv' he' htail f hf_tail with
                    ⟨a, b, p, q, hpstart, hpend, hqstart, hqend, hlink, hpnot,
                      hvseq, heseq⟩
                  have hpstart' : p.1.1.head? = some w := by
                    simpa using hpstart
                  rcases prepend_exists v w e hcons.1 p hpstart' with
                    ⟨pnew, hpnewv, hpnewe⟩
                  have hpnewend : pnew.1.1.getLast? = some a := by
                    obtain ⟨ys, hys⟩ := (List.getLast?_eq_some_iff).mp hpend
                    rw [hpnewv, hys]
                    simp [List.getLast?_cons]
                  have hqnewend : q.1.1.getLast? = (v :: w :: vs).getLast? := by
                    simpa [List.getLast?_cons] using hqend
                  have hpnewnot : f ∉ pnew.1.2 := by
                    intro hfmem
                    rw [hpnewe] at hfmem
                    have hfm : f = e ∨ f ∈ p.1.2 := by simpa using hfmem
                    exact hpnot (hfm.resolve_left hfe)
                  refine ⟨a, b, pnew, q, ?_, hpnewend, hqstart, hqnewend, hlink,
                    hpnewnot, ?_, ?_⟩
                  · rw [hpnewv]
                    rfl
                  · rw [hpnewv]
                    simpa using congrArg (fun z => v :: z) hvseq
                  · rw [hpnewe]
                    simpa using congrArg (fun z => e :: z) heseq
  have duplicate_decomp : ∀ (l : List β), ¬l.Nodup →
      ∃ (f : β) (pre mid suf : List β),
        l = pre ++ f :: mid ++ f :: suf ∧ f ∉ pre := by
    intro l
    induction l with
    | nil =>
        intro h
        simp at h
    | cons f l ih =>
        intro h
        by_cases hf : f ∈ l
        · obtain ⟨pre, suf, hls⟩ := (List.mem_iff_append.mp hf)
          refine ⟨f, [], pre, suf, ?_, ?_⟩
          · simp [hls]
          · simp
        · have hl : ¬l.Nodup := by
            intro hn
            apply h
            exact (List.nodup_cons.mpr ⟨hf, hn⟩)
          rcases ih hl with ⟨g, pre, mid, suf, heq, hpre⟩
          refine ⟨g, f :: pre, mid, suf, ?_, ?_⟩
          · simp [heq, List.cons_append]
          · intro hg
            simp only [List.mem_cons] at hg
            rcases hg with hgf | hg
            · apply hf
              subst g
              rw [heq]
              simp
            · exact hpre hg
  have suffix_has : ∀ (pre suf : List β) (f : β), f ∉ pre →
      (∃ l mid r, pre ++ [f] ++ suf = l ++ f :: mid ++ f :: r) → f ∈ suf := by
    intro pre suf f hpre hdup
    rcases hdup with ⟨l, mid, r, heq⟩
    by_contra hnot
    have hc_pre : List.count f pre = 0 := List.count_eq_zero_of_not_mem hpre
    have hc_suf : List.count f suf = 0 := List.count_eq_zero_of_not_mem hnot
    have hc_lhs : List.count f (pre ++ [f] ++ suf) = 1 := by
      simp [List.count_append, hc_pre, hc_suf]
    have hc_rhs : List.count f (l ++ f :: mid ++ f :: r) ≥ 2 := by
      simp [List.count_append]
      omega
    rw [heq] at hc_lhs
    omega
  have one_edge_exists : ∀ (a b : α) (e : β), H.toGraph.IsLink e a b →
      ∃ p : EdgePath H,
        p.1.1 = [a, b] ∧ p.1.2 = [e] ∧
          p.1.1.head? = some a ∧ p.1.1.getLast? = some b ∧
            p.1.2.zip (p.1.1.zip p.1.1.tail) = [(e, (a, b))] := by
    intro a b e hlink
    refine ⟨⟨([a, b], [e]), ?_⟩, ?_⟩
    · constructor
      · simp
      constructor
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hlink.left_mem
        · exact hlink.right_mem
      constructor
      · intro e' he'
        simp only [List.mem_singleton] at he'
        rcases he' with rfl
        exact hlink.edge_mem
      · simpa using hlink
    · constructor
      · rfl
      constructor
      · rfl
      · constructor
        · rfl
        constructor
        · rfl
        · change [e].zip (([a, b] : List α).zip ([a, b]).tail) =
            [(e, (a, b))]
          simp
  have step_decomp : ∀ (p q : EdgePath H) (e : β) (a b : α),
      p.1.1.getLast? = some a → q.1.1.head? = some b →
      (p.1.2 ++ e :: q.1.2).zip
          ((p.1.1 ++ b :: q.1.1.tail).zip
            (p.1.1 ++ b :: q.1.1.tail).tail) =
        p.1.2.zip (p.1.1.zip p.1.1.tail) ++
          [(e, (a, b))] ++ q.1.2.zip (q.1.1.zip q.1.1.tail) := by
    intro p q e a b hp hq
    have h1 :
        (p.1.2 ++ [e]).zip
            ((p.1.1 ++ [b]).zip (p.1.1 ++ [b]).tail) =
          p.1.2.zip (p.1.1.zip p.1.1.tail) ++ [(e, (a, b))] := by
      have h := concat_zip p.1.1 p.1.2 [a, b] [e] p.2.1 hp.symm
      simpa using h
    have h2 :
        ((p.1.2 ++ [e]) ++ q.1.2).zip
            (((p.1.1 ++ [b]) ++ q.1.1.tail).zip
              ((p.1.1 ++ [b]) ++ q.1.1.tail).tail) =
          (p.1.2 ++ [e]).zip
              ((p.1.1 ++ [b]).zip (p.1.1 ++ [b]).tail) ++
            q.1.2.zip (q.1.1.zip q.1.1.tail) := by
      have hlen : (p.1.1 ++ [b]).length =
          (p.1.2 ++ [e]).length + 1 := by
        simp [p.2.1]
      have hjoin : q.1.1.head? = (p.1.1 ++ [b]).getLast? := by
        simp [hq]
      exact concat_zip (p.1.1 ++ [b]) (p.1.2 ++ [e])
        q.1.1 q.1.2 hlen hjoin
    rw [h1] at h2
    simpa [List.append_assoc] using h2
  have shorten :
      ∀ (K : β → α → α → Prop) (p : EdgePath H),
        List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (p.1.2.zip (p.1.1.zip p.1.1.tail)) →
        ¬p.1.2.Nodup →
        ∃ q : EdgePath H,
          q.1.1.head? = p.1.1.head? ∧
            q.1.1.getLast? = p.1.1.getLast? ∧
              q.1.2.length < p.1.2.length ∧
                List.Forall
                  (fun step : β × (α × α) =>
                    K step.1 step.2.1 step.2.2)
                  (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
    intro K p hK hnodup
    rcases p with ⟨⟨vs, es⟩, hp⟩
    rcases duplicate_decomp es hnodup with
      ⟨f, pre, mid, suf, hdup, hpre⟩
    have hf : f ∈ es := by
      rw [hdup]
      simp
    rcases split_raw vs es hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 f hf with
      ⟨a, b, p₁, p₂, hp₁_start, hp₁_end, hp₂_start, hp₂_end, hlink₁,
        hp₁_not, hvs₁, hes₁⟩
    have hf₂ : f ∈ p₂.1.2 := by
      apply suffix_has p₁.1.2 p₂.1.2 f hp₁_not
      refine ⟨pre, mid, suf, ?_⟩
      calc
        p₁.1.2 ++ [f] ++ p₂.1.2 = p₁.1.2 ++ f :: p₂.1.2 := by simp
        _ = es := hes₁.symm
        _ = pre ++ f :: mid ++ f :: suf := hdup
    rcases split_raw p₂.1.1 p₂.1.2 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1
        p₂.2.2.2.2 f hf₂ with
      ⟨c, d, p₃, p₄, hp₃_start, hp₃_end, hp₄_start, hp₄_end, hlink₂,
        hp₃_not, hvs₂, hes₂⟩
    have hsteps₁ :
        es.zip (vs.zip vs.tail) =
          p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail) ++
            [(f, (a, b))] ++
              p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) := by
      rw [hvs₁, hes₁]
      exact step_decomp p₁ p₂ f a b hp₁_end hp₂_start
    have hsteps₂ :
        p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) =
          p₃.1.2.zip (p₃.1.1.zip p₃.1.1.tail) ++
            [(f, (c, d))] ++
              p₄.1.2.zip (p₄.1.1.zip p₄.1.1.tail) := by
      rw [hvs₂, hes₂]
      exact step_decomp p₃ p₄ f c d hp₃_end hp₄_start
    have hK₁ := hK
    rw [hsteps₁] at hK₁
    have hK₁' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      (p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail))
      ([(f, (a, b))] ++
        p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail))).mp (by
          simpa [List.append_assoc] using hK₁)
    have hp₁K := hK₁'.1
    have hK₁'' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      _ _).mp hK₁'.2
    have hfK := hK₁''.1
    have hp₂K := hK₁''.2
    have hK₂ := hp₂K
    rw [hsteps₂] at hK₂
    have hK₂' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      (p₃.1.2.zip (p₃.1.1.zip p₃.1.1.tail))
      ([(f, (c, d))] ++
        p₄.1.2.zip (p₄.1.1.zip p₄.1.1.tail))).mp (by
          simpa [List.append_assoc] using hK₂)
    have hp₃K := hK₂'.1
    have hK₂'' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      _ _).mp hK₂'.2
    have hp₄K := hK₂''.2
    have hor := Graph.IsLink.eq_and_eq_or_eq_and_eq hlink₁ hlink₂
    rcases hor with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · subst c
      subst d
      rcases one_edge_exists a b f hlink₁ with
        ⟨p₀, hp₀v, hp₀e, hp₀start, hp₀end, hp₀steps⟩
      have hjoin₁ : p₀.1.1.getLast? = p₄.1.1.head? := by
        simpa [hp₀end] using hp₄_start.symm
      rcases concat_exists p₀ p₄ hjoin₁ with
        ⟨t, htv, hte, hts, htstart, htend⟩
      have ht_head : t.1.1.head? = some a := by
        rw [htstart, hp₀start]
      have hjoin₂ : p₁.1.1.getLast? = t.1.1.head? := by
        rw [ht_head]
        exact hp₁_end
      rcases concat_exists p₁ t hjoin₂ with
        ⟨q, hqv, hqe, hqs, hqstart, hqend⟩
      have htK : List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (t.1.2.zip (t.1.1.zip t.1.1.tail)) := by
        have hp₀K : List.Forall
            (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
            (p₀.1.2.zip (p₀.1.1.zip p₀.1.1.tail)) := by
          rw [hp₀steps]
          exact hfK
        rw [hts]
        exact (forall_append
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          _ _).mpr ⟨hp₀K, hp₄K⟩
      have hqK : List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
        rw [hqs]
        exact (forall_append
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          _ _).mpr ⟨hp₁K, htK⟩
      have hqend' : q.1.1.getLast? = vs.getLast? := by
        calc
          q.1.1.getLast? = t.1.1.getLast? := hqend
          _ = p₄.1.1.getLast? := htend
          _ = p₂.1.1.getLast? := hp₄_end
          _ = vs.getLast? := hp₂_end
      have hqstart' : q.1.1.head? = vs.head? := by
        calc
          q.1.1.head? = p₁.1.1.head? := hqstart
          _ = vs.head? := hp₁_start
      have hqshort : q.1.2.length < es.length := by
        rw [hqe, hte, hp₀e, hes₁, hes₂]
        simp
      exact ⟨q, hqstart', hqend', hqshort, hqK⟩
    · subst d
      subst c
      rcases concat_exists p₁ p₄ (hp₁_end.trans hp₄_start.symm) with
        ⟨q, hqv, hqe, hqs, hqstart, hqend⟩
      have hqK : List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
        rw [hqs]
        exact (forall_append
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          _ _).mpr ⟨hp₁K, hp₄K⟩
      have hqend' : q.1.1.getLast? = vs.getLast? := by
        calc
          q.1.1.getLast? = p₄.1.1.getLast? := hqend
          _ = p₂.1.1.getLast? := hp₄_end
          _ = vs.getLast? := hp₂_end
      have hqstart' : q.1.1.head? = vs.head? := by
        calc
          q.1.1.head? = p₁.1.1.head? := hqstart
          _ = vs.head? := hp₁_start
      have hqshort : q.1.2.length < es.length := by
        rw [hqe, hes₁, hes₂]
        simp
        omega
      exact ⟨q, hqstart', hqend', hqshort, hqK⟩
  have tail_after_first : ∀ (a b : α) (vs : List α) (e : β) (es : List β),
      (a :: b :: vs).length = (e :: es).length + 1 →
      (∀ v ∈ a :: b :: vs, v ∈ H.toGraph.vertexSet) →
      (∀ e' ∈ e :: es, e' ∈ H.toGraph.edgeSet) →
      List.Forall
          (fun step : β × (α × α) =>
            H.toGraph.IsLink step.1 step.2.1 step.2.2)
          ((e :: es).zip ((a :: b :: vs).zip (a :: b :: vs).tail)) →
      ∃ q : EdgePath H, q.1.1 = b :: vs ∧ q.1.2 = es := by
    intro a b vs e es hlen hvm hem hsteps
    have hlen' : (b :: vs).length = es.length + 1 := by
      simpa using hlen
    have hvm' : ∀ v ∈ b :: vs, v ∈ H.toGraph.vertexSet := by
      intro v hv
      apply hvm v
      simp only [List.mem_cons]
      exact Or.inr (List.mem_cons.mp hv)
    have hem' : ∀ e' ∈ es, e' ∈ H.toGraph.edgeSet := by
      intro e' he'
      apply hem e'
      exact List.mem_cons_of_mem e he'
    have hsteps'' :
        H.toGraph.IsLink e a b ∧
          List.Forall
            (fun step : β × (α × α) =>
              H.toGraph.IsLink step.1 step.2.1 step.2.2)
            (es.zip ((b :: vs).zip (b :: vs).tail)) := by
      simpa only [List.tail_cons, List.zip_cons_cons, List.forall_cons] using hsteps
    have hsteps' := hsteps''.2
    refine ⟨⟨(b :: vs, es), ?_⟩, rfl, rfl⟩
    exact ⟨hlen', hvm', hem', hsteps'⟩
  have split_at_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ v ∈ vs, v ∈ H.toGraph.vertexSet) →
        (∀ e ∈ es, e ∈ H.toGraph.edgeSet) →
        List.Forall
          (fun step : β × (α × α) =>
            H.toGraph.IsLink step.1 step.2.1 step.2.2)
          (es.zip (vs.zip vs.tail)) →
        ∀ (e : β) (a b : α),
          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
          ∃ (p q : EdgePath H),
            p.1.1.head? = vs.head? ∧
              p.1.1.getLast? = some a ∧
                q.1.1.head? = some b ∧
                  q.1.1.getLast? = vs.getLast? ∧
                    H.toGraph.IsLink e a b ∧
                      vs = p.1.1 ++ b :: q.1.1.tail ∧
                        es = p.1.2 ++ e :: q.1.2 := by
    intro vs es hlen hvm hem hsteps e a b hmem
    induction es generalizing vs with
    | nil =>
        simp at hmem
    | cons e₀ es ih =>
        cases vs with
        | nil =>
            simp at hlen
        | cons v vs =>
            cases vs with
            | nil =>
                simp at hlen
            | cons w vs =>
                have hlen' : (w :: vs).length = es.length + 1 := by
                  simpa using hlen
                have hvm' : ∀ z ∈ w :: vs, z ∈ H.toGraph.vertexSet := by
                  intro z hz
                  exact hvm z (List.mem_cons_of_mem v hz)
                have hem' : ∀ f ∈ es, f ∈ H.toGraph.edgeSet := by
                  intro f hf
                  exact hem f (List.mem_cons_of_mem e₀ hf)
                have hsteps'' :
                    H.toGraph.IsLink e₀ v w ∧
                      List.Forall
                        (fun step : β × (α × α) =>
                          H.toGraph.IsLink step.1 step.2.1 step.2.2)
                        (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.forall_cons] using hsteps
                have hmem' :
                    (e, (a, b)) = (e₀, (v, w)) ∨
                      (e, (a, b)) ∈ es.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using hmem
                rcases hmem' with hhead | htail
                · cases hhead
                  rcases tail_after_first a b vs e es hlen hvm hem hsteps with
                    ⟨q, hqv, hqe⟩
                  let p : EdgePath H :=
                    ⟨([a], []), by
                      constructor
                      · simp
                      constructor
                      · intro z hz
                        simp only [List.mem_singleton] at hz
                        subst z
                        exact hvm a (by simp)
                      constructor
                      · intro f hf
                        simp at hf
                      · simp⟩
                  have hp_start : p.1.1.head? = some a := by
                    rfl
                  have hp_end : p.1.1.getLast? = some a := by
                    rfl
                  have hlink := hsteps''.1
                  refine ⟨p, q, ?_, ?_, ?_, ?_, hlink, ?_, ?_⟩
                  · rfl
                  · exact hp_end
                  · simp [hqv]
                  · rw [hqv]
                    simp
                  · simp [p, hqv]
                  · change e :: es = [] ++ e :: q.1.2
                    simp [hqe]
                · rcases ih (vs := w :: vs) hlen' hvm' hem' hsteps''.2 htail with
                    ⟨p₀, q, hp₀_start, hp₀_end, hq_start, hq_end,
                      hlink, hvs₀, hes₀⟩
                  have hheadlink := hsteps''.1
                  rcases prepend_exists v w e₀ hheadlink p₀ hp₀_start with
                    ⟨p, hpv, hpe⟩
                  have hp₀_nonempty : p₀.1.1 ≠ [] := by
                    intro hnil
                    have hlen₀ := p₀.2.1
                    rw [hnil] at hlen₀
                    simp at hlen₀
                  have hp_end : p.1.1.getLast? = some a := by
                    calc
                      p.1.1.getLast? = (v :: p₀.1.1).getLast? := by rw [hpv]
                      _ = p₀.1.1.getLast? := by
                        cases htail' : p₀.1.1 with
                        | nil => exact False.elim (hp₀_nonempty htail')
                        | cons z zs => simp
                      _ = some a := hp₀_end
                  refine ⟨p, q, ?_, ?_, hq_start, hq_end, hlink, ?_, ?_⟩
                  · simp [hpv]
                  · exact hp_end
                  · calc
                      v :: w :: vs = v :: (w :: vs) := rfl
                      _ = v :: (p₀.1.1 ++ b :: q.1.1.tail) :=
                        congrArg (fun z : List α => v :: z) hvs₀
                      _ = p.1.1 ++ b :: q.1.1.tail := by simp [hpv]
                  · calc
                      e₀ :: es = e₀ :: (p₀.1.2 ++ e :: q.1.2) :=
                        congrArg (fun z : List β => e₀ :: z) hes₀
                      _ = p.1.2 ++ e :: q.1.2 := by simp [hpe]
  have zip_fst_mem :
      ∀ (vs : List α) (es : List β) (e : β) (ab : α × α),
        (e, ab) ∈ es.zip (vs.zip vs.tail) → e ∈ es := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro e ab h
        simp at h
    | cons f fs ih =>
        intro e ab h
        cases vs with
        | nil => simp at h
        | cons v vs =>
            cases vs with
            | nil => simp at h
            | cons w vs =>
                have h' :
                    (e, ab) = (f, (v, w)) ∨
                      (e, ab) ∈
                        fs.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using h
                rcases h' with hhead | htail
                · have hef : e = f := congrArg Prod.fst hhead
                  rw [hef]
                  simp
                · exact List.mem_cons_of_mem f (ih (vs := w :: vs) e ab htail)
  have step_unique_of_nodup :
      ∀ (vs : List α) (es : List β), es.Nodup →
        ∀ (e : β) (a b c d : α),
          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
            (e, (c, d)) ∈ es.zip (vs.zip vs.tail) →
              a = c ∧ b = d := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hnodup e a b c d h₁ h₂
        simp at h₁
    | cons f fs ih =>
        intro hnodup e a b c d h₁ h₂
        cases vs with
        | nil => simp at h₁
        | cons v vs =>
            cases vs with
            | nil => simp at h₁
            | cons w vs =>
                have hnodup_fs : fs.Nodup :=
                  (List.nodup_cons.mp hnodup).2
                have h₁' :
                    (e, (a, b)) = (f, (v, w)) ∨
                      (e, (a, b)) ∈
                        fs.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using h₁
                have h₂' :
                    (e, (c, d)) = (f, (v, w)) ∨
                      (e, (c, d)) ∈
                        fs.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using h₂
                rcases h₁' with h₁head | h₁tail <;>
                  rcases h₂' with h₂head | h₂tail
                · cases h₁head
                  cases h₂head
                  exact ⟨rfl, rfl⟩
                · have hef : e = f := congrArg Prod.fst h₁head
                  have hefs : e ∈ fs := by
                    exact zip_fst_mem (w :: vs) fs e (c, d) h₂tail
                  have hfe : f ∈ fs := by rw [← hef]; exact hefs
                  apply False.elim
                  exact (List.nodup_cons.mp hnodup).1 hfe
                · have hef : e = f := congrArg Prod.fst h₂head
                  have hefs : e ∈ fs := by
                    exact zip_fst_mem (w :: vs) fs e (a, b) h₁tail
                  have hfe : f ∈ fs := by rw [← hef]; exact hefs
                  apply False.elim
                  exact (List.nodup_cons.mp hnodup).1 hfe
                · exact ih (vs := w :: vs) hnodup_fs e a b c d h₁tail h₂tail
  have forall_mem_of_mem :
      ∀ (p : (β × (α × α)) → Prop)
        (l : List (β × (α × α))),
        List.Forall p l → ∀ z ∈ l, p z := by
    intro p l
    induction l with
    | nil =>
        intro h z hz
        simp at hz
    | cons a l ih =>
        intro h z hz
        have h' := (List.forall_cons _ _ _).mp h
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact h'.1
        · exact ih h'.2 z hz
  have edge_step_exists :
      ∀ (p : EdgePath H) (e : β), e ∈ p.1.2 →
        ∃ a b : α,
          (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) := by
    intro p e he
    rcases split_raw p.1.1 p.1.2 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2 e he with
      ⟨a, b, p₁, p₂, hp₁_start, hp₁_end, hp₂_start, hp₂_end,
        hlink, hp₁_not, hvs, hes⟩
    refine ⟨a, b, ?_⟩
    rw [hvs, hes]
    rw [step_decomp p₁ p₂ e a b hp₁_end hp₂_start]
    simp
  have edge_support_subset_of_step_subset :
      ∀ (p q : EdgePath H),
        List.Forall
            (fun step : β × (α × α) =>
              step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
            (q.1.2.zip (q.1.1.zip q.1.1.tail)) →
          ∀ e, e ∈ q.1.2 → e ∈ p.1.2 := by
    intro p q hsub e he
    rcases edge_step_exists q e he with ⟨a, b, hstep⟩
    have hstep' := forall_mem_of_mem
      (fun step : β × (α × α) =>
        step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
      _ hsub (e, (a, b)) hstep
    exact zip_fst_mem p.1.1 p.1.2 e (a, b) hstep'
  have forall_mem_list :
      ∀ (l : List (β × (α × α))),
        List.Forall (fun z => z ∈ l) l := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
        have ih' : List.Forall (fun w => w ∈ z :: l) l := by
          exact List.Forall.imp (by
            intro w hw
            exact List.mem_cons_of_mem z hw) ih
        exact (List.forall_cons _ _ _).mpr ⟨by simp, ih'⟩
  have dedup_path :
      ∀ (p : EdgePath H),
        ∃ q : EdgePath H,
          q.1.1.head? = p.1.1.head? ∧
            q.1.1.getLast? = p.1.1.getLast? ∧
              q.1.2.Nodup ∧
                List.Forall
                  (fun step : β × (α × α) =>
                    step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
                  (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
    intro p
    let SubAt : Nat → Prop := fun k =>
      ∃ q : EdgePath H,
        q.1.1.head? = p.1.1.head? ∧
          q.1.1.getLast? = p.1.1.getLast? ∧
            List.Forall
              (fun step : β × (α × α) =>
                step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
              (q.1.2.zip (q.1.1.zip q.1.1.tail)) ∧
              q.1.2.length = k
    have hSubAt : ∃ k, SubAt k := by
      refine ⟨p.1.2.length, p, rfl, rfl, ?_, rfl⟩
      exact forall_mem_list _
    let k := Nat.find hSubAt
    have hqAt := Nat.find_spec hSubAt
    rcases hqAt with ⟨q, hq_start, hq_end, hq_sub, hq_len⟩
    have hq_min : ∀ m, SubAt m → k ≤ m := by
      intro m hm
      exact Nat.find_min' hSubAt hm
    by_cases hnodup : q.1.2.Nodup
    · exact ⟨q, hq_start, hq_end, hnodup, hq_sub⟩
    · rcases shorten
          (fun (e : β) (a b : α) =>
            (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
          q hq_sub hnodup with
        ⟨r, hr_start, hr_end, hr_len, hr_sub⟩
      have hrAt : SubAt r.1.2.length := by
        refine ⟨r, ?_, ?_, hr_sub, rfl⟩
        · exact hr_start.trans hq_start
        · exact hr_end.trans hq_end
      have hmin := hq_min r.1.2.length hrAt
      have hlt : r.1.2.length < Nat.find hSubAt := by
        calc
          r.1.2.length < q.1.2.length := hr_len
          _ = Nat.find hSubAt := hq_len
      exact False.elim ((Nat.not_lt_of_ge hmin) (by simpa [k] using hlt))
  have left_not_right_of_nodup_append :
      ∀ (l₁ l₂ : List β), (l₁ ++ l₂).Nodup →
        ∀ e, e ∈ l₁ → e ∉ l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hnodup e he
        simp at he
    | cons a l ih =>
        intro l₂ hnodup e he
        have hnodup' : (a :: (l ++ l₂)).Nodup := by
          simpa [List.cons_append] using hnodup
        have ha : a ∉ l ++ l₂ := (List.nodup_cons.mp hnodup').1
        have htail : (l ++ l₂).Nodup := (List.nodup_cons.mp hnodup').2
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · intro hmem
          apply ha
          exact List.mem_append.mpr (Or.inr hmem)
        · exact ih l₂ htail e he
  have right_not_left_of_nodup_append :
      ∀ (l₁ l₂ : List β), (l₁ ++ l₂).Nodup →
        ∀ e, e ∈ l₂ → e ∉ l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hnodup e he
        simp
    | cons a l ih =>
        intro l₂ hnodup e he
        have hnodup' : (a :: (l ++ l₂)).Nodup := by
          simpa [List.cons_append] using hnodup
        have ha : a ∉ l ++ l₂ := (List.nodup_cons.mp hnodup').1
        have htail : (l ++ l₂).Nodup := (List.nodup_cons.mp hnodup').2
        intro hleft
        simp only [List.mem_cons] at hleft
        rcases hleft with rfl | hleft
        · apply ha
          exact List.mem_append.mpr (Or.inr he)
        · exact ih l₂ htail e he hleft
  let PathAt : Nat → Prop := fun n =>
    ∃ p : EdgePath H,
      p.1.1.head? = some x ∧ p.1.1.getLast? = some x' ∧
        p.1.2.length = n
  have hPathAt : ∃ n, PathAt n := by
    refine ⟨R.1.2.length, R, hR_start, hR_end, rfl⟩
  let n := Nat.find hPathAt
  have hPAt := Nat.find_spec hPathAt
  rcases hPAt with ⟨P, hP_start, hP_end, hP_len⟩
  have hP_min : ∀ m, PathAt m → n ≤ m := by
    intro m hm
    exact Nat.find_min' hPathAt hm
  have hP_nodup : P.1.2.Nodup := by
    by_contra hnot
    have htrue_all : ∀ l : List (β × (α × α)),
        List.Forall (fun _ : β × (α × α) => True) l := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          exact (List.forall_cons _ _ _).mpr ⟨True.intro, ih⟩
    have htrue := htrue_all (P.1.2.zip (P.1.1.zip P.1.1.tail))
    rcases shorten (fun _ _ _ => True) P htrue hnot with
      ⟨Q, hQ_start, hQ_end, hQ_len, hQ_true⟩
    have hQAt : PathAt Q.1.2.length := by
      refine ⟨Q, ?_, ?_, rfl⟩
      · exact hQ_start.trans hP_start
      · exact hQ_end.trans hP_end
    have hmin := hP_min Q.1.2.length hQAt
    have hQ_short : Q.1.2.length < P.1.2.length := by
      exact hQ_len
    have hPn : P.1.2.length = n := by
      exact hP_len
    have hQlt : Q.1.2.length < n := by
      rw [← hPn]
      exact hQ_short
    exact (Nat.not_lt_of_ge hmin) hQlt
  let BackStep : β → α → α → Prop := fun e a b =>
    ∃ p q : EdgePath H,
      p.1.1.getLast? = some b ∧
        q.1.1.head? = some a ∧
          H.toGraph.IsLink e b a ∧
            P.1.1 = p.1.1 ++ a :: q.1.1.tail ∧
              P.1.2 = p.1.2 ++ e :: q.1.2
  let ResidualStep : β → α → α → Prop := fun e a b =>
    e ∉ P.1.2 ∨ BackStep e a b
  let ResidualPath : EdgePath H → Prop := fun q =>
    List.Forall
      (fun step : β × (α × α) =>
        ResidualStep step.1 step.2.1 step.2.2)
      (q.1.2.zip (q.1.1.zip q.1.1.tail))
  let Reach : α → Prop := fun z =>
    ∃ q : EdgePath H,
      q.1.1.head? = some x ∧
        q.1.1.getLast? = some z ∧ ResidualPath q
  let Z : EdgePath H :=
    ⟨([x], []), by
      constructor
      · simp
      constructor
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst v
        exact hx
      constructor
      · intro e he
        simp at he
      · simp⟩
  have hZ : Reach x := by
    refine ⟨Z, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simp [Z, ResidualPath]
  have reach_step : ∀ {a b : α} {e : β},
      Reach a → H.toGraph.IsLink e a b →
        ResidualStep e a b → Reach b := by
    intro a b e ha hlink hres
    rcases ha with ⟨q, hq_start, hq_end, hq_res⟩
    rcases one_edge_exists a b e hlink with
      ⟨r, hrv, hre, hr_start, hr_end, hr_steps⟩
    have hr_res : ResidualPath r := by
      change List.Forall
        (fun step : β × (α × α) =>
          ResidualStep step.1 step.2.1 step.2.2)
        (r.1.2.zip (r.1.1.zip r.1.1.tail))
      rw [hr_steps]
      exact (List.forall_cons _ _ _).mpr ⟨hres, by simp⟩
    rcases concat_exists q r (hq_end.trans hr_start.symm) with
      ⟨s, hsv, hse, hss, hs_start, hs_end⟩
    refine ⟨s, hs_start.trans hq_start, hs_end.trans hr_end, ?_⟩
    change List.Forall
      (fun step : β × (α × α) =>
        ResidualStep step.1 step.2.1 step.2.2)
      (s.1.2.zip (s.1.1.zip s.1.1.tail))
    rw [hss]
    exact (forall_append
      (fun step : β × (α × α) =>
        ResidualStep step.1 step.2.1 step.2.2)
      _ _).mpr ⟨hq_res, hr_res⟩
  have reverse_exists_len :
      ∀ (n : Nat) (q : EdgePath H),
        q.1.2.length = n →
          ∃ r : EdgePath H,
            r.1.1 = q.1.1.reverse ∧
              r.1.2 = q.1.2.reverse ∧
                r.1.1.head? = q.1.1.getLast? ∧
                  r.1.1.getLast? = q.1.1.head? := by
    intro n
    induction n with
    | zero =>
        intro q hq
        rcases q with ⟨⟨vs, es⟩, hp⟩
        cases es with
        | nil =>
            cases vs with
            | nil => simp at hp
            | cons a vs =>
                cases vs with
                | nil =>
                    refine ⟨⟨([a], []), hp⟩, ?_, ?_, ?_, ?_⟩
                    · simp
                    · simp
                    · rfl
                    · rfl
                | cons b vs =>
                    simp at hp
        | cons e es =>
            simp at hq
    | succ n ih =>
        intro q hq
        rcases q with ⟨⟨vs, es⟩, hp⟩
        cases es with
        | nil =>
            simp at hq
        | cons e es =>
            cases vs with
            | nil =>
                simp at hp
            | cons a vs =>
                cases vs with
                | nil =>
                    simp at hp
                | cons b vs =>
                    have heslen : es.length = n := by
                      simpa using hq
                    have hsteps :
                        H.toGraph.IsLink e a b ∧
                          List.Forall
                            (fun step : β × (α × α) =>
                              H.toGraph.IsLink step.1 step.2.1 step.2.2)
                            (es.zip ((b :: vs).zip (b :: vs).tail)) := by
                      simpa only [List.tail_cons, List.zip_cons_cons,
                        List.forall_cons] using hp.2.2.2
                    rcases tail_after_first a b vs e es hp.1 hp.2.1
                        hp.2.2.1 hp.2.2.2 with ⟨qt, hqtv, hqte⟩
                    have hqtlen : qt.1.2.length = n := by
                      rw [hqte]
                      exact heslen
                    rcases ih qt hqtlen with
                      ⟨r, hrv, hre, hr_start, hr_end⟩
                    rcases one_edge_exists b a e hsteps.1.symm with
                      ⟨s, hsv, hse, hs_start, hs_end, hs_steps⟩
                    have hqt_start : qt.1.1.head? = some b := by
                      rw [hqtv]
                      rfl
                    rcases concat_exists r s
                        ((hr_end.trans hqt_start).trans hs_start.symm) with
                      ⟨t, htv, hte, hts, ht_start, ht_end⟩
                    have hqt_end : qt.1.1.getLast? =
                        (a :: b :: vs).getLast? := by
                      rw [hqtv]
                      rfl
                    refine ⟨t, ?_, ?_, ?_, ?_⟩
                    · rw [htv, hrv, hqtv, hsv]
                      simp
                    · rw [hte, hre, hqte, hse]
                      simp
                    · exact ht_start.trans (hr_start.trans hqt_end)
                    · have hq_start : (a :: b :: vs).head? = some a := by
                        rfl
                      exact ht_end.trans hs_end |>.trans hq_start.symm
  by_cases hreach : Reach x'
  · let ResidualAt : Nat → Prop := fun k =>
      ∃ q : EdgePath H,
        q.1.1.head? = some x ∧
          q.1.1.getLast? = some x' ∧
            ResidualPath q ∧ q.1.2.length = k
    have hResidualAt : ∃ k, ResidualAt k := by
      rcases hreach with ⟨q, hq_start, hq_end, hq_res⟩
      exact ⟨q.1.2.length, q, hq_start, hq_end, hq_res, rfl⟩
    let m := Nat.find hResidualAt
    have hUAt := Nat.find_spec hResidualAt
    rcases hUAt with ⟨U, hU_start, hU_end, hU_res, hU_len⟩
    have hU_min : ∀ k, ResidualAt k → m ≤ k := by
      intro k hk
      exact Nat.find_min' hResidualAt hk
    have hU_res' :
        List.Forall
          (fun step : β × (α × α) =>
            ResidualStep step.1 step.2.1 step.2.2)
          (U.1.2.zip (U.1.1.zip U.1.1.tail)) := by
      change List.Forall
        (fun step : β × (α × α) =>
          ResidualStep step.1 step.2.1 step.2.2)
        (U.1.2.zip (U.1.1.zip U.1.1.tail)) at hU_res
      exact hU_res
    have hU_nodup : U.1.2.Nodup := by
      by_contra hnot
      rcases shorten ResidualStep U hU_res' hnot with
        ⟨V, hV_start, hV_end, hV_len, hV_res⟩
      have hVAt : ResidualAt V.1.2.length := by
        refine ⟨V, hV_start.trans hU_start, hV_end.trans hU_end, ?_, rfl⟩
        exact hV_res
      have hmin := hU_min V.1.2.length hVAt
      have hlt : V.1.2.length < Nat.find hResidualAt := by
        calc
          V.1.2.length < U.1.2.length := hV_len
          _ = Nat.find hResidualAt := hU_len
      exact False.elim ((Nat.not_lt_of_ge hmin) (by simpa [m] using hlt))
    let ListDisjoint : List β → List β → Prop := fun l₁ l₂ =>
      (∀ f, f ∈ l₁ → f ∉ l₂) ∧ (∀ f, f ∈ l₂ → f ∉ l₁)
    let POriented : EdgePath H → Prop := fun t =>
      ∀ (f : β) (a b : α),
        (f, (a, b)) ∈ t.1.2.zip (t.1.1.zip t.1.1.tail) →
          f ∈ P.1.2 →
            (f, (a, b)) ∈ P.1.2.zip (P.1.1.zip P.1.1.tail)
    let QSCGood : EdgePath H → EdgePath H → List (EdgePath H) → Prop :=
      fun q s C =>
        q.1.2.Nodup ∧ s.1.2.Nodup ∧
          (∀ c ∈ C,
            c.1.2.Nodup ∧ c.1.1.head? = c.1.1.getLast? ∧
              POriented c) ∧
            ListDisjoint q.1.2 s.1.2 ∧
              (∀ c ∈ C,
                ListDisjoint q.1.2 c.1.2 ∧
                  ListDisjoint s.1.2 c.1.2) ∧
                    List.Pairwise
                      (fun c d => ListDisjoint c.1.2 d.1.2) C ∧
                      POriented q ∧ POriented s
    let Covers : List β → EdgePath H → EdgePath H → List (EdgePath H) → Prop :=
      fun used q s C => ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2))
    have nodup_left_of_append : ∀ (l₁ l₂ : List β),
        (l₁ ++ l₂).Nodup → l₁.Nodup := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ h; simp
      | cons a l ih =>
          intro l₂ h
          have h' : (a :: (l ++ l₂)).Nodup := by
            simpa [List.cons_append] using h
          exact List.nodup_cons.mpr ⟨
            (by
              intro ha
              exact (List.nodup_cons.mp h').1
                (List.mem_append.mpr (Or.inl ha))),
            ih l₂ (List.nodup_cons.mp h').2⟩
    have nodup_right_of_append : ∀ (l₁ l₂ : List β),
        (l₁ ++ l₂).Nodup → l₂.Nodup := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ h; simpa using h
      | cons a l ih =>
          intro l₂ h
          have h' : (a :: (l ++ l₂)).Nodup := by
            simpa [List.cons_append] using h
          exact ih l₂ (List.nodup_cons.mp h').2
    have nodup_append_of_disjoint : ∀ (l₁ l₂ : List β),
        l₁.Nodup → l₂.Nodup →
          (∀ f, f ∈ l₁ → f ∉ l₂) → (l₁ ++ l₂).Nodup := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ h₁ h₂ hdisj
          simpa using h₂
      | cons a l ih =>
          intro l₂ h₁ h₂ hdisj
          have ha : a ∉ l := (List.nodup_cons.mp h₁).1
          have hl : l.Nodup := (List.nodup_cons.mp h₁).2
          have ha₂ : a ∉ l₂ := hdisj a (by simp)
          have hl₂ : ∀ f, f ∈ l → f ∉ l₂ := by
            intro f hf
            exact hdisj f (by simp [hf])
          have htail := ih l₂ hl h₂ hl₂
          exact List.nodup_cons.mpr ⟨by
            intro hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact ha hmem
            · exact ha₂ hmem, by
            simpa [List.cons_append] using htail⟩
    have listdisjoint_symm : ∀ (l₁ l₂ : List β),
        ListDisjoint l₁ l₂ → ListDisjoint l₂ l₁ := by
      intro l₁ l₂ h
      exact ⟨h.2, h.1⟩
    have listdisjoint_of_subset_left : ∀ (l₁ l₂ l₁' : List β),
        (∀ f, f ∈ l₁' → f ∈ l₁) → ListDisjoint l₁ l₂ →
          ListDisjoint l₁' l₂ := by
      intro l₁ l₂ l₁' hsub hdisj
      constructor
      · intro f hf₁ hf₂
        exact hdisj.1 f (hsub f hf₁) hf₂
      · intro f hf₂ hf₁
        exact hdisj.2 f hf₂ (hsub f hf₁)
    have listdisjoint_of_subset_right : ∀ (l₁ l₂ l₂' : List β),
        (∀ f, f ∈ l₂' → f ∈ l₂) → ListDisjoint l₁ l₂ →
          ListDisjoint l₁ l₂' := by
      intro l₁ l₂ l₂' hsub hdisj
      constructor
      · intro f hf₁ hf₂
        exact hdisj.1 f hf₁ (hsub f hf₂)
      · intro f hf₂ hf₁
        exact hdisj.2 f (hsub f hf₂) hf₁
    have listdisjoint_append : ∀ (l₁ l₂ l₃ : List β),
        ListDisjoint l₁ l₃ → ListDisjoint l₂ l₃ →
          ListDisjoint (l₁ ++ l₂) l₃ := by
      intro l₁ l₂ l₃ h₁ h₂
      constructor
      · intro f hf₁₂ hf₃
        rcases List.mem_append.mp hf₁₂ with hf₁ | hf₂
        · exact h₁.1 f hf₁ hf₃
        · exact h₂.1 f hf₂ hf₃
      · intro f hf₃ hf₁₂
        rcases List.mem_append.mp hf₁₂ with hf₁ | hf₂
        · exact h₁.2 f hf₃ hf₁
        · exact h₂.2 f hf₃ hf₂
    have listdisjoint_append_right : ∀ (l₁ l₂ l₃ : List β),
        ListDisjoint l₃ l₁ → ListDisjoint l₃ l₂ →
          ListDisjoint l₃ (l₁ ++ l₂) := by
      intro l₁ l₂ l₃ h₁ h₂
      exact listdisjoint_symm (l₁ ++ l₂) l₃ <|
        listdisjoint_append l₁ l₂ l₃
          (listdisjoint_symm l₃ l₁ h₁)
          (listdisjoint_symm l₃ l₂ h₂)
    have pairwise_drop : ∀ (l₁ l₂ : List (EdgePath H))
        (c : EdgePath H),
        List.Pairwise
            (fun a b => ListDisjoint a.1.2 b.1.2)
            (l₁ ++ c :: l₂) →
          List.Pairwise
            (fun a b => ListDisjoint a.1.2 b.1.2)
            (l₁ ++ l₂) := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ c hpair
          simpa using (List.pairwise_cons.mp hpair).2
      | cons d l ih =>
          intro l₂ c hpair
          have hpair' := List.pairwise_cons.mp hpair
          have htail := ih l₂ c hpair'.2
          apply List.pairwise_cons.mpr
          refine ⟨?_, htail⟩
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hpair'.1 a (List.mem_append.mpr (Or.inl ha))
          · exact hpair'.1 a (List.mem_append.mpr (Or.inr (by
              simp [ha])))
    have qsc_base_good : QSCGood P Z [] := by
      dsimp [QSCGood, ListDisjoint]
      refine ⟨hP_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Z]
      · simp
      · constructor
        · intro f hfP hfZ
          simp [Z] at hfZ
        · intro f hfZ hfP
          simp [Z] at hfZ
      · simp
      · simp
      · intro f a b hstep hf
        exact hstep
      · intro f a b hstep hf
        simp [Z] at hstep
    have qsc_base_covers : Covers [] P Z [] := by
      intro f
      simp [Z]
    /-
    let Opposes : EdgePath H → EdgePath H → Prop := fun p q =>
      ∀ (e : β) (a b c d : α),
        (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) →
          (e, (c, d)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) →
            c = b ∧ d = a
    have hOpposes_PU : Opposes P U := by
      intro e a b c d hpstep hustep
      have heP : e ∈ P.1.2 := zip_fst_mem P.1.1 P.1.2 e (a, b) hpstep
      have hres := forall_mem_of_mem
        (fun step : β × (α × α) =>
          ResidualStep step.1 step.2.1 step.2.2)
        _ hU_res' (e, (c, d)) hustep
      change e ∉ P.1.2 ∨ BackStep e c d at hres
      rcases hres with hfree | hback
      · exact False.elim (hfree heP)
      · rcases hback with ⟨r, s, hr_end, hs_start, hlink, hvs, hes⟩
        have hstep_rev :
            (e, (d, c)) ∈
              P.1.2.zip (P.1.1.zip P.1.1.tail) := by
          rw [hvs, hes]
          rw [step_decomp r s e d c hr_end hs_start]
          simp
        have huniq := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
          e a b d c hpstep hstep_rev
        exact ⟨huniq.2.symm, huniq.1.symm⟩
    have nodup_right_of_nodup_append :
        ∀ (l₁ l₂ : List β), (l₁ ++ l₂).Nodup → l₂.Nodup := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ hnodup
          simpa using hnodup
      | cons a l ih =>
          intro l₂ hnodup
          have hnodup' : (a :: (l ++ l₂)).Nodup := by
            simpa [List.cons_append] using hnodup
          apply ih l₂
          exact (List.nodup_cons.mp hnodup').2
    have switch_raw :
        ∀ (p q : EdgePath H) (e : β) (a b : α),
          p.1.2.Nodup → q.1.2.Nodup → Opposes p q →
            (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) →
              (e, (b, a)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) →
                ∃ r s : EdgePath H,
                  r.1.1.head? = p.1.1.head? ∧
                    r.1.1.getLast? = q.1.1.getLast? ∧
                      s.1.1.head? = q.1.1.head? ∧
                        s.1.1.getLast? = p.1.1.getLast? ∧
                          Opposes r s ∧
                            e ∉ r.1.2 ∧ e ∉ s.1.2 ∧
                              (∀ f : β, f ∈ r.1.2 →
                                f ∈ p.1.2 ∨ f ∈ q.1.2) ∧
                                (∀ f : β, f ∈ s.1.2 →
                                  f ∈ p.1.2 ∨ f ∈ q.1.2) ∧
                                    (∀ f : β, f ∈ r.1.2 → f ∈ s.1.2 →
                                      f ∈ p.1.2 ∧ f ∈ q.1.2) := by
      intro p q e a b hp_nodup hq_nodup hOpp hpstep hqstep
      rcases split_at_mem p.1.1 p.1.2 p.2.1 p.2.2.1
          p.2.2.2.1 p.2.2.2.2 e a b hpstep with
        ⟨p₁, p₂, hp₁_start, hp₁_end, hp₂_start, hp₂_end,
          hp_link, hp_vs, hp_es⟩
      rcases split_at_mem q.1.1 q.1.2 q.2.1 q.2.2.1
          q.2.2.2.1 q.2.2.2.2 e b a hqstep with
        ⟨q₁, q₂, hq₁_start, hq₁_end, hq₂_start, hq₂_end,
          hq_link, hq_vs, hq_es⟩
      rcases concat_exists p₁ q₂ (hp₁_end.trans hq₂_start.symm) with
        ⟨r, hr_vs, hr_es, hr_steps, hr_start, hr_end⟩
      rcases concat_exists q₁ p₂ (hq₁_end.trans hp₂_start.symm) with
        ⟨s, hs_vs, hs_es, hs_steps, hs_start, hs_end⟩
      have hp_split_nodup : (p₁.1.2 ++ e :: p₂.1.2).Nodup := by
        rw [← hp_es]
        exact hp_nodup
      have hq_split_nodup : (q₁.1.2 ++ e :: q₂.1.2).Nodup := by
        rw [← hq_es]
        exact hq_nodup
      have he_not_p₁ : e ∉ p₁.1.2 := by
        intro he
        have hnot := left_not_right_of_nodup_append p₁.1.2
          (e :: p₂.1.2) hp_split_nodup e he
        exact hnot (by simp)
      have he_not_q₁ : e ∉ q₁.1.2 := by
        intro he
        have hnot := left_not_right_of_nodup_append q₁.1.2
          (e :: q₂.1.2) hq_split_nodup e he
        exact hnot (by simp)
      have hp_tail_nodup : (e :: p₂.1.2).Nodup :=
        nodup_right_of_nodup_append p₁.1.2 (e :: p₂.1.2)
          hp_split_nodup
      have hq_tail_nodup : (e :: q₂.1.2).Nodup :=
        nodup_right_of_nodup_append q₁.1.2 (e :: q₂.1.2)
          hq_split_nodup
      have he_not_p₂ : e ∉ p₂.1.2 :=
        (List.nodup_cons.mp hp_tail_nodup).1
      have he_not_q₂ : e ∉ q₂.1.2 :=
        (List.nodup_cons.mp hq_tail_nodup).1
      have hp₁_in_p : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail) →
            (f, (u, v)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) := by
        intro f u v hstep
        rw [hp_vs, hp_es]
        rw [step_decomp p₁ p₂ e a b hp₁_end hp₂_start]
        simp [hstep]
      have hp₂_in_p : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) →
            (f, (u, v)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) := by
        intro f u v hstep
        rw [hp_vs, hp_es]
        rw [step_decomp p₁ p₂ e a b hp₁_end hp₂_start]
        simp [hstep]
      have hq₁_in_q : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ q₁.1.2.zip (q₁.1.1.zip q₁.1.1.tail) →
            (f, (u, v)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f u v hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b a hq₁_end hq₂_start]
        simp [hstep]
      have hq₂_in_q : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ q₂.1.2.zip (q₂.1.1.zip q₂.1.1.tail) →
            (f, (u, v)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f u v hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b a hq₁_end hq₂_start]
        simp [hstep]
      have hOpp_rs : Opposes r s := by
        intro f u v w z hrstep hsstep
        have hrstep' :
            (f, (u, v)) ∈ p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail) ∨
              (f, (u, v)) ∈ q₂.1.2.zip (q₂.1.1.zip q₂.1.1.tail) := by
          rw [hr_steps] at hrstep
          exact List.mem_append.mp hrstep
        have hsstep' :
            (f, (w, z)) ∈ q₁.1.2.zip (q₁.1.1.zip q₁.1.1.tail) ∨
              (f, (w, z)) ∈ p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) := by
          rw [hs_steps] at hsstep
          exact List.mem_append.mp hsstep
        rcases hrstep' with hr_p | hr_q
        · rcases hsstep' with hs_q | hs_p
          · exact hOpp f u v w z
              (hp₁_in_p f u v hr_p) (hq₁_in_q f w z hs_q)
          · have hf₁ : f ∈ p₁.1.2 :=
              zip_fst_mem p₁.1.1 p₁.1.2 f (u, v) hr_p
            have hf₂ : f ∈ p₂.1.2 :=
              zip_fst_mem p₂.1.1 p₂.1.2 f (w, z) hs_p
            have hnot := left_not_right_of_nodup_append p₁.1.2
              (e :: p₂.1.2) hp_split_nodup f hf₁
            exact False.elim (hnot (by simp [hf₂]))
        · rcases hsstep' with hs_q | hs_p
          · have hf₂ : f ∈ q₂.1.2 :=
              zip_fst_mem q₂.1.1 q₂.1.2 f (u, v) hr_q
            have hf₁ : f ∈ q₁.1.2 :=
              zip_fst_mem q₁.1.1 q₁.1.2 f (w, z) hs_q
            have hnot := right_not_left_of_nodup_append q₁.1.2
              (e :: q₂.1.2) hq_split_nodup f (by simp [hf₂])
            exact False.elim (hnot hf₁)
          · have h := hOpp f w z u v
              (hp₂_in_p f w z hs_p) (hq₂_in_q f u v hr_q)
            exact ⟨h.2.symm, h.1.symm⟩
      have he_not_r : e ∉ r.1.2 := by
        intro he
        rw [hr_es] at he
        rcases List.mem_append.mp he with he | he
        · exact he_not_p₁ he
        · exact he_not_q₂ he
      have he_not_s : e ∉ s.1.2 := by
        intro he
        rw [hs_es] at he
        rcases List.mem_append.mp he with he | he
        · exact he_not_q₁ he
        · exact he_not_p₂ he
      have hr_old : ∀ f : β, f ∈ r.1.2 →
          f ∈ p.1.2 ∨ f ∈ q.1.2 := by
        intro f hf
        rw [hr_es] at hf
        rcases List.mem_append.mp hf with hf | hf
        · exact Or.inl (by rw [hp_es]; simp [hf])
        · exact Or.inr (by rw [hq_es]; simp [hf])
      have hs_old : ∀ f : β, f ∈ s.1.2 →
          f ∈ p.1.2 ∨ f ∈ q.1.2 := by
        intro f hf
        rw [hs_es] at hf
        rcases List.mem_append.mp hf with hf | hf
        · exact Or.inr (by rw [hq_es]; simp [hf])
        · exact Or.inl (by rw [hp_es]; simp [hf])
      have hcommon : ∀ f : β, f ∈ r.1.2 → f ∈ s.1.2 →
          f ∈ p.1.2 ∧ f ∈ q.1.2 := by
        intro f hrf hsf
        rw [hr_es] at hrf
        rw [hs_es] at hsf
        rcases List.mem_append.mp hrf with hrf | hrf
        · rcases List.mem_append.mp hsf with hsf | hsf
          · exact ⟨by rw [hp_es]; simp [hrf], by rw [hq_es]; simp [hsf]⟩
          · have hf₁ : f ∈ p₁.1.2 := hrf
            have hf₂ : f ∈ p₂.1.2 := hsf
            have hnot := left_not_right_of_nodup_append p₁.1.2
              (e :: p₂.1.2) hp_split_nodup f hf₁
            exact False.elim (hnot (by simp [hf₂]))
        · rcases List.mem_append.mp hsf with hsf | hsf
          · have hf₂ : f ∈ q₂.1.2 := hrf
            have hf₁ : f ∈ q₁.1.2 := hsf
            have hnot := right_not_left_of_nodup_append q₁.1.2
              (e :: q₂.1.2) hq_split_nodup f (by simp [hf₂])
            exact False.elim (hnot hf₁)
          · exact ⟨by rw [hp_es]; simp [hsf], by rw [hq_es]; simp [hrf]⟩
      exact ⟨r, s, hr_start.trans hp₁_start, hr_end.trans hq₂_end,
        hs_start.trans hq₁_start, hs_end.trans hp₂_end, hOpp_rs,
        he_not_r, he_not_s, hr_old, hs_old, hcommon⟩
    let Good : EdgePath H → EdgePath H → Prop := fun p q =>
      p.1.1.head? = some x ∧
        p.1.1.getLast? = some x' ∧
          q.1.1.head? = some x ∧
            q.1.1.getLast? = some x' ∧
              p.1.2.Nodup ∧ q.1.2.Nodup ∧ Opposes p q
    have augment :
        ∀ (k : Nat) (p q : EdgePath H),
          (pathEdgeSet p ∩ pathEdgeSet q).card = k →
            Good p q →
              ∃ r s : EdgePath H,
                Good r s ∧
                  pathEdgeSet r ∩ pathEdgeSet s = ∅ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro p q hk hgood
          by_cases hI : pathEdgeSet p ∩ pathEdgeSet q = ∅
          · exact ⟨p, q, hgood, hI⟩
          · have hI_nonempty :
                (pathEdgeSet p ∩ pathEdgeSet q).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr hI
            rcases hI_nonempty with ⟨e, he⟩
            have heP_fin : e ∈ pathEdgeSet p :=
              (Finset.mem_inter.mp he).1
            have heQ_fin : e ∈ pathEdgeSet q :=
              (Finset.mem_inter.mp he).2
            have heP : e ∈ p.1.2 := by
              change e ∈ p.1.2.toFinset at heP_fin
              exact List.mem_toFinset.mp heP_fin
            have heQ : e ∈ q.1.2 := by
              change e ∈ q.1.2.toFinset at heQ_fin
              exact List.mem_toFinset.mp heQ_fin
            rcases hgood with
              ⟨hp_start, hp_end, hq_start, hq_end,
                hp_nodup, hq_nodup, hOpp⟩
            rcases edge_step_exists p e heP with ⟨a, b, hpstep⟩
            rcases edge_step_exists q e heQ with ⟨c, d, hqstep⟩
            have hrev := hOpp e a b c d hpstep hqstep
            have hc : c = b := hrev.1
            have hd : d = a := hrev.2
            subst c
            subst d
            rcases switch_raw p q e a b hp_nodup hq_nodup hOpp
                hpstep hqstep with
              ⟨r, s, hr_start, hr_end, hs_start, hs_end, hrsOpp,
                her, hes, hr_old, hs_old, hcommon⟩
            rcases dedup_path r with
              ⟨r', hrd_start, hrd_end, hr_nodup, hrd_sub⟩
            rcases dedup_path s with
              ⟨s', hsd_start, hsd_end, hs_nodup, hsd_sub⟩
            have hrsOpp' : Opposes r' s' := by
              intro f u v w z hrstep hsstep
              have hrstep' := forall_mem_of_mem
                (fun step : β × (α × α) =>
                  step ∈ r.1.2.zip (r.1.1.zip r.1.1.tail))
                _ hrd_sub (f, (u, v)) hrstep
              have hsstep' := forall_mem_of_mem
                (fun step : β × (α × α) =>
                  step ∈ s.1.2.zip (s.1.1.zip s.1.1.tail))
                _ hsd_sub (f, (w, z)) hsstep
              exact hrsOpp f u v w z hrstep' hsstep'
            have hGood' : Good r' s' := by
              exact ⟨(hrd_start.trans hr_start).trans hp_start,
                (hrd_end.trans hr_end).trans hq_end,
                (hsd_start.trans hs_start).trans hq_start,
                (hsd_end.trans hs_end).trans hp_end,
                hr_nodup, hs_nodup, hrsOpp'⟩
            have hr_support : ∀ f : β, f ∈ r'.1.2 → f ∈ r.1.2 :=
              edge_support_subset_of_step_subset r r' hrd_sub
            have hs_support : ∀ f : β, f ∈ s'.1.2 → f ∈ s.1.2 :=
              edge_support_subset_of_step_subset s s' hsd_sub
            have hI_subset :
                pathEdgeSet r' ∩ pathEdgeSet s' ⊆
                  pathEdgeSet p ∩ pathEdgeSet q := by
              intro f hf
              have hrf_fin : f ∈ pathEdgeSet r' :=
                (Finset.mem_inter.mp hf).1
              have hsf_fin : f ∈ pathEdgeSet s' :=
                (Finset.mem_inter.mp hf).2
              have hrf : f ∈ r'.1.2 := by
                change f ∈ r'.1.2.toFinset at hrf_fin
                exact List.mem_toFinset.mp hrf_fin
              have hsf : f ∈ s'.1.2 := by
                change f ∈ s'.1.2.toFinset at hsf_fin
                exact List.mem_toFinset.mp hsf_fin
              have hold := hcommon f (hr_support f hrf) (hs_support f hsf)
              apply Finset.mem_inter.mpr
              constructor
              · change f ∈ p.1.2.toFinset
                exact List.mem_toFinset.mpr hold.1
              · change f ∈ q.1.2.toFinset
                exact List.mem_toFinset.mpr hold.2
            have he_not_r' : e ∉ r'.1.2 := by
              intro he'
              exact her (hr_support e he')
            have he_not_Inew :
                e ∉ pathEdgeSet r' ∩ pathEdgeSet s' := by
              intro he'
              have he'_fin : e ∈ pathEdgeSet r' :=
                (Finset.mem_inter.mp he').1
              change e ∈ r'.1.2.toFinset at he'_fin
              exact he_not_r' (List.mem_toFinset.mp he'_fin)
            have hI_ne :
                pathEdgeSet r' ∩ pathEdgeSet s' ≠
                  pathEdgeSet p ∩ pathEdgeSet q := by
              intro heq
              apply he_not_Inew
              rw [heq]
              exact he
            have hI_ssub :
                pathEdgeSet r' ∩ pathEdgeSet s' ⊂
                  pathEdgeSet p ∩ pathEdgeSet q :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hI_subset, hI_ne⟩
            have hcard := Finset.card_lt_card hI_ssub
            have hcard_lt :
                (pathEdgeSet r' ∩ pathEdgeSet s').card < k := by
              calc
                (pathEdgeSet r' ∩ pathEdgeSet s').card <
                    (pathEdgeSet p ∩ pathEdgeSet q).card := hcard
                _ = k := hk
            exact ih _ hcard_lt r' s' rfl hGood'
    have hGood_PU : Good P U := by
      exact ⟨hP_start, hP_end, hU_start, hU_end,
        hP_nodup, hU_nodup, hOpposes_PU⟩
    have haug := augment (pathEdgeSet P ∩ pathEdgeSet U).card P U rfl hGood_PU
    rcases haug with ⟨P', U', hGood', hdisj⟩
    rcases hGood' with
      ⟨hP'_start, hP'_end, hU'_start, hU'_end,
        hP'_nodup, hU'_nodup, hP'U'_opp⟩
    -/
    have qsc_u_step :
        ∀ (used : List β) (z : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β) (b : α),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ P.1.2 → H.toGraph.IsLink e z b → e ∉ used →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z q s C e b hused hq_start hq_end hs_start hs_end
        hgood hcov hfree hlink heused
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      have he_not_q : e ∉ q.1.2 := by
        intro heq
        have hactive := (hcov e).mp (Or.inl heq)
        rcases hactive with ⟨heP, _⟩ | ⟨heU, _⟩
        · exact hfree heP
        · exact heused heU
      have he_not_s : e ∉ s.1.2 := by
        intro hes
        have hactive := (hcov e).mp (Or.inr (Or.inl hes))
        rcases hactive with ⟨heP, _⟩ | ⟨heU, _⟩
        · exact hfree heP
        · exact heused heU
      have he_not_C : ∀ c ∈ C, e ∉ c.1.2 := by
        intro c hc hec
        have hactive := (hcov e).mp (Or.inr (Or.inr ⟨c, hc, hec⟩))
        rcases hactive with ⟨heP, _⟩ | ⟨heU, _⟩
        · exact hfree heP
        · exact heused heU
      rcases one_edge_exists z b e hlink with
        ⟨r, hrv, hre, hr_start, hr_end, hr_steps⟩
      rcases concat_exists s r (hs_end.trans hr_start.symm) with
        ⟨s', hs'v, hs'e, hs'steps, hs'_start, hs'_end⟩
      have hs_single : ListDisjoint s.1.2 [e] := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf hfe
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_s hf
        · intro f hfe hf
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_s hf
      have hq_single : ListDisjoint q.1.2 [e] := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf hfe
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_q hf
        · intro f hfe hf
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_q hf
      have hnew_nodup : (s.1.2 ++ [e]).Nodup :=
        nodup_append_of_disjoint s.1.2 [e] hs_nodup (by simp) hs_single.1
      have hq_single_symm : ListDisjoint [e] q.1.2 :=
        listdisjoint_symm _ _ hq_single
      have hsingle_C : ∀ c ∈ C, ListDisjoint [e] c.1.2 := by
        intro c hc
        dsimp [ListDisjoint]
        constructor
        · intro f hfe hfC
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_C c hc hfC
        · intro f hfC hfe
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_C c hc hfC
      have hqs_new : ListDisjoint q.1.2 (s.1.2 ++ [e]) := by
        exact listdisjoint_append_right s.1.2 [e] q.1.2
          hqs hq_single
      have hC_cross_new :
          ∀ c ∈ C,
            ListDisjoint q.1.2 c.1.2 ∧
              ListDisjoint (s.1.2 ++ [e]) c.1.2 := by
        intro c hc
        have hold := hC_cross c hc
        refine ⟨hold.1, ?_⟩
        exact listdisjoint_append s.1.2 [e] c.1.2
          hold.2 (hsingle_C c hc)
      have hgood_new : QSCGood q s' C := by
        dsimp [QSCGood]
        refine ⟨hq_nodup, ?_, hC_good, ?_, ?_, hC_pair,
          hq_oriented, ?_⟩
        · rw [hs'e]
          simpa [hre] using hnew_nodup
        · rw [hs'e, hre]
          exact hqs_new
        · intro c hc
          rw [hs'e, hre]
          exact hC_cross_new c hc
        · intro f u v hstep hf
          rw [hs'steps] at hstep
          rcases List.mem_append.mp hstep with hstep | hstep
          · exact hs_oriented f u v hstep hf
          · have hmem : (f, (u, v)) ∈ [(e, (z, b))] := by
              simpa [hr_steps] using hstep
            have heq := List.mem_singleton.mp hmem
            have hfe : f = e := congrArg Prod.fst heq
            subst f
            exact False.elim (hfree hf)
      have hcov_new : Covers (used ++ [e]) q s' C := by
        intro f
        rw [hs'e, hre]
        by_cases hfe : f = e
        · subst f
          simp [hfree, heused]
        · simpa [hfe] using hcov f
      exact ⟨q, s', C, hq_start, hq_end, hs'_start.trans hs_start,
        hs'_end.trans hr_end, hgood_new, hcov_new⟩
    have qsc_r_q_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ used → e ∈ P.1.2 →
                    (e, (b, z)) ∈
                      P.1.2.zip (P.1.1.zip P.1.1.tail) →
                      e ∈ q.1.2 →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov heused heP hPstep heq
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      rcases edge_step_exists q e heq with ⟨u, v, hqstep⟩
      have hqstepP := hq_oriented e u v hqstep heP
      have huv := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
        e b z u v hPstep hqstepP
      have hu : u = b := huv.1.symm
      have hv : v = z := huv.2.symm
      subst u
      subst v
      rcases split_at_mem q.1.1 q.1.2 q.2.1 q.2.2.1
          q.2.2.2.1 q.2.2.2.2 e b z hqstep with
        ⟨q₁, q₂, hq₁_start, hq₁_end, hq₂_start, hq₂_end,
          hq_link, hq_vs, hq_es⟩
      have hq_split_nodup : (q₁.1.2 ++ e :: q₂.1.2).Nodup := by
        rw [← hq_es]
        exact hq_nodup
      have hq₁_nodup : q₁.1.2.Nodup :=
        nodup_left_of_append q₁.1.2 (e :: q₂.1.2) hq_split_nodup
      have hq_tail_nodup : (e :: q₂.1.2).Nodup :=
        nodup_right_of_append q₁.1.2 (e :: q₂.1.2) hq_split_nodup
      have hq₂_nodup : q₂.1.2.Nodup :=
        (List.nodup_cons.mp hq_tail_nodup).2
      have hq₁_q₂ : ListDisjoint q₁.1.2 q₂.1.2 := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf₁ hf₂
          have hnot := left_not_right_of_nodup_append q₁.1.2
            (e :: q₂.1.2) hq_split_nodup f hf₁
          exact hnot (by simp [hf₂])
        · intro f hf₂ hf₁
          have hnot := right_not_left_of_nodup_append q₁.1.2
            (e :: q₂.1.2) hq_split_nodup f (by simp [hf₂])
          exact hnot hf₁
      have hq₁_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              q₁.1.2.zip (q₁.1.1.zip q₁.1.1.tail) →
            (f, (a', b')) ∈
              q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f a' b' hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b z hq₁_end hq₂_start]
        simp [hstep]
      have hq₂_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              q₂.1.2.zip (q₂.1.1.zip q₂.1.1.tail) →
            (f, (a', b')) ∈
              q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f a' b' hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b z hq₁_end hq₂_start]
        simp [hstep]
      have hq₁_support : ∀ f : β, f ∈ q₁.1.2 → f ∈ q.1.2 := by
        intro f hf
        rcases edge_step_exists q₁ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem q.1.1 q.1.2 f (a', b')
          (hq₁_step f a' b' hstep)
      have hq₂_support : ∀ f : β, f ∈ q₂.1.2 → f ∈ q.1.2 := by
        intro f hf
        rcases edge_step_exists q₂ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem q.1.1 q.1.2 f (a', b')
          (hq₂_step f a' b' hstep)
      rcases concat_exists s q₂ (hs_end.trans hq₂_start.symm) with
        ⟨t, ht_vs, ht_es, ht_steps, ht_start, ht_end⟩
      have hs_q₂ : ListDisjoint s.1.2 q₂.1.2 :=
        listdisjoint_of_subset_right s.1.2 q.1.2 q₂.1.2
          hq₂_support (listdisjoint_symm q.1.2 s.1.2 hqs)
      have ht_nodup : t.1.2.Nodup := by
        rw [ht_es]
        exact nodup_append_of_disjoint s.1.2 q₂.1.2
          hs_nodup hq₂_nodup hs_q₂.1
      have ht_q₁ : ListDisjoint (s.1.2 ++ q₂.1.2) q₁.1.2 :=
        listdisjoint_append s.1.2 q₂.1.2 q₁.1.2
          (listdisjoint_of_subset_right s.1.2 q.1.2 q₁.1.2
            hq₁_support (listdisjoint_symm q.1.2 s.1.2 hqs))
          (listdisjoint_symm q₁.1.2 q₂.1.2 hq₁_q₂)
      have hC_cross_new :
          ∀ c ∈ C,
            ListDisjoint t.1.2 c.1.2 ∧
              ListDisjoint q₁.1.2 c.1.2 := by
        intro c hc
        have hold := hC_cross c hc
        have hq₂c := listdisjoint_of_subset_left q.1.2 c.1.2 q₂.1.2
          hq₂_support hold.1
        have hq₁c := listdisjoint_of_subset_left q.1.2 c.1.2 q₁.1.2
          hq₁_support hold.1
        refine ⟨?_, hq₁c⟩
        rw [ht_es]
        exact listdisjoint_append s.1.2 q₂.1.2 c.1.2
          hold.2 hq₂c
      have ht_oriented : POriented t := by
        intro f a' b' hstep hf
        rw [ht_steps] at hstep
        rcases List.mem_append.mp hstep with hstep | hstep
        · exact hs_oriented f a' b' hstep hf
        · exact hq_oriented f a' b' (hq₂_step f a' b' hstep) hf
      have hq₁_oriented : POriented q₁ := by
        intro f a' b' hstep hf
        exact hq_oriented f a' b' (hq₁_step f a' b' hstep) hf
      have hgood_new : QSCGood t q₁ C := by
        dsimp [QSCGood]
        refine ⟨?_, hq₁_nodup, hC_good, ?_, hC_cross_new,
          hC_pair, ht_oriented, hq₁_oriented⟩
        · exact ht_nodup
        · rw [ht_es]
          exact ht_q₁
      have hcov_new : Covers (used ++ [e]) t q₁ C := by
        intro f
        by_cases hfe : f = e
        · subst f
          have he_not_s : e ∉ s.1.2 := hqs.1 e heq
          have he_not_q₁ : e ∉ q₁.1.2 := by
            have hnot := (List.nodup_append.mp hq_split_nodup).2.2
            intro heq₁
            exact (hnot e heq₁ e (by simp)) rfl
          have he_not_q₂ : e ∉ q₂.1.2 :=
            (List.nodup_cons.mp hq_tail_nodup).1
          have he_not_C : ∀ c ∈ C, e ∉ c.1.2 := by
            intro c hc
            exact (hC_cross c hc).1.1 e heq
          constructor
          · intro hleft
            exfalso
            rcases hleft with hleft | hleft
            · rw [ht_es] at hleft
              rcases List.mem_append.mp hleft with hleft | hleft
              · exact he_not_s hleft
              · exact he_not_q₂ hleft
            · rcases hleft with hleft | ⟨c, hc, hleft⟩
              · exact he_not_q₁ hleft
              · exact he_not_C c hc hleft
          · intro hright
            rcases hright with ⟨_, hnot⟩ | ⟨hin, hnot⟩
            · exact False.elim (hnot (by simp))
            · exact False.elim (hnot heP)
        · have hleft :
              (f ∈ s.1.2 ++ q₂.1.2 ∨ f ∈ q₁.1.2 ∨
                ∃ c ∈ C, f ∈ c.1.2) ↔
                (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨
                  ∃ c ∈ C, f ∈ c.1.2) := by
            rw [hq_es]
            simp [hfe, or_assoc, or_left_comm]
          rw [ht_es]
          exact hleft.trans ((hcov f).trans (by
            simp [hfe]))
      exact ⟨t, q₁, C, ht_start.trans hs_start,
        ht_end.trans (hq₂_end.trans hq_end),
        hq₁_start.trans hq_start, hq₁_end, hgood_new, hcov_new⟩
    have qsc_r_s_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ used → e ∈ P.1.2 →
                    (e, (b, z)) ∈
                      P.1.2.zip (P.1.1.zip P.1.1.tail) →
                      e ∈ s.1.2 →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov heused heP hPstep hes
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      rcases edge_step_exists s e hes with ⟨u, v, hsstep⟩
      have hsstepP := hs_oriented e u v hsstep heP
      have huv := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
        e b z u v hPstep hsstepP
      have hu : u = b := huv.1.symm
      have hv : v = z := huv.2.symm
      subst u
      subst v
      rcases split_at_mem s.1.1 s.1.2 s.2.1 s.2.2.1
          s.2.2.2.1 s.2.2.2.2 e b z hsstep with
        ⟨s₁, s₂, hs₁_start, hs₁_end, hs₂_start, hs₂_end,
          hs_link, hs_vs, hs_es⟩
      have hs_split_nodup : (s₁.1.2 ++ e :: s₂.1.2).Nodup := by
        rw [← hs_es]
        exact hs_nodup
      have hs₁_nodup : s₁.1.2.Nodup :=
        nodup_left_of_append s₁.1.2 (e :: s₂.1.2) hs_split_nodup
      have hs_tail_nodup : (e :: s₂.1.2).Nodup :=
        nodup_right_of_append s₁.1.2 (e :: s₂.1.2) hs_split_nodup
      have hs₂_nodup : s₂.1.2.Nodup :=
        (List.nodup_cons.mp hs_tail_nodup).2
      have hs₁_s₂ : ListDisjoint s₁.1.2 s₂.1.2 := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf₁ hf₂
          have hnot := left_not_right_of_nodup_append s₁.1.2
            (e :: s₂.1.2) hs_split_nodup f hf₁
          exact hnot (by simp [hf₂])
        · intro f hf₂ hf₁
          have hnot := right_not_left_of_nodup_append s₁.1.2
            (e :: s₂.1.2) hs_split_nodup f (by simp [hf₂])
          exact hnot hf₁
      have hs₁_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              s₁.1.2.zip (s₁.1.1.zip s₁.1.1.tail) →
            (f, (a', b')) ∈
              s.1.2.zip (s.1.1.zip s.1.1.tail) := by
        intro f a' b' hstep
        rw [hs_vs, hs_es]
        rw [step_decomp s₁ s₂ e b z hs₁_end hs₂_start]
        simp [hstep]
      have hs₂_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              s₂.1.2.zip (s₂.1.1.zip s₂.1.1.tail) →
            (f, (a', b')) ∈
              s.1.2.zip (s.1.1.zip s.1.1.tail) := by
        intro f a' b' hstep
        rw [hs_vs, hs_es]
        rw [step_decomp s₁ s₂ e b z hs₁_end hs₂_start]
        simp [hstep]
      have hs₁_support : ∀ f : β, f ∈ s₁.1.2 → f ∈ s.1.2 := by
        intro f hf
        rcases edge_step_exists s₁ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem s.1.1 s.1.2 f (a', b')
          (hs₁_step f a' b' hstep)
      have hs₂_support : ∀ f : β, f ∈ s₂.1.2 → f ∈ s.1.2 := by
        intro f hf
        rcases edge_step_exists s₂ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem s.1.1 s.1.2 f (a', b')
          (hs₂_step f a' b' hstep)
      have hq_s₁ : ListDisjoint q.1.2 s₁.1.2 :=
        listdisjoint_of_subset_right q.1.2 s.1.2 s₁.1.2
          hs₁_support hqs
      have hC_good_new :
          ∀ c ∈ s₂ :: C,
            c.1.2.Nodup ∧ c.1.1.head? = c.1.1.getLast? ∧
              POriented c := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · refine ⟨hs₂_nodup, ?_, ?_⟩
          · exact hs₂_start.trans (hs₂_end.trans hs_end).symm
          · intro f a' b' hstep hf
            exact hs_oriented f a' b' (hs₂_step f a' b' hstep) hf
        · exact hC_good c hc
      have hC_cross_new :
          ∀ c ∈ s₂ :: C,
            ListDisjoint q.1.2 c.1.2 ∧
              ListDisjoint s₁.1.2 c.1.2 := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with hcs₂ | hc
        · subst c
          exact ⟨listdisjoint_symm s₂.1.2 q.1.2
            (listdisjoint_of_subset_left s.1.2 q.1.2 s₂.1.2
              hs₂_support (listdisjoint_symm q.1.2 s.1.2 hqs)),
            hs₁_s₂⟩
        · have hold := hC_cross c hc
          exact ⟨hold.1,
            listdisjoint_of_subset_left s.1.2 c.1.2 s₁.1.2
              hs₁_support hold.2⟩
      have hC_pair_new :
          List.Pairwise
            (fun c d => ListDisjoint c.1.2 d.1.2) (s₂ :: C) := by
        apply List.pairwise_cons.mpr
        refine ⟨?_, hC_pair⟩
        intro c hc
        exact listdisjoint_of_subset_left s.1.2 c.1.2 s₂.1.2
          hs₂_support (hC_cross c hc).2
      have hs₁_oriented : POriented s₁ := by
        intro f a' b' hstep hf
        exact hs_oriented f a' b' (hs₁_step f a' b' hstep) hf
      have hgood_new : QSCGood q s₁ (s₂ :: C) := by
        dsimp [QSCGood]
        refine ⟨hq_nodup, hs₁_nodup, hC_good_new, hq_s₁,
          hC_cross_new, hC_pair_new, hq_oriented, hs₁_oriented⟩
      have hcov_new : Covers (used ++ [e]) q s₁ (s₂ :: C) := by
        intro f
        by_cases hfe : f = e
        · subst f
          have he_not_q : e ∉ q.1.2 := hqs.2 e hes
          have he_not_s₁ : e ∉ s₁.1.2 := by
            have hnot := (List.nodup_append.mp hs_split_nodup).2.2
            intro hes₁
            exact (hnot e hes₁ e (by simp)) rfl
          have he_not_s₂ : e ∉ s₂.1.2 :=
            (List.nodup_cons.mp hs_tail_nodup).1
          have he_not_C : ∀ c ∈ C, e ∉ c.1.2 := by
            intro c hc
            exact (hC_cross c hc).2.1 e hes
          have he_not_C_new : ∀ c ∈ s₂ :: C, e ∉ c.1.2 := by
            intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with hc | hc
            · subst c
              exact he_not_s₂
            · exact he_not_C c hc
          constructor
          · intro hleft
            exfalso
            rcases hleft with hleft | hleft
            · exact he_not_q hleft
            · rcases hleft with hleft | ⟨c, hc, hleft⟩
              · exact he_not_s₁ hleft
              · exact he_not_C_new c hc hleft
          · intro hright
            rcases hright with ⟨_, hnot⟩ | ⟨hin, hnot⟩
            · exact False.elim (hnot (by simp))
            · exact False.elim (hnot heP)
        · have hleft :
              (f ∈ q.1.2 ∨ f ∈ s₁.1.2 ∨
                ∃ c ∈ s₂ :: C, f ∈ c.1.2) ↔
                (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨
                  ∃ c ∈ C, f ∈ c.1.2) := by
            rw [hs_es]
            simp [hfe, or_assoc]
          exact hleft.trans ((hcov f).trans (by
            simp [hfe]))
      exact ⟨q, s₁, s₂ :: C, hq_start, hq_end,
        hs₁_start.trans hs_start, hs₁_end, hgood_new, hcov_new⟩
    have qsc_r_c_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ used → e ∈ P.1.2 →
                    (e, (b, z)) ∈
                      P.1.2.zip (P.1.1.zip P.1.1.tail) →
                      (∃ c ∈ C, e ∈ c.1.2) →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov heused heP hPstep hcex
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      rcases hcex with ⟨c, hcC, hce⟩
      rcases List.mem_iff_append.mp hcC with ⟨C₁, C₂, hCeq⟩
      have hc_good := hC_good c hcC
      rcases edge_step_exists c e hce with ⟨u, v, hcstep⟩
      have hcstepP := hc_good.2.2 e u v hcstep heP
      have huv := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
        e b z u v hPstep hcstepP
      have hu : u = b := huv.1.symm
      have hv : v = z := huv.2.symm
      subst u
      subst v
      rcases split_at_mem c.1.1 c.1.2 c.2.1 c.2.2.1
          c.2.2.2.1 c.2.2.2.2 e b z hcstep with
        ⟨c₁, c₂, hc₁_start, hc₁_end, hc₂_start, hc₂_end,
          hc_link, hc_vs, hc_es⟩
      have hc_split_nodup : (c₁.1.2 ++ e :: c₂.1.2).Nodup := by
        rw [← hc_es]
        exact hc_good.1
      have hc₁_nodup : c₁.1.2.Nodup :=
        nodup_left_of_append c₁.1.2 (e :: c₂.1.2) hc_split_nodup
      have hc_tail_nodup : (e :: c₂.1.2).Nodup :=
        nodup_right_of_append c₁.1.2 (e :: c₂.1.2) hc_split_nodup
      have hc₂_nodup : c₂.1.2.Nodup :=
        (List.nodup_cons.mp hc_tail_nodup).2
      have hc₁_c₂ : ListDisjoint c₁.1.2 c₂.1.2 := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf₁ hf₂
          have hnot := left_not_right_of_nodup_append c₁.1.2
            (e :: c₂.1.2) hc_split_nodup f hf₁
          exact hnot (by simp [hf₂])
        · intro f hf₂ hf₁
          have hnot := right_not_left_of_nodup_append c₁.1.2
            (e :: c₂.1.2) hc_split_nodup f (by simp [hf₂])
          exact hnot hf₁
      have hc₁_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              c₁.1.2.zip (c₁.1.1.zip c₁.1.1.tail) →
            (f, (a', b')) ∈
              c.1.2.zip (c.1.1.zip c.1.1.tail) := by
        intro f a' b' hstep
        rw [hc_vs, hc_es]
        rw [step_decomp c₁ c₂ e b z hc₁_end hc₂_start]
        simp [hstep]
      have hc₂_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              c₂.1.2.zip (c₂.1.1.zip c₂.1.1.tail) →
            (f, (a', b')) ∈
              c.1.2.zip (c.1.1.zip c.1.1.tail) := by
        intro f a' b' hstep
        rw [hc_vs, hc_es]
        rw [step_decomp c₁ c₂ e b z hc₁_end hc₂_start]
        simp [hstep]
      have hc₁_support : ∀ f : β, f ∈ c₁.1.2 → f ∈ c.1.2 := by
        intro f hf
        rcases edge_step_exists c₁ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem c.1.1 c.1.2 f (a', b')
          (hc₁_step f a' b' hstep)
      have hc₂_support : ∀ f : β, f ∈ c₂.1.2 → f ∈ c.1.2 := by
        intro f hf
        rcases edge_step_exists c₂ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem c.1.1 c.1.2 f (a', b')
          (hc₂_step f a' b' hstep)
      have hc₂_join_c₁ : c₂.1.1.getLast? = c₁.1.1.head? := by
        exact hc₂_end.trans (hc_good.2.1.symm.trans hc₁_start.symm)
      rcases concat_exists c₂ c₁ hc₂_join_c₁ with
        ⟨d, hd_vs, hd_es, hd_steps, hd_start, hd_end⟩
      have hd_nodup : d.1.2.Nodup := by
        rw [hd_es]
        exact nodup_append_of_disjoint c₂.1.2 c₁.1.2
          hc₂_nodup hc₁_nodup (listdisjoint_symm _ _ hc₁_c₂).1
      have hd_support : ∀ f : β, f ∈ d.1.2 → f ∈ c.1.2 := by
        intro f hf
        rw [hd_es] at hf
        rcases List.mem_append.mp hf with hf | hf
        · rcases edge_step_exists c₂ f hf with ⟨a', b', hstep⟩
          exact zip_fst_mem c.1.1 c.1.2 f (a', b')
            (hc₂_step f a' b' hstep)
        · rcases edge_step_exists c₁ f hf with ⟨a', b', hstep⟩
          exact zip_fst_mem c.1.1 c.1.2 f (a', b')
            (hc₁_step f a' b' hstep)
      have hd_oriented : POriented d := by
        intro f a' b' hstep hf
        rw [hd_steps] at hstep
        rcases List.mem_append.mp hstep with hstep | hstep
        · exact hc_good.2.2 f a' b'
            (hc₂_step f a' b' hstep) hf
        · exact hc_good.2.2 f a' b'
            (hc₁_step f a' b' hstep) hf
      have hc_closed : c.1.1.head? = c.1.1.getLast? := hc_good.2.1
      have hd_start' : d.1.1.head? = some z :=
        hd_start.trans hc₂_start
      have hd_end' : d.1.1.getLast? = some b :=
        hd_end.trans hc₁_end
      rcases concat_exists s d (hs_end.trans hd_start'.symm) with
        ⟨t, ht_vs, ht_es, ht_steps, ht_start, ht_end⟩
      have hs_d : ListDisjoint s.1.2 d.1.2 :=
        listdisjoint_symm d.1.2 s.1.2
          (listdisjoint_of_subset_left c.1.2 s.1.2 d.1.2
            hd_support
            (listdisjoint_symm s.1.2 c.1.2 (hC_cross c hcC).2))
      have ht_nodup : t.1.2.Nodup := by
        rw [ht_es]
        exact nodup_append_of_disjoint s.1.2 d.1.2
          hs_nodup hd_nodup hs_d.1
      have hq_d : ListDisjoint q.1.2 d.1.2 :=
        listdisjoint_symm d.1.2 q.1.2
          (listdisjoint_of_subset_left c.1.2 q.1.2 d.1.2
            hd_support
            (listdisjoint_symm q.1.2 c.1.2 (hC_cross c hcC).1))
      have hq_t : ListDisjoint q.1.2 (s.1.2 ++ d.1.2) :=
        listdisjoint_append_right s.1.2 d.1.2 q.1.2 hqs hq_d
      have hq_t' : ListDisjoint q.1.2 t.1.2 := by
        rw [ht_es]
        exact hq_t
      have hpair_decomp :
          List.Pairwise
            (fun c d => ListDisjoint c.1.2 d.1.2)
            (C₁ ++ c :: C₂) := by
        rw [← hCeq]
        exact hC_pair
      have hpair_parts := List.pairwise_append.mp hpair_decomp
      have hpair_left_c : ∀ a ∈ C₁, ListDisjoint a.1.2 c.1.2 := by
        intro a ha
        exact hpair_parts.2.2 a ha c (by simp)
      have hpair_c_right : ∀ a ∈ C₂, ListDisjoint c.1.2 a.1.2 := by
        intro a ha
        have htail := (List.pairwise_cons.mp hpair_parts.2.1).1
        exact htail a ha
      have hpair_c_removed :
          ∀ a ∈ C₁ ++ C₂,
            ListDisjoint c.1.2 a.1.2 ∧
              ListDisjoint a.1.2 c.1.2 := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have h := hpair_left_c a ha
          exact ⟨listdisjoint_symm _ _ h, h⟩
        · have h := hpair_c_right a ha
          exact ⟨h, listdisjoint_symm _ _ h⟩
      have hC_good_removed :
          ∀ a ∈ C₁ ++ C₂,
            a.1.2.Nodup ∧ a.1.1.head? = a.1.1.getLast? ∧
              POriented a := by
        intro a ha
        have haC : a ∈ C := by
          rcases List.mem_append.mp ha with ha | ha
          · rw [hCeq]
            simp [ha]
          · rw [hCeq]
            simp [ha]
        exact hC_good a haC
      have hC_cross_removed :
          ∀ a ∈ C₁ ++ C₂,
            ListDisjoint q.1.2 a.1.2 ∧
              ListDisjoint t.1.2 a.1.2 := by
        intro a ha
        have haC : a ∈ C := by
          rcases List.mem_append.mp ha with ha | ha
          · rw [hCeq]
            simp [ha]
          · rw [hCeq]
            simp [ha]
        have hold := hC_cross a haC
        have hda := listdisjoint_of_subset_left c.1.2 a.1.2 d.1.2
          hd_support (hpair_c_removed a ha).1
        refine ⟨hold.1, ?_⟩
        rw [ht_es]
        exact listdisjoint_append s.1.2 d.1.2 a.1.2 hold.2 hda
      have hC_pair_removed :
          List.Pairwise
            (fun c d => ListDisjoint c.1.2 d.1.2)
            (C₁ ++ C₂) := by
        exact pairwise_drop C₁ C₂ c hpair_decomp
      have ht_oriented : POriented t := by
        intro f a' b' hstep hf
        rw [ht_steps] at hstep
        rcases List.mem_append.mp hstep with hstep | hstep
        · exact hs_oriented f a' b' hstep hf
        · exact hd_oriented f a' b' hstep hf
      have hgood_new : QSCGood q t (C₁ ++ C₂) := by
        dsimp [QSCGood]
        refine ⟨hq_nodup, ht_nodup, hC_good_removed, hq_t',
          hC_cross_removed, hC_pair_removed, hq_oriented, ht_oriented⟩
      have he_not_q : e ∉ q.1.2 := (hC_cross c hcC).1.2 e hce
      have he_not_s : e ∉ s.1.2 := (hC_cross c hcC).2.2 e hce
      have he_not_d : e ∉ d.1.2 := by
        have he_not_c₁ : e ∉ c₁.1.2 := by
          have hnot := (List.nodup_append.mp hc_split_nodup).2.2
          intro hec₁
          exact (hnot e hec₁ e (by simp)) rfl
        have he_not_c₂ : e ∉ c₂.1.2 :=
          (List.nodup_cons.mp hc_tail_nodup).1
        intro hed
        rw [hd_es] at hed
        rcases List.mem_append.mp hed with hed | hed
        · exact he_not_c₂ hed
        · exact he_not_c₁ hed
      have he_not_removed : ∀ a ∈ C₁ ++ C₂, e ∉ a.1.2 := by
        intro a ha
        exact (hpair_c_removed a ha).1.1 e hce
      have hcov_new : Covers (used ++ [e]) q t (C₁ ++ C₂) := by
        intro f
        by_cases hfe : f = e
        · subst f
          constructor
          · intro hleft
            exfalso
            rcases hleft with hleft | hleft
            · exact he_not_q hleft
            · rcases hleft with hleft | ⟨a, ha, hleft⟩
              · rw [ht_es] at hleft
                rcases List.mem_append.mp hleft with hleft | hleft
                · exact he_not_s hleft
                · exact he_not_d hleft
              · exact he_not_removed a ha hleft
          · intro hright
            rcases hright with ⟨_, hnot⟩ | ⟨hin, hnot⟩
            · exact False.elim (hnot (by simp))
            · exact False.elim (hnot heP)
        · have hleft :
              (f ∈ q.1.2 ∨ f ∈ s.1.2 ++ d.1.2 ∨
                ∃ a ∈ C₁ ++ C₂, f ∈ a.1.2) ↔
                (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨
                  ∃ a ∈ C, f ∈ a.1.2) := by
            simp [hd_es, hCeq, hc_es, hfe, or_assoc, or_left_comm, or_comm]
          rw [ht_es]
          exact hleft.trans ((hcov f).trans (by
            simp [hfe]))
      exact ⟨q, t, C₁ ++ C₂, hq_start, hq_end,
        ht_start.trans hs_start, ht_end.trans hd_end', hgood_new, hcov_new⟩
    have qsc_r_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  BackStep e z b → e ∉ used →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov hback heused
      rcases hback with ⟨p, r, hp_end, hr_start, hlink, hP_vs, hP_es⟩
      have hPstep :
          (e, (b, z)) ∈
            P.1.2.zip (P.1.1.zip P.1.1.tail) := by
        rw [hP_vs, hP_es]
        rw [step_decomp p r e b z hp_end hr_start]
        simp
      have heP : e ∈ P.1.2 := by
        rw [hP_es]
        simp
      have hmem := (hcov e).mpr (Or.inl ⟨heP, heused⟩)
      rcases hmem with heq | hes | ⟨c, hc, hce⟩
      · exact qsc_r_q_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov heused heP hPstep heq
      · exact qsc_r_s_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov heused heP hPstep hes
      · exact qsc_r_c_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov heused heP hPstep ⟨c, hc, hce⟩
    have qsc_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  H.toGraph.IsLink e z b → ResidualStep e z b →
                    e ∉ used →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov hlink hres heused
      change e ∉ P.1.2 ∨ BackStep e z b at hres
      rcases hres with hfree | hback
      · exact qsc_u_step used z q s C e b hused hq_start hq_end
          hs_start hs_end hgood hcov hfree hlink heused
      · exact qsc_r_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov hback heused
    have qsc_walk :
        ∀ (vs : List α) (es used : List β) (z : α)
          (q s : EdgePath H) (C : List (EdgePath H)),
          vs.length = es.length + 1 →
            vs.head? = some z →
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                (es.zip (vs.zip vs.tail)) →
                List.Forall
                  (fun step : β × (α × α) =>
                    ResidualStep step.1 step.2.1 step.2.2)
                  (es.zip (vs.zip vs.tail)) →
                  (used ++ es).Nodup →
                  q.1.1.head? = some x → q.1.1.getLast? = some x' →
                    s.1.1.head? = some x → s.1.1.getLast? = some z →
                      QSCGood q s C → Covers used q s C →
                        ∃ q' s' C',
                          q'.1.1.head? = some x ∧
                            q'.1.1.getLast? = some x' ∧
                              s'.1.1.head? = some x ∧
                                s'.1.1.getLast? = vs.getLast? ∧
                                  QSCGood q' s' C' ∧
                                    Covers (used ++ es) q' s' C' := by
      intro vs es
      induction es generalizing vs with
      | nil =>
          intro used z q s C hlen hhead hsteps hres hused
            hq_start hq_end hs_start hs_end hgood hcov
          cases vs with
          | nil => simp at hlen
          | cons v vs =>
              cases vs with
              | nil =>
                  have hvz : v = z := by simpa using hhead
                  refine ⟨q, s, C, hq_start, hq_end, hs_start, ?_,
                    hgood, ?_⟩
                  · simpa [hvz] using hs_end
                  · simpa using hcov
              | cons w vs => simp at hlen
      | cons e es ih =>
          intro used z q s C hlen hhead hsteps hres hused
            hq_start hq_end hs_start hs_end hgood hcov
          cases vs with
          | nil => simp at hlen
          | cons v vs =>
              cases vs with
              | nil => simp at hlen
              | cons w vs =>
                  have hlen' : (w :: vs).length = es.length + 1 := by
                    simpa using hlen
                  have hsteps' :
                      H.toGraph.IsLink e v w ∧
                        List.Forall
                          (fun step : β × (α × α) =>
                            H.toGraph.IsLink step.1 step.2.1 step.2.2)
                          (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.forall_cons] using hsteps
                  have hres' :
                      ResidualStep e v w ∧
                        List.Forall
                          (fun step : β × (α × α) =>
                            ResidualStep step.1 step.2.1 step.2.2)
                          (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.forall_cons] using hres
                  have hvz : v = z := by simpa using hhead
                  subst z
                  have heused : e ∉ used := by
                    exact right_not_left_of_nodup_append used (e :: es)
                      hused e (by simp)
                  have hused_tail : ((used ++ [e]) ++ es).Nodup := by
                    simpa [List.append_assoc] using hused
                  rcases qsc_step used v w q s C e
                      (nodup_left_of_append used (e :: es) hused)
                      hq_start hq_end hs_start hs_end hgood hcov
                      hsteps'.1 hres'.1 heused with
                    ⟨q₁, s₁, C₁, hq₁_start, hq₁_end, hs₁_start,
                      hs₁_end, hgood₁, hcov₁⟩
                  rcases ih (vs := w :: vs) (used := used ++ [e])
                      (z := w) q₁ s₁ C₁ hlen' rfl hsteps'.2 hres'.2
                      hused_tail hq₁_start hq₁_end hs₁_start hs₁_end
                      hgood₁ hcov₁ with
                    ⟨q₂, s₂, C₂, hq₂_start, hq₂_end, hs₂_start,
                      hs₂_end, hgood₂, hcov₂⟩
                  refine ⟨q₂, s₂, C₂, hq₂_start, hq₂_end,
                    hs₂_start, ?_, hgood₂, ?_⟩
                  · exact hs₂_end
                  · simpa [List.append_assoc] using hcov₂
    have hwalk := qsc_walk U.1.1 U.1.2 [] x P Z []
      U.2.1 hU_start U.2.2.2.2 hU_res'
      (by simpa using hU_nodup) hP_start hP_end rfl rfl
      qsc_base_good qsc_base_covers
    rcases hwalk with ⟨Q, S, C, hQ_start, hQ_end, hS_start,
      hS_end, hQSC, hQSC_covers⟩
    rcases hQSC with ⟨hQ_nodup, hS_nodup, hC_good, hQS,
      hC_cross, hC_pair, hQ_oriented, hS_oriented⟩
    refine ⟨Q, S, hQ_start, hQ_end, hS_start,
      hS_end.trans hU_end, ?_⟩
    change Disjoint (pathEdgeSet Q) (pathEdgeSet S)
    apply Finset.disjoint_left.mpr
    intro f hfQ hfS
    change f ∈ Q.1.2.toFinset at hfQ
    change f ∈ S.1.2.toFinset at hfS
    exact hQS.1 f (List.mem_toFinset.mp hfQ)
      (List.mem_toFinset.mp hfS)
  · let A : Set α := {z | z ∈ H.toGraph.vertexSet ∧ Reach z}
    let B : Set α := H.toGraph.vertexSet \ A
    have hxA : x ∈ A := by
      exact ⟨hx, hZ⟩
    have hx'B : x' ∈ B := by
      refine ⟨hx', ?_⟩
      intro hx'A
      exact hreach hx'A.2
    have hAB_disjoint : ∀ {z : α}, z ∈ A → z ∈ B → False := by
      intro z hzA hzB
      exact hzB.2 hzA
    have hpartP : ∀ z ∈ P.1.1, z ∈ A ∨ z ∈ B := by
      intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · exact Or.inr ⟨P.2.2.1 z hz, hzA⟩
    have no_P_back_occ :
        ∀ (e : β) (a b : α) (p q : EdgePath H),
          p.1.1.getLast? = some a →
            q.1.1.head? = some b →
              H.toGraph.IsLink e a b →
                P.1.1 = p.1.1 ++ b :: q.1.1.tail →
                  P.1.2 = p.1.2 ++ e :: q.1.2 →
                    a ∈ B → b ∈ A → False := by
      intro e a b p q hp hq hlink hvs hes ha hb
      change a ∈ H.toGraph.vertexSet ∧ a ∉ A at ha
      change b ∈ H.toGraph.vertexSet ∧ Reach b at hb
      have hback : BackStep e b a := by
        exact ⟨p, q, hp, hq, hlink, hvs, hes⟩
      have hresback : ResidualStep e b a := Or.inr hback
      have hareach : Reach a := reach_step hb.2 hlink.symm hresback
      exact ha.2 ⟨ha.1, hareach⟩
    have hstep_noBA :
        ∀ (e : β) (a b : α),
          (e, (a, b)) ∈
              P.1.2.zip (P.1.1.zip P.1.1.tail) →
            ¬(a ∈ B ∧ b ∈ A) := by
      intro e a b hmem hab
      rcases split_at_mem P.1.1 P.1.2 P.2.1 P.2.2.1
          P.2.2.2.1 P.2.2.2.2 e a b hmem with
        ⟨p, q, hp_start, hp_end, hq_start, hq_end, hlink, hvs, hes⟩
      exact no_P_back_occ e a b p q hp_end hq_start hlink hvs hes
        hab.1 hab.2
    have all_B :
        ∀ (v : α) (vs : List α) (es : List β),
          (v :: vs).length = es.length + 1 →
            B v →
              (∀ z ∈ v :: vs, z ∈ A ∨ z ∈ B) →
                (∀ e a b,
                  (e, (a, b)) ∈ es.zip ((v :: vs).zip (v :: vs).tail) →
                    ¬(a ∈ B ∧ b ∈ A)) →
                  ∀ z ∈ v :: vs, z ∈ B := by
      intro v vs es hlen hv hpart hno
      induction es generalizing v vs with
      | nil =>
          cases vs with
          | nil =>
              intro z hz
              have hz' : z = v := by simpa using hz
              subst z
              exact hv
          | cons w vs =>
              simp at hlen
      | cons e es ih =>
          cases vs with
          | nil =>
              simp at hlen
          | cons w vs =>
              have hlen' : (w :: vs).length = es.length + 1 := by
                simpa using hlen
              have hpart' : ∀ z ∈ w :: vs, z ∈ A ∨ z ∈ B := by
                intro z hz
                exact hpart z (List.mem_cons_of_mem v hz)
              have hno' :
                  ∀ e' a' b',
                    (e', (a', b')) ∈
                        es.zip ((w :: vs).zip (w :: vs).tail) →
                      ¬(a' ∈ B ∧ b' ∈ A) := by
                intro e' a' b' hm
                apply hno e' a' b'
                simpa only [List.tail_cons, List.zip_cons_cons,
                  List.mem_cons] using (Or.inr hm)
              have hw : B w := by
                rcases hpart w (by simp) with hwA | hwB
                · exfalso
                  have hheadmem :
                      (e, (v, w)) ∈
                        (e :: es).zip ((v :: w :: vs).zip
                          (v :: w :: vs).tail) := by
                    simp
                  exact (hno e v w hheadmem) ⟨hv, hwA⟩
                · exact hwB
              have hall := ih (v := w) (vs := vs) hlen' hw hpart' hno'
              intro z hz
              rcases List.mem_cons.mp hz with hz | hz
              · rw [hz]
                exact hv
              · exact hall z hz
    have zip_mem_vertices :
        ∀ (vs : List α) (es : List β) (e : β) (a b : α),
          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
            a ∈ vs ∧ b ∈ vs := by
      intro vs es
      induction es generalizing vs with
      | nil =>
          simp
      | cons f fs ih =>
          cases vs with
          | nil =>
              simp
          | cons v vs =>
              cases vs with
              | nil =>
                  simp
              | cons w vs =>
                  intro e a b hm
                  have hm' :
                      (e, (a, b)) = (f, (v, w)) ∨
                        (e, (a, b)) ∈ fs.zip ((w :: vs).zip (w :: vs).tail) := by
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.mem_cons] using hm
                  rcases hm' with hhead | htail
                  · have he : e = f := congrArg Prod.fst hhead
                    have hab : (a, b) = (v, w) := congrArg Prod.snd hhead
                    have ha : a = v := congrArg Prod.fst hab
                    have hb : b = w := congrArg Prod.snd hab
                    subst e
                    subst a
                    subst b
                    exact ⟨by simp, by simp⟩
                  · rcases ih (vs := w :: vs) e a b htail with ⟨ha, hb⟩
                    exact ⟨List.mem_cons_of_mem v ha,
                      List.mem_cons_of_mem v hb⟩
    have crossing_label :
        ∀ (s t : α) (vs : List α) (es : List β),
          vs.length = es.length + 1 →
            vs.head? = some s →
              vs.getLast? = some t →
                A s → B t →
                  (∀ z ∈ vs, z ∈ A ∨ z ∈ B) →
                    (∀ e a b,
                      (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
                        ¬(a ∈ B ∧ b ∈ A)) →
                      ∃ f, f ∈ es ∧
                        ∀ e a b,
                          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
                            a ∈ A → b ∈ B → e = f := by
      intro s t vs es hlen hstart hend hAs hBt hpart hno
      induction es generalizing s t vs with
      | nil =>
          cases vs with
          | nil => simp at hstart
          | cons v vs =>
              cases vs with
              | nil =>
                  have hvs : v = s := by simpa using hstart
                  have hvt : v = t := by simpa using hend
                  have hAv : A v := by rw [hvs]; exact hAs
                  have hBv : B v := by rw [hvt]; exact hBt
                  exact False.elim (hAB_disjoint hAv hBv)
              | cons w vs =>
                  simp at hlen
      | cons e es ih =>
          cases vs with
          | nil =>
              simp at hlen
          | cons v vs =>
              cases vs with
              | nil =>
                  simp at hlen
              | cons w vs =>
                  have hvs : v = s := by simpa using hstart
                  have hlast : (w :: vs).getLast? = some t := by
                    simpa using hend
                  have hlen' : (w :: vs).length = es.length + 1 := by
                    simpa using hlen
                  have hpart' : ∀ z ∈ w :: vs, z ∈ A ∨ z ∈ B := by
                    intro z hz
                    exact hpart z (List.mem_cons_of_mem v hz)
                  have hno' :
                      ∀ e' a' b',
                        (e', (a', b')) ∈
                            es.zip ((w :: vs).zip (w :: vs).tail) →
                          ¬(a' ∈ B ∧ b' ∈ A) := by
                    intro e' a' b' hm
                    apply hno e' a' b'
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.mem_cons] using (Or.inr hm)
                  rcases hpart w (by simp) with hwA | hwB
                  · rcases ih (s := w) (t := t) (vs := w :: vs)
                        hlen' rfl hlast hwA hBt hpart' hno' with
                      ⟨f, hf, hcross⟩
                    refine ⟨f, List.mem_cons_of_mem e hf, ?_⟩
                    intro e' a b hm ha hb
                    have hm' :
                        (e', (a, b)) = (e, (v, w)) ∨
                          (e', (a, b)) ∈
                            es.zip ((w :: vs).zip (w :: vs).tail) := by
                      simpa only [List.tail_cons, List.zip_cons_cons,
                        List.mem_cons] using hm
                    rcases hm' with hhead | htail
                    · have hab : (a, b) = (v, w) := congrArg Prod.snd hhead
                      have hbw : b = w := congrArg Prod.snd hab
                      have hbW : B w := by rw [← hbw]; exact hb
                      exact False.elim (hAB_disjoint hwA hbW)
                    · exact hcross e' a b htail ha hb
                  · refine ⟨e, by simp, ?_⟩
                    intro e' a b hm ha hb
                    have hm' :
                        (e', (a, b)) = (e, (v, w)) ∨
                          (e', (a, b)) ∈
                            es.zip ((w :: vs).zip (w :: vs).tail) := by
                      simpa only [List.tail_cons, List.zip_cons_cons,
                        List.mem_cons] using hm
                    rcases hm' with hhead | htail
                    · exact congrArg Prod.fst hhead
                    · rcases zip_mem_vertices (w :: vs) es e' a b htail with
                        ⟨ha_mem, hb_mem⟩
                      have hall := all_B w vs es hlen' hwB hpart' hno'
                      have haB : B a := hall a ha_mem
                      exact False.elim (hAB_disjoint ha haB)
    have crossing_witness :
        ∀ (s t : α) (vs : List α) (es : List β),
          vs.length = es.length + 1 →
            vs.head? = some s →
              vs.getLast? = some t →
                A s → B t →
                  (∀ z ∈ vs, z ∈ A ∨ z ∈ B) →
                    ∃ e a b,
                      (e, (a, b)) ∈ es.zip (vs.zip vs.tail) ∧
                        a ∈ A ∧ b ∈ B := by
      intro s t vs es hlen hstart hend hAs hBt hpart
      induction es generalizing s t vs with
      | nil =>
          cases vs with
          | nil => simp at hstart
          | cons v vs =>
              cases vs with
              | nil =>
                  have hvs : v = s := by simpa using hstart
                  have hvt : v = t := by simpa using hend
                  have hAv : A v := by rw [hvs]; exact hAs
                  have hBv : B v := by rw [hvt]; exact hBt
                  exact False.elim (hAB_disjoint hAv hBv)
              | cons w vs =>
                  simp at hlen
      | cons e es ih =>
          cases vs with
          | nil =>
              simp at hlen
          | cons v vs =>
              cases vs with
              | nil =>
                  simp at hlen
              | cons w vs =>
                  have hvs : v = s := by simpa using hstart
                  have hlast : (w :: vs).getLast? = some t := by
                    simpa using hend
                  have hlen' : (w :: vs).length = es.length + 1 := by
                    simpa using hlen
                  have hpart' : ∀ z ∈ w :: vs, z ∈ A ∨ z ∈ B := by
                    intro z hz
                    exact hpart z (List.mem_cons_of_mem v hz)
                  rcases hpart w (by simp) with hwA | hwB
                  · rcases ih (s := w) (t := t) (vs := w :: vs)
                        hlen' rfl hlast hwA hBt hpart' with
                      ⟨f, a, b, hmem, ha, hb⟩
                    refine ⟨f, a, b, ?_, ha, hb⟩
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.mem_cons] using (Or.inr hmem)
                  · have hvA : A v := by rw [hvs]; exact hAs
                    refine ⟨e, v, w, ?_, hvA, hwB⟩
                    simp
    have hcross_data := crossing_label x x' P.1.1 P.1.2 P.2.1
      hP_start hP_end hxA hx'B hpartP hstep_noBA
    rcases hcross_data with ⟨f, hf, hf_cross⟩
    have hcross_witness := crossing_witness x x' P.1.1 P.1.2 P.2.1
      hP_start hP_end hxA hx'B hpartP
    rcases hcross_witness with ⟨f₀, a₀, b₀, hmem₀, ha₀, hb₀⟩
    have hf₀_eq : f₀ = f := hf_cross f₀ a₀ b₀ hmem₀ ha₀ hb₀
    have hlink₀ : H.toGraph.IsLink f₀ a₀ b₀ :=
      forall_mem_of_mem
        (fun step : β × (α × α) =>
          H.toGraph.IsLink step.1 step.2.1 step.2.2)
        _ P.2.2.2.2 (f₀, (a₀, b₀)) hmem₀
    have hf_cut : f ∈ cutEdges H A B := by
      rw [← hf₀_eq]
      exact ⟨a₀, b₀, hlink₀, ha₀, hb₀⟩
    have hcut_subset : cutEdges H A B ⊆ ({f} : Set β) := by
      intro e he
      change ∃ a b, H.toGraph.IsLink e a b ∧ a ∈ A ∧ b ∈ B at he
      rcases he with ⟨a, b, hlink, ha, hb⟩
      by_cases heP : e ∈ P.1.2
      · rcases split_raw P.1.1 P.1.2 P.2.1 P.2.2.1
            P.2.2.2.1 P.2.2.2.2 e heP with
          ⟨c, d, p, q, hp_start, hp_end, hq_start, hq_end,
            hlink', hp_not, hvs, hes⟩
        have hor := Graph.IsLink.eq_and_eq_or_eq_and_eq hlink hlink'
        rcases hor with ⟨hac, hbd⟩ | ⟨had, hbc⟩
        · have hmem' : (e, (c, d)) ∈
              P.1.2.zip (P.1.1.zip P.1.1.tail) := by
            rw [hvs, hes]
            have hsteps := step_decomp p q e c d hp_end hq_start
            rw [hsteps]
            simp
          have heq : e = f := by
            apply hf_cross e c d hmem'
            · rw [← hac]
              exact ha
            · rw [← hbd]
              exact hb
          simp [heq]
        · have hfalse := no_P_back_occ e c d p q hp_end hq_start hlink'
            hvs hes (by rw [← hbc]; exact hb) (by rw [← had]; exact ha)
          exact False.elim hfalse
      · have hres : ResidualStep e a b := Or.inl heP
        have hreach_b : Reach b := reach_step
          (by exact ha.2) hlink hres
        exact False.elim (hb.2 ⟨hb.1, hreach_b⟩)
    have hcut_eq : cutEdges H A B = ({f} : Set β) := by
      apply Set.Subset.antisymm hcut_subset
      intro e he
      have hef : e = f := by
        simpa only [Set.mem_singleton_iff] using he
      rw [hef]
      exact hf_cut
    have hA_nonempty : A.Nonempty := ⟨x, hxA⟩
    have hB_nonempty : B.Nonempty := ⟨x', hx'B⟩
    have hAB_disjoint' : Disjoint A B := by
      refine Set.disjoint_left.2 ?_
      intro z hzA hzB
      exact hAB_disjoint hzA hzB
    have hAB_union : A ∪ B = H.toGraph.vertexSet := by
      apply Set.Subset.antisymm
      · intro z hz
        rcases hz with hzA | hzB
        · exact hzA.1
        · exact hzB.1
      · intro z hzV
        by_cases hzA : z ∈ A
        · exact Or.inl hzA
        · exact Or.inr ⟨hzV, hzA⟩
    exact False.elim (hno_cut f ⟨A, B, hA_nonempty, hB_nonempty,
      hAB_disjoint', hAB_union, hcut_eq⟩)

import Flow8.DevosSeed.LinkageSets
import Flow8.DevosSeed.SeriesCuts

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- The line graph of an edge selection, with each concrete edge as a
separate vertex. Edges outside the selection are isolated. -/
def lineOn (A : Finset E) : SimpleGraph E where
  Adj e f := e ≠ f ∧ e ∈ A ∧ f ∈ A ∧
    ∃ a b : Bool, G.vertex e a = G.vertex f b
  symm := ⟨fun _ _ ⟨hne,he,hf,a,b,hab⟩ => ⟨hne.symm,hf,he,b,a,hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem reachable_ends_of_edge {B : Finset E} {e : E} (he : e ∈ B) (a b : Bool) :
    (G.underlyingOn (↑B : Set E)).Reachable (G.vertex e a) (G.vertex e b) := by
  cases a <;> cases b
  · exact .refl _
  · exact G.reachable_step_of_mem B e he false
  · exact G.reachable_step_of_mem B e he true
  · exact .refl _

private theorem line_walk_reachable {A B : Finset E} {e f : E}
    (p : (G.lineOn A).Walk e f) (hp : ∀ w ∈ p.support, w ∈ B) (a b : Bool) :
    (G.underlyingOn (↑B : Set E)).Reachable (G.vertex e a) (G.vertex f b) := by
  induction p generalizing a with
  | @nil e =>
    exact G.reachable_ends_of_edge (hp e (by simp)) a b
  | @cons e f g h p ih =>
    obtain ⟨_,_,_,d,c,hEq⟩ := h
    have he : e ∈ B := hp e (by simp)
    have h₁ := G.reachable_ends_of_edge he a d
    have h₂ := ih (fun w hw => hp w (by simp [hw])) c
    exact h₁.trans (hEq.symm ▸ h₂)

private theorem line_support_mem {A : Finset E} {e f : E}
    (p : (G.lineOn A).Walk e f) (he : e ∈ A) :
    ∀ w ∈ p.support, w ∈ A := by
  induction p with
  | nil => simpa using he
  | cons h p ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact he
    · exact ih h.2.2.1 w hw

omit [DecidableEq V] [DecidableEq E] in
private theorem start_of_actual_edges_head {u v : V} (p : G.ActualWalk u v)
    {e : E} (he : p.edges.head? = some e) :
    ∃ b, G.vertex e b = u := by
  cases p with
  | nil => simp [Remaining.Data.Walk.edges] at he
  | cons f b t =>
    have hf : f = e := by simpa [Remaining.Data.Walk.edges] using he
    subst e
    exact ⟨b, rfl⟩

omit [DecidableEq V] [DecidableEq E] in
private theorem ends_eq_of_actual_edges_nil {u v : V} (p : G.ActualWalk u v)
    (h : p.edges = []) : u = v := by
  cases p with
  | nil => rfl
  | cons => simp [Remaining.Data.Walk.edges] at h

omit [DecidableEq V] [DecidableEq E] in
private theorem end_of_actual_edges_last {u v : V} (p : G.ActualWalk u v)
    {e : E} (he : p.edges.getLast? = some e) :
    ∃ b, G.vertex e b = v := by
  induction p with
  | nil => simp [Remaining.Data.Walk.edges] at he
  | cons f b t ih =>
    cases h : t.edges with
    | nil =>
      have hf : f = e := by simpa [Remaining.Data.Walk.edges,h] using he
      subst e
      exact ⟨!b, G.ends_eq_of_actual_edges_nil t h⟩
    | cons g l =>
      apply ih
      simpa [Remaining.Data.Walk.edges,h] using he

private theorem line_chain_of_actualEdges (A : Finset E) {u v : V}
    (p : G.ActualWalk u v) (hn : p.edges.Nodup) (hp : ∀ e ∈ p.edges, e ∈ A) :
    p.edges.IsChain (G.lineOn A).Adj := by
  induction p with
  | nil => simp [Remaining.Data.Walk.edges]
  | cons e b t ih =>
    simp only [Remaining.Data.Walk.edges, List.nodup_cons] at hn
    have ht : ∀ f ∈ t.edges, f ∈ A := fun _ h => hp _ (List.mem_cons.mpr (Or.inr h))
    have he : e ∈ A := hp _ (List.mem_cons.mpr (Or.inl rfl))
    have hchain := ih hn.2 ht
    cases h : t.edges with
    | nil => simp [Remaining.Data.Walk.edges,h]
    | cons f l =>
      have hstart : t.edges.head? = some f := by simp [h]
      obtain ⟨b',hb'⟩ := G.start_of_actual_edges_head t hstart
      have hF : f ∈ t.edges := by simp [h]
      have hnef : e ≠ f := fun heq => hn.1 (heq.symm ▸ hF)
      have heF : (G.lineOn A).Adj e f := ⟨hnef,he,ht f hF,!b,b',hb'.symm⟩
      simp only [Remaining.Data.Walk.edges,h,List.isChain_cons_cons]
      exact ⟨heF,by simpa [h] using hchain⟩

/-- Routes in the incidence multigraph having pairwise disjoint sets of
concrete edges. Multiple edges and loops keep their original identities. -/
structure EdgeLinkage (A : Finset E) (S T : Finset V) (k : ℕ) where
  source : Fin k → V
  target : Fin k → V
  path : (i : Fin k) → G.ActualWalk (source i) (target i)
  source_mem : ∀ i, source i ∈ S
  target_mem : ∀ i, target i ∈ T
  path_simple : ∀ i, (path i).vertices.Nodup
  path_nodup : ∀ i, (path i).edges.Nodup
  path_in : ∀ i e, e ∈ (path i).edges → e ∈ A
  disjoint : ∀ i j, i ≠ j → ∀ e, e ∈ (path i).edges → e ∉ (path j).edges

/-- Edge Menger for disjoint terminal sets in a finite incidence multigraph.
This is set-to-set vertex Menger on the line graph, with both maps between
abstract line walks and actual edge paths checked. -/
theorem edgeLinkage_or_small_separator [Fintype E]
    (A : Finset E) (S T : Finset V) (hST : Disjoint S T) (k : ℕ) :
    Nonempty (EdgeLinkage G A S T k) ∨ ∃ C : Finset E, C.card < k ∧
      ∀ u ∈ S, ∀ v ∈ T, ¬ (G.underlyingOn (↑(A \ C) : Set E)).Reachable u v := by
  classical
  let seed (W : Finset V) : Finset E := A.filter fun e => ∃ b : Bool, G.vertex e b ∈ W
  have hSeed (W : Finset V) (e : E) : e ∈ seed W ↔ e ∈ A ∧ ∃ b : Bool, G.vertex e b ∈ W := by
    simp [seed]
  rcases set_linkage_or_small_separator (G.lineOn A) (seed S) (seed T) k with hL | ⟨C,hC,hSep⟩
  · obtain ⟨L⟩ := hL
    have hw (i : Fin k) : ∃ u v, ∃ p : G.ActualWalk u v, u ∈ S ∧ v ∈ T ∧
        p.vertices.Nodup ∧ p.edges.Nodup ∧ ∀ e ∈ p.edges, e ∈ (L.path i).support := by
      obtain ⟨he,a,ha⟩ := (hSeed S _).mp (L.source_mem i)
      obtain ⟨_,b,hb⟩ := (hSeed T _).mp (L.target_mem i)
      let R := (L.path i).support.toFinset
      have hR := G.line_walk_reachable (L.path i) (B := R)
        (fun e he => List.mem_toFinset.mpr he) a b
      obtain ⟨p,hVp,hEp,hIn⟩ := G.exists_actual_path_of_reachable R hR
      exact ⟨_,_,p,ha,hb,hVp,hEp,fun e he => List.mem_toFinset.mp (hIn e he)⟩
    choose u v p hu hv hpv hpe hs using hw
    left
    refine ⟨⟨u,v,p,hu,hv,hpv,hpe,?_,?_⟩⟩
    · intro i e he
      exact G.line_support_mem (L.path i) ((hSeed S _).mp (L.source_mem i)).1 e (hs i e he)
    · intro i j hij e he he'
      exact L.disjoint i j hij e (hs i e he) (hs j e he')
  · right
    refine ⟨C,hC,?_⟩
    intro u hu v hv hR
    have hne : u ≠ v := fun h => Finset.disjoint_left.mp hST hu (h.symm ▸ hv)
    obtain ⟨p,_,hP,hIn⟩ := G.exists_actual_path_of_reachable (A \ C) hR
    have hNon : p.edges ≠ [] := fun h => hne (G.ends_eq_of_actual_edges_nil p h)
    have hA (e : E) (he : e ∈ p.edges) : e ∈ A := (Finset.mem_sdiff.mp (hIn e he)).1
    have hCh := G.line_chain_of_actualEdges A p hP hA
    let head := p.edges.head hNon
    let last := p.edges.getLast hNon
    have hHead : p.edges.head? = some head := List.head?_eq_some_head hNon
    have hLast : p.edges.getLast? = some last := List.getLast?_eq_some_getLast hNon
    have hHeadP : head ∈ p.edges := List.mem_of_getElem? (by
      simpa [List.head?_eq_getElem?] using hHead)
    have hLastP : last ∈ p.edges := List.getLast_mem hNon
    have hs : head ∈ seed S := by
      obtain ⟨a,ha⟩ := G.start_of_actual_edges_head p hHead
      exact (hSeed S _).mpr ⟨hA _ hHeadP, a, ha.symm ▸ hu⟩
    have ht : last ∈ seed T := by
      obtain ⟨b,hb⟩ := G.end_of_actual_edges_last p hLast
      exact (hSeed T _).mpr ⟨hA _ hLastP, b, hb.symm ▸ hv⟩
    let q : (G.lineOn A).Walk head last := Walk.ofSupport p.edges hNon hCh
    obtain ⟨e,he,heC⟩ := hSep head hs last ht q
    have hq : q.support = p.edges := Walk.support_ofSupport hNon hCh
    have heP : e ∈ p.edges := hq ▸ he
    exact (Finset.mem_sdiff.mp (hIn e heP)).2 heC

end Flow8.SignedGraph

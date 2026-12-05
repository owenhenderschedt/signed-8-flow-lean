import Flow8.Remaining
import Flow8.EvenSubgraph
import Flow8.RootedForest
import Mathlib.Algebra.Group.Nat.Even
import Flow8.TerminalPaths

namespace Flow8.SignedGraph

open SimpleGraph

variable {V E : Type*} (G : SignedGraph V E)

abbrev ActualWalk := Remaining.Data.Walk G.vertex

/-- Forget parallel-edge identities, preserving the unordered endpoints. -/
def unorderedEnds (e : E) : Sym2 V := s(G.vertex e false, G.vertex e true)

private theorem exists_lift_walk {u v : V} (w : G.underlying.Walk u v) :
    ∃ p : G.ActualWalk u v, p.edges.map G.unorderedEnds = w.edges := by
  induction w with
  | nil => exact ⟨.nil _, rfl⟩
  | @cons u v z adj w ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨_, e, b, hu, hv⟩ := adj
    let q : G.ActualWalk u z :=
      (Remaining.Data.Walk.cons e b (p.cast hv.symm rfl)).cast hu rfl
    refine ⟨q, ?_⟩
    have he : G.unorderedEnds e = s(u, v) := by
      cases b
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hu, hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hv, hu⟩)
    simp [q, Remaining.Data.Walk.edges, hp, he]

/-- Lift the terminal path pairing to an incidence multigraph with concrete,
not just unordered, edges. In particular the lifted routes are edge-disjoint,
even if there are parallel edges in the graph. -/
theorem exists_disjoint_actual_paths {P : Type*} (atVertex : P → V)
    (hG : G.underlying.Preconnected) (l : List P) (hl : Even l.length) :
    ∃ ps : List (PortWalk G.underlying atVertex), (ps.flatMap PortWalk.ports).Perm l ∧
      ∃ routes : (p : PortWalk G.underlying atVertex) →
        G.ActualWalk (atVertex p.first) (atVertex p.last),
        (∀ p ∈ ps, (routes p).edges.Nodup) ∧
        ps.Pairwise (fun p q => ∀ e ∈ (routes p).edges, e ∉ (routes q).edges) := by
  classical
  obtain ⟨ps, hports, hpath, hdisj⟩ := PortWalk.exists_edge_disjoint_paths (atVertex := atVertex) hG l hl
  let routes (p : PortWalk G.underlying atVertex) :
      G.ActualWalk (atVertex p.first) (atVertex p.last) := (G.exists_lift_walk p.walk).choose
  have hr (p : PortWalk G.underlying atVertex) :
      (routes p).edges.map G.unorderedEnds = p.walk.edges :=
    (G.exists_lift_walk p.walk).choose_spec
  refine ⟨ps, hports, routes, ?_, ?_⟩
  · intro p hp
    apply List.Nodup.of_map G.unorderedEnds
    rw [hr]
    exact (hpath p hp).isTrail.edges_nodup
  · refine hdisj.imp (fun {p q} hp e hep heq => ?_)
    apply Set.disjoint_left.mp hp
    · change G.unorderedEnds e ∈ p.walk.edges
      rw [← hr]
      exact List.mem_map_of_mem hep
    · change G.unorderedEnds e ∈ q.walk.edges
      rw [← hr]
      exact List.mem_map_of_mem heq

private def reverseWalk {u v : V} : G.ActualWalk u v → G.ActualWalk v u
  | .nil _ => .nil _
  | .cons e b t =>
    (reverseWalk t).append ((Remaining.Data.Walk.cons e (!b) (.nil _)).cast rfl (by simp))

private theorem edges_reverseWalk {u v : V} (w : G.ActualWalk u v) :
    (G.reverseWalk w).edges = w.edges.reverse := by
  induction w with
  | nil => rfl
  | cons e b t ih =>
    simp only [reverseWalk, Remaining.Data.Walk.edges_append, Remaining.Data.Walk.edges_cast,
      Remaining.Data.Walk.edges, List.reverse_cons]
    exact congrArg (fun es => es ++ [e]) ih

private theorem pairwise_mem_ne {α : Type*} {p : α → α → Prop} {l : List α}
    (h : l.Pairwise p) (hsymm : ∀ {a b}, p a b → p b a)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : p a b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with he | hat
    · subst a
      rcases List.mem_cons.mp hb with he | hbt
      · subst b
        exact (hne rfl).elim
      · exact h₁ b hbt
    · rcases List.mem_cons.mp hb with he | hbt
      · subst b
        exact hsymm (h₁ a hat)
      · exact ih h₂ hat hbt

/-- The concrete edge-disjoint routes certifying a terminal pairing. -/
def PairedRoutes {P : Type*} (atVertex : P → V) (swap : P → P) : Prop :=
  ∃ route : (a : P) → G.ActualWalk (atVertex a) (atVertex (swap a)),
    (∀ a, (route a).edges.Nodup) ∧
      ∀ a b, a ≠ b → swap a ≠ b → ∀ e ∈ (route a).edges, e ∉ (route b).edges

/-- Local pairings can be represented as fixed-point-free involutions
equipped with the concrete edge routes in each pair. -/
theorem exists_pairing_with_routes {P : Type*} [Fintype P] (atVertex : P → V)
    (hG : G.underlying.Preconnected) (hev : Even (Fintype.card P)) :
    ∃ swap : P → P, (∀ a, swap (swap a) = a) ∧ (∀ a, swap a ≠ a) ∧
      G.PairedRoutes atVertex swap := by
  classical
  let l : List P := Finset.univ.toList
  have hl : Even l.length := by simpa [l] using hev
  obtain ⟨ps, hperm, rs, hn, hd⟩ := G.exists_disjoint_actual_paths atVertex hG l hl
  have hports : (ps.flatMap PortWalk.ports).Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hcover (a : P) : a ∈ ps.flatMap PortWalk.ports := hperm.mem_iff.mpr (by simp [l])
  obtain ⟨swap, hinv, hswap, hne⟩ := PortWalk.exists_port_swap ps hports
  have hindex (a : P) :
      ∃ p : PortWalk G.underlying atVertex, p ∈ ps ∧ (p.first = a ∨ p.last = a) := by
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp (hcover a)
    exact ⟨p, hp, by simpa [PortWalk.ports, eq_comm] using ha⟩
  let p (a : P) := (hindex a).choose
  have hp (a : P) : p a ∈ ps ∧ ((p a).first = a ∨ (p a).last = a) := (hindex a).choose_spec
  let route (a : P) : G.ActualWalk (atVertex a) (atVertex (swap a)) :=
    if h : (p a).first = a then
      (rs (p a)).cast (congrArg atVertex h)
        (congrArg atVertex ((hswap _ (hp a).1).1.symm.trans (congrArg swap h)))
    else
      let h' := (hp a).2.resolve_left h
      (G.reverseWalk (rs (p a))).cast (congrArg atVertex h')
        (congrArg atVertex ((hswap _ (hp a).1).2.symm.trans (congrArg swap h')))
  have route_mem (a : P) (e : E) : e ∈ (route a).edges ↔ e ∈ (rs (p a)).edges := by
    dsimp only [route]
    split <;> simp [G.edges_reverseWalk]
  refine ⟨swap, hinv, fun a => (hne a).mp (hcover a), route, ?_, ?_⟩
  · intro a
    dsimp only [route]
    split <;> simp [G.edges_reverseWalk, hn _ (hp a).1]
  · intro a b hab hsb e ha hb
    have hne : p a ≠ p b := by
      intro he
      have ha' := (hp a).2
      have hb' := (hp b).2
      rw [← he] at hb'
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · exact hab (ha'.symm.trans hb')
      · exact hsb (ha' ▸ hb' ▸ (hswap _ (hp a).1).1)
      · exact hsb (ha' ▸ hb' ▸ (hswap _ (hp a).1).2)
      · exact hab (ha'.symm.trans hb')
    have hdisj := pairwise_mem_ne hd (by intro x y h e he he'; exact h e he' he)
      (hp a).1 (hp b).1 hne
    exact hdisj e ((route_mem a e).mp ha) ((route_mem b e).mp hb)

private theorem trail_subgraph_degree_parity [DecidableEq E] [DecidableEq V]
    {u v : V} (w : G.ActualWalk u v) (hw : w.edges.Nodup) (x : V) :
    (G.subgraphDegree w.edges.toFinset x) % 2 =
      ((if u = x then 1 else 0) + (if v = x then 1 else 0)) % 2 := by
  induction w with
  | nil =>
    simp only [Remaining.Data.Walk.edges, List.toFinset_nil, subgraphDegree,
      Finset.product_eq_sprod, Finset.empty_product, Finset.filter_empty, Finset.card_empty]
    split <;> decide
  | cons e b t ih =>
    simp only [Remaining.Data.Walk.edges, List.nodup_cons] at hw
    simp only [Remaining.Data.Walk.edges, List.toFinset_cons]
    have hd : Disjoint ({e} : Finset E) t.edges.toFinset := by
      simpa using hw.1
    rw [← Finset.singleton_union, G.subgraphDegree_union hd, G.subgraphDegree_singleton]
    have h := ih hw.2
    cases b <;> simp only [Bool.not_false, Bool.not_true] at h ⊢ <;> omega

private theorem closed_trail_even [DecidableEq E] [DecidableEq V] {v : V}
    (w : G.ActualWalk v v) (hw : w.edges.Nodup) (x : V) :
    Even (G.subgraphDegree w.edges.toFinset x) := by
  rw [Nat.even_iff, G.trail_subgraph_degree_parity w hw]
  split <;> decide

/-- Keep exactly the specified edges and their original incidences. -/
def restrictEdges (p : E → Prop) : SignedGraph V {e // p e} :=
  ⟨fun e => G.vertex e.val, fun e => G.outward e.val⟩

private def unrestrictWalk {p : E → Prop} {u v : V} :
    (G.restrictEdges p).ActualWalk u v → G.ActualWalk u v
  | .nil _ => .nil _
  | .cons e b t => .cons e.val b (unrestrictWalk t)

private theorem edges_unrestrictWalk {p : E → Prop} {u v : V}
    (w : (G.restrictEdges p).ActualWalk u v) :
    (G.unrestrictWalk w).edges = w.edges.map Subtype.val := by
  induction w with
  | nil => rfl
  | cons e b t ih => exact congrArg (fun l => e.val :: l) ih

theorem no_closed_trail_complement_of_no_even [DecidableEq V] {A : Finset E}
    (hmax : ∀ B : Finset E, B.Nonempty → Disjoint A B →
      ¬ ∀ v, Even (G.subgraphDegree B v)) :
    ∀ v (w : (G.restrictEdges fun e => e ∉ A).ActualWalk v v),
        w.edges.Nodup → w.edges = [] := by
  classical
  intro v w hnodup
  by_contra hne
  let w' := G.unrestrictWalk w
  have he : w'.edges = w.edges.map Subtype.val := G.edges_unrestrictWalk w
  have hnodup' : w'.edges.Nodup := by
    rw [he]
    exact hnodup.map Subtype.val_injective
  let B := w'.edges.toFinset
  have hB : B.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hz
    have hn := (List.toFinset_eq_empty_iff w'.edges).mp hz
    rw [he] at hn
    exact hne (List.map_eq_nil_iff.mp hn)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun e ha hb => ?_)
    change e ∈ w'.edges.toFinset at hb
    rw [List.mem_toFinset, he] at hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact i.property ha
  exact hmax B hB hdisj (G.closed_trail_even w' hnodup')

/-- The multigraph complement of the even edge set has no nonempty closed trail.
This expresses the forest condition on a multigraph, including loops and
two-edge cycles formed by parallel edges. -/
theorem exists_even_subgraph_no_closed_trail_complement [Fintype E] [DecidableEq V] :
    ∃ A : Finset E, (∀ v, Even (G.subgraphDegree A v)) ∧
      ∀ v (w : (G.restrictEdges fun e => e ∉ A).ActualWalk v v),
        w.edges.Nodup → w.edges = [] := by
  classical
  obtain ⟨A, hA, hmax⟩ := G.exists_even_subgraph_no_even_complement
  exact ⟨A, hA, G.no_closed_trail_complement_of_no_even hmax⟩

theorem no_cycle_complement_of_no_even [DecidableEq V] {A : Finset E}
    (hmax : ∀ B : Finset E, B.Nonempty → Disjoint A B →
      ¬ ∀ v, Even (G.subgraphDegree B v)) :
      ∀ v (c : (G.restrictEdges fun e => e ∉ A).underlying.Walk v v), ¬ c.IsCycle := by
  classical
  have hforest := G.no_closed_trail_complement_of_no_even hmax
  intro v c hc
  obtain ⟨w, hw⟩ := (G.restrictEdges fun e => e ∉ A).exists_lift_walk c
  have hnodup : w.edges.Nodup := by
    apply List.Nodup.of_map _
    rw [hw]
    exact hc.isTrail.edges_nodup
  rw [hforest v w hnodup, List.map_nil] at hw
  exact hc.not_nil (c.edges_eq_nil.mp hw.symm)

/-- The complement of the even edge set has acyclic underlying simple graph. -/
theorem exists_even_subgraph_acyclic_complement [Fintype E] [DecidableEq V] :
    ∃ A : Finset E, (∀ v, Even (G.subgraphDegree A v)) ∧
      ∀ v (c : (G.restrictEdges fun e => e ∉ A).underlying.Walk v v), ¬ c.IsCycle := by
  classical
  obtain ⟨A, hA, hmax⟩ := G.exists_even_subgraph_no_even_complement
  exact ⟨A, hA, G.no_cycle_complement_of_no_even hmax⟩

/-- The complement of a suitable even edge set admits the exact data needed by
rooted-forest propagation. Every remaining edge points to a strictly deeper
vertex, and each vertex has at most one incoming edge. -/
theorem exists_even_subgraph_rooted_complement [Fintype E] [DecidableEq V] :
    ∃ A : Finset E, (∀ v, Even (G.subgraphDegree A v)) ∧
      ∃ (depth : V → ℕ) (sourceEnd : E → Bool),
        (∀ e ∉ A, depth (G.vertex e (sourceEnd e)) < depth (G.vertex e (!(sourceEnd e)))) ∧
        Set.InjOn (fun e => G.vertex e (!(sourceEnd e))) {e | e ∉ A} := by
  classical
  obtain ⟨A, hA, hmax⟩ := G.exists_even_subgraph_no_even_complement
  obtain ⟨hloop, hsimple⟩ := G.loopless_simple_complement_of_no_even hmax
  obtain ⟨depth, parent, hparent⟩ :=
    exists_forest_depth_and_parent (G.no_cycle_complement_of_no_even hmax)
  let dir (e : E) : Bool :=
    if depth (G.vertex e false) < depth (G.vertex e true) then false else true
  have hdir (e : E) (he : e ∉ A) :
      parent (G.vertex e (!dir e)) = G.vertex e (dir e) ∧
        depth (G.vertex e (dir e)) < depth (G.vertex e (!dir e)) := by
    have ha : (G.restrictEdges fun e => e ∉ A).underlying.Adj
        (G.vertex e false) (G.vertex e true) :=
      ⟨hloop e he, ⟨e, he⟩, false, rfl, rfl⟩
    rcases hparent _ _ ha with ⟨hp, hh⟩ | ⟨hp, hh⟩
    · have hlt : depth (G.vertex e false) < depth (G.vertex e true) := by omega
      simpa [dir, hlt] using And.intro hp hlt
    · have hnot : ¬ depth (G.vertex e false) < depth (G.vertex e true) := by omega
      have hlt : depth (G.vertex e true) < depth (G.vertex e false) := by omega
      simpa [dir, hnot] using And.intro hp hlt
  refine ⟨A, hA, depth, dir, fun e he => (hdir e he).2, ?_⟩
  intro e he f hf htarget
  apply hsimple he hf
  change G.vertex e (!dir e) = G.vertex f (!dir f) at htarget
  have hsrc : G.vertex e (dir e) = G.vertex f (dir f) := by
    rw [← (hdir e he).1, htarget, (hdir f hf).1]
  apply Sym2.eq_iff.mpr
  cases h₁ : dir e <;> cases h₂ : dir f <;> simp only [h₁, h₂, Bool.not_false, Bool.not_true] at hsrc htarget
  · exact Or.inl ⟨hsrc, htarget⟩
  · exact Or.inr ⟨hsrc, htarget⟩
  · exact Or.inr ⟨htarget, hsrc⟩
  · exact Or.inl ⟨htarget, hsrc⟩

end Flow8.SignedGraph

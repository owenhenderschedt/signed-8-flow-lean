import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Nat.Find

namespace Flow8

open SimpleGraph

/-- A pair of terminal ports, with a walk between their attached vertices. Ports
can be distinct even when they attach to the same vertex. -/
structure PortWalk {V P : Type*} (G : SimpleGraph V) (atVertex : P → V) where
  first : P
  last : P
  walk : G.Walk (atVertex first) (atVertex last)

namespace PortWalk

variable {V P : Type*} {G : SimpleGraph V} {atVertex : P → V}

def ports (p : PortWalk G atVertex) : List P := [p.first, p.last]

def cost (ps : List (PortWalk G atVertex)) : ℕ := (ps.map fun p => p.walk.length).sum

private theorem split_edge {a b : V} (w : G.Walk a b) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ x y, ∃ p : G.Walk a x, ∃ q : G.Walk y b,
      s(x, y) = e ∧ w.length = p.length + 1 + q.length := by
  induction w with
  | nil => simp at he
  | @cons a v b h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨a, v, .nil, w, he.symm, by simp [Nat.add_comm]⟩
    · obtain ⟨x, y, p, q, hep, hlen⟩ := ih he
      exact ⟨x, y, .cons h p, q, hep, by simp only [Walk.length_cons]; omega⟩

private theorem splice (p q : PortWalk G atVertex)
    (h : ∃ e, e ∈ p.walk.edges ∧ e ∈ q.walk.edges) :
    ∃ r s : PortWalk G atVertex,
      (p.ports ++ q.ports).Perm (r.ports ++ s.ports) ∧
        r.walk.length + s.walk.length + 2 = p.walk.length + q.walk.length := by
  obtain ⟨e, hp, hq⟩ := h
  obtain ⟨u, v, p₁, p₂, hep, hlp⟩ := split_edge p.walk hp
  obtain ⟨u', v', q₁, q₂, heq, hlq⟩ := split_edge q.walk hq
  rcases Sym2.eq_iff.mp (hep.trans heq.symm) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · subst u'
    subst v'
    refine ⟨⟨p.first, q.first, p₁.append q₁.reverse⟩,
      ⟨p.last, q.last, p₂.reverse.append q₂⟩, ?_, ?_⟩
    · exact (List.Perm.swap q.first p.last [q.last]).cons p.first
    · simp only [Walk.length_append, Walk.length_reverse]
      omega
  · subst v'
    subst u'
    refine ⟨⟨p.first, q.last, p₁.append q₂⟩,
      ⟨p.last, q.first, p₂.reverse.append q₁.reverse⟩, ?_, ?_⟩
    · exact (List.perm_middle (a := q.last) (l₁ := [p.last, q.first])
        (l₂ := [])).cons p.first
    · simp only [Walk.length_append, Walk.length_reverse]
      omega

private theorem pairwise_of_perm_cons_cons {α : Type*} {r : α → α → Prop}
    (l : List α) (h : ∀ p q t, l.Perm (p :: q :: t) → r p q) :
    l.Pairwise r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hq
      exact h _ _ _ (List.perm_middle.cons _)
    · apply ih
      intro p q t hp
      exact h p q (a :: t) ((hp.cons a).trans
        (List.perm_middle (a := a) (l₁ := [p, q]) (l₂ := t)).symm)

private theorem exists_walks (hG : G.Preconnected) :
    ∀ l : List P, Even l.length → ∃ ps : List (PortWalk G atVertex), ps.flatMap ports = l
  | [], _ => ⟨[], rfl⟩
  | [_], h => by
      obtain ⟨n, hn⟩ := h
      simp only [List.length_cons, List.length_nil] at hn
      omega
  | a :: b :: t, h => by
      have ht : Even t.length := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      obtain ⟨ps, hps⟩ := exists_walks hG t ht
      obtain ⟨w⟩ := hG (atVertex a) (atVertex b)
      exact ⟨⟨a, b, w⟩ :: ps, by simp [ports, hps]⟩

private theorem exists_edge_disjoint_walks (hG : G.Preconnected) (l : List P) (hl : Even l.length) :
    ∃ ps : List (PortWalk G atVertex), (ps.flatMap ports).Perm l ∧
      ps.Pairwise (fun p q => Disjoint p.walk.edgeSet q.walk.edgeSet) := by
  classical
  have hcost : ∃ n : ℕ, ∃ ps : List (PortWalk G atVertex),
      (ps.flatMap ports).Perm l ∧ cost ps = n := by
    obtain ⟨ps, hps⟩ := exists_walks (atVertex := atVertex) hG l hl
    exact ⟨cost ps, ps, hps ▸ List.Perm.refl _, rfl⟩
  obtain ⟨ps, hps, hmin⟩ := Nat.find_spec hcost
  have hopt (qs : List (PortWalk G atVertex)) (hq : (qs.flatMap ports).Perm l) :
      cost ps ≤ cost qs :=
    hmin.symm ▸ Nat.find_min' hcost ⟨qs, hq, rfl⟩
  refine ⟨ps, hps, pairwise_of_perm_cons_cons ps ?_⟩
  intro p q t hperm
  apply Set.disjoint_left.mpr
  intro e hp hq
  obtain ⟨r, s, hrs, hlen⟩ := splice p q ⟨e, hp, hq⟩
  have hflat : ((p :: q :: t).flatMap ports).Perm ((r :: s :: t).flatMap ports) := by
    simpa only [List.flatMap_cons, List.append_assoc] using hrs.append_right (t.flatMap ports)
  have hnew : ((r :: s :: t).flatMap ports).Perm l :=
    hflat.symm.trans ((hperm.flatMap_right ports).symm.trans hps)
  have hle := hopt _ hnew
  have hcosteq : cost ps = cost (p :: q :: t) := (hperm.map _).sum_eq
  rw [hcosteq] at hle
  simp only [cost, List.map_cons, List.sum_cons] at hle
  omega

/-- Any even list of terminal ports in a connected graph can be partitioned
into pairs and connected by pairwise edge-disjoint paths. The walk between
two ports at the same vertex is allowed to have length zero. -/
theorem exists_edge_disjoint_paths (hG : G.Preconnected) (l : List P) (hl : Even l.length) :
    ∃ ps : List (PortWalk G atVertex), (ps.flatMap ports).Perm l ∧
      (∀ p ∈ ps, p.walk.IsPath) ∧
      ps.Pairwise (fun p q => Disjoint p.walk.edgeSet q.walk.edgeSet) := by
  classical
  obtain ⟨ws, hports, hdisj⟩ := exists_edge_disjoint_walks (atVertex := atVertex) hG l hl
  let shrink (p : PortWalk G atVertex) : PortWalk G atVertex :=
    ⟨p.first, p.last, p.walk.toPath⟩
  have hshrink : (ws.map shrink).flatMap ports = ws.flatMap ports := by
    clear hports hdisj
    induction ws with
    | nil => rfl
    | cons p ps ih =>
      change [p.first, p.last] ++ (ps.map shrink).flatMap ports =
        [p.first, p.last] ++ ps.flatMap ports
      rw [ih]
  refine ⟨ws.map shrink, hshrink ▸ hports, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
    exact w.walk.toPath.property
  · apply List.pairwise_map.mpr
    refine hdisj.imp (fun {p q} hpq => ?_)
    exact hpq.mono p.walk.edges_toPath_subset_edges q.walk.edges_toPath_subset_edges

/-- Reading a disjoint list of pairs as an involution on its ports, fixing
any letters outside the list. In particular it is fixed-point-free when the
ports form the entire type. -/
theorem exists_port_swap (ps : List (PortWalk G atVertex)) (hn : (ps.flatMap ports).Nodup) :
    ∃ swap : P → P, (∀ a, swap (swap a) = a) ∧
      (∀ p ∈ ps, swap p.first = p.last ∧ swap p.last = p.first) ∧
        ∀ a, a ∈ ps.flatMap ports ↔ swap a ≠ a := by
  classical
  induction ps with
  | nil => exact ⟨id, fun _ => rfl, by simp, by simp⟩
  | cons p ps ih =>
    let a := p.first
    let b := p.last
    change (a :: b :: ps.flatMap ports).Nodup at hn
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hab, ha⟩, hb, hn⟩ := hn
    obtain ⟨f, hf, hp, hm⟩ := ih hn
    have hfa : f a = a := by
      by_contra h
      exact ha ((hm _).mpr h)
    have hfb : f b = b := by
      by_contra h
      exact hb ((hm _).mpr h)
    have hne (x : P) (hxa : x ≠ a) (hxb : x ≠ b) : f x ≠ a ∧ f x ≠ b := by
      constructor
      · intro he
        exact hxa ((hf x).symm.trans ((congrArg f he).trans hfa))
      · intro he
        exact hxb ((hf x).symm.trans ((congrArg f he).trans hfb))
    let g (x : P) := if x = a then b else if x = b then a else f x
    have hga : g a = b := if_pos rfl
    have hgb : g b = a := by simp [g, Ne.symm hab]
    have hgo (x : P) (hx : x ≠ a) (hy : x ≠ b) : g x = f x := by simp [g, hx, hy]
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x = a
      · rw [hx, hga, hgb]
      by_cases hy : x = b
      · rw [hy, hgb, hga]
      obtain ⟨hxa, hxb⟩ := hne x hx hy
      rw [hgo x hx hy, hgo (f x) hxa hxb, hf]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hga, hgb⟩
      have hfirst : q.first ∈ ps.flatMap ports := by
        exact List.mem_flatMap.mpr ⟨q, hq, by simp [ports]⟩
      have hlast : q.last ∈ ps.flatMap ports := by
        exact List.mem_flatMap.mpr ⟨q, hq, by simp [ports]⟩
      have avoid (x : P) (hx : x ∈ ps.flatMap ports) : g x = f x :=
        hgo x (fun he => ha (he ▸ hx)) (fun he => hb (he ▸ hx))
      rw [avoid _ hfirst, avoid _ hlast]
      exact hp q hq
    · intro x
      change x ∈ a :: b :: ps.flatMap ports ↔ g x ≠ x
      by_cases hx : x = a
      · rw [hx, hga]
        simp [Ne.symm hab]
      by_cases hy : x = b
      · rw [hy, hgb]
        simp [hab]
      rw [hgo x hx hy]
      simpa [hx, hy] using hm x

end PortWalk
end Flow8

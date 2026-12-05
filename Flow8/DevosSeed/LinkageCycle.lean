import Flow8.DevosSeed.LinkageMenger
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! The two-path and two-terminal circuit consequences of finite vertex
Menger. They are stated in terms of walks avoiding a deleted vertex, so
the statements do not depend on a specific graph deletion interface. -/

namespace Flow8.DevosSeed.Linkage

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Every pair of vertices is connected without any given third vertex. -/
def AvoidsOne : Prop :=
  ∀ c u v : V, u ≠ c → v ≠ c → ∃ p : G.Walk u v, c ∉ p.support

/-- This formulation also distinguishes the degenerate one- and two-vertex
graphs, for which the avoidance condition alone can be vacuous. -/
structure TwoConnected : Prop where
  connected : G.Preconnected
  avoidsOne : AvoidsOne G
  third : ∀ u v : V, u ≠ v → ∃ z, z ≠ u ∧ z ≠ v

private theorem support_tail_not_mem_start {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : u ∉ p.support.tail := by
  have hn := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hn
  exact hn.1

private theorem length_gt_one_of_not_adj {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v)
    (p : G.Walk u v) : 1 < p.length := by
  by_contra h
  have h' : p.length = 0 ∨ p.length = 1 := by omega
  rcases h' with h' | h'
  · exact hne (Walk.eq_of_length_eq_zero h')
  · exact hna (Walk.adj_of_length_eq_one h')

/-- Two internally disjoint nontrivial paths form a cycle through their
common endpoints. At least one must have length greater than one. -/
theorem cycle_of_two_paths {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ x, x ∈ p.support → x ∈ q.support → x = u ∨ x = v)
    (hl : 1 < p.length ∨ 1 < q.length) :
    (p.append q.reverse).IsCycle ∧ v ∈ (p.append q.reverse).support := by
  have hd' : p.support.tail.Disjoint q.reverse.support.tail := by
    intro x hx hy
    have hx' := List.mem_of_mem_tail hx
    have hy' : x ∈ q.support := by simpa using List.mem_of_mem_tail hy
    rcases hd x hx' hy' with rfl | rfl
    · exact support_tail_not_mem_start G hp hx
    · exact support_tail_not_mem_start G hq.reverse hy
  refine ⟨hp.isCycle_append hq.reverse hd' (by simpa using hl), ?_⟩
  exact (Walk.mem_support_append_iff p q.reverse).mpr (Or.inl p.end_mem_support)

/-- The two-connected, nonadjacent case of the disjoint path theorem. -/
theorem exists_two_internal_disjoint_paths [Fintype V]
    (hG : TwoConnected G) {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v) :
    ∃ p q : G.Walk u v, p.IsPath ∧ q.IsPath ∧
      ∀ x, x ∈ p.support → x ∈ q.support → x = u ∨ x = v := by
  classical
  obtain ⟨n, ⟨C, hC, huC, hvC, hHit, _⟩, P, hP, hDisj, _⟩ :=
    MetaMathlibExt.menger_vertex G u v hne hna
  have hn : 2 ≤ n := by
    by_contra h
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with hn' | hn'
    · have hC0 : C = ∅ := Finset.card_eq_zero.mp (hC.trans hn')
      obtain ⟨p⟩ := hG.connected u v
      obtain ⟨x, _, hx⟩ := hHit p
      simpa [hC0] using hx
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hC.trans hn')
      have huc : u ≠ c := by simpa [hc] using huC
      have hvc : v ≠ c := by simpa [hc] using hvC
      obtain ⟨p, hp⟩ := hG.avoidsOne c u v huc hvc
      obtain ⟨x, hx, hxC⟩ := hHit p
      have he : x = c := by simpa [hc] using hxC
      exact hp (he ▸ hx)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    exact Nat.zero_ne_one (congrArg Fin.val he)
  exact ⟨P i, P j, Walk.IsPath.mk' (hP i), Walk.IsPath.mk' (hP j), hDisj i j hij⟩

/-- An edge of a two-connected graph lies on a cycle through both its
ends, with a third vertex ensuring there is an alternate route. -/
theorem exists_cycle_through_adjacent (hG : TwoConnected G) {u v : V} (ha : G.Adj u v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ v ∈ c.support := by
  classical
  obtain ⟨z, hzu, hzv⟩ := hG.third u v ha.ne
  obtain ⟨p, hp⟩ := hG.avoidsOne v u z ha.ne hzv
  obtain ⟨q, hq⟩ := hG.avoidsOne u z v hzu ha.ne.symm
  let r := p.append q
  let s := r.toPath
  have hn : s(u, v) ∉ s.val.edges := by
    intro h
    have hr := r.edges_toPath_subset_edges h
    rw [Walk.edges_append, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hp (p.snd_mem_support_of_mem_edges hr)
    · exact hq (q.fst_mem_support_of_mem_edges hr)
  have hr : s(u, v) ∉ s.val.reverse.edges := by simpa using hn
  exact ⟨Walk.cons ha s.val.reverse,
    SimpleGraph.Path.cons_isCycle (⟨s.val.reverse, s.property.reverse⟩ : G.Path v u) ha hr,
    by simp⟩

/-- Any two distinct vertices of a finite two-connected graph share a cycle. -/
theorem exists_cycle_through_two [Fintype V] (hG : TwoConnected G) {u v : V}
    (hne : u ≠ v) : ∃ c : G.Walk u u, c.IsCycle ∧ v ∈ c.support := by
  by_cases ha : G.Adj u v
  · exact exists_cycle_through_adjacent G hG ha
  · obtain ⟨p, q, hp, hq, hd⟩ := exists_two_internal_disjoint_paths G hG hne ha
    exact ⟨p.append q.reverse, cycle_of_two_paths G hp hq hd
      (Or.inl (length_gt_one_of_not_adj G hne ha p))⟩

end Flow8.DevosSeed.Linkage

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Flow8

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem no_cycles_path_unique
    (h : ∀ v (w : G.Walk v v), ¬w.IsCycle)
    {r v : V} (p q : G.Path r v) : p.val = q.val := by
  by_contra he
  obtain ⟨s, t, a, b, _, _, hc⟩ := p.property.exists_isCycle_of_ne q.property he
  exact h s (a.append b.reverse) hc

private theorem paths_edge_order
    (h : ∀ v (w : G.Walk v v), ¬w.IsCycle)
    {r s u v : V} (hrs : r = s) (p : G.Path r u) (q : G.Path s v) (ha : G.Adj u v) :
    ((q.val.penultimate = u) ∧ q.val.length = p.val.length + 1) ∨
      ((p.val.penultimate = v) ∧ p.val.length = q.val.length + 1) := by
  classical
  subst s
  by_cases hv : v ∈ p.val.support
  · right
    obtain ⟨p₀, p₁, hp₀, _, happend⟩ := p.property.mem_support_iff_exists_append.mp hv
    have heq : p₀ = q.val := no_cycles_path_unique h ⟨p₀, hp₀⟩ q
    have hu : u ∉ q.val.support := by
      rw [← heq]
      intro hm
      have hp : (p₀.append p₁).IsPath := happend ▸ p.property
      exact hp.ne_of_mem_support_of_append ha.ne hm p₁.end_mem_support rfl
    have he := no_cycles_path_unique h p
      ⟨q.val.concat ha.symm, q.property.concat hu ha.symm⟩
    change p.val = q.val.concat ha.symm at he
    simp [he, Walk.penultimate_concat]
  · left
    have he := no_cycles_path_unique h q
      ⟨p.val.concat ha, p.property.concat hv ha⟩
    change q.val = p.val.concat ha at he
    simp [he, Walk.penultimate_concat]

/-- Every edge of a forest joins a vertex to its parent. Depth strictly
increases from parent to child, so two different incoming edges at a vertex
would require two different parents. The roots can be chosen independently
in the connected components. -/
theorem exists_forest_depth_and_parent
    (hG : ∀ v (w : G.Walk v v), ¬w.IsCycle) :
    ∃ (depth : V → ℕ) (parent : V → V), ∀ u v, G.Adj u v →
      (parent v = u ∧ depth v = depth u + 1) ∨
        (parent u = v ∧ depth u = depth v + 1) := by
  classical
  let root (v : V) : V := (G.connectedComponentMk v).out
  have hreachable (v : V) : G.Reachable (root v) v :=
    ConnectedComponent.exact (Quot.out_eq _)
  let path (v : V) : G.Path (root v) v := (hreachable v).some.toPath
  refine ⟨fun v => (path v).val.length, fun v => (path v).val.penultimate, ?_⟩
  intro u v ha
  have hr : root u = root v :=
    congrArg Quot.out (ConnectedComponent.sound ha.reachable)
  exact paths_edge_order hG hr (path u) (path v) ha

end Flow8

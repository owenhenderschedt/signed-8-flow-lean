import Flow8.DevosSeed.StructureRemovable
import Flow8.DevosSeed.LinkageSeparator

namespace Flow8.DevosSeed.Linkage

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A finite two-connected graph has a path between two prescribed
endpoints through any prescribed third vertex. -/
theorem path_through_vertex (hG : TwoConnected G) {a b : V} (hab : a ≠ b) (x : V) :
    ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support := by
  classical
  by_cases hx₁ : x = a
  · obtain ⟨p, hp⟩ := (hG.connected a b).exists_isPath
    exact ⟨p, hp, hx₁.symm ▸ p.start_mem_support⟩
  by_cases hx₂ : x = b
  · obtain ⟨p, hp⟩ := (hG.connected a b).exists_isPath
    exact ⟨p, hp, hx₂.symm ▸ p.end_mem_support⟩
  let T : Finset V := {a, b}
  have hT : x ∉ T := by simp [T, hx₁, hx₂]
  rcases fan_or_small_separator G x T hT 2 with hF | ⟨S, hScard, hS⟩
  · obtain ⟨F⟩ := hF
    have hNe : F.terminal 0 ≠ F.terminal 1 := by
      intro hEq
      have he := F.disjoint 0 1 (by decide) (F.terminal 0)
        (F.path 0).end_mem_support (hEq.symm ▸ (F.path 1).end_mem_support)
      exact hT (he ▸ F.terminal_mem 0)
    have mk_path (i j : Fin 2) (hij : i ≠ j) (hi : F.terminal i = a) (hj : F.terminal j = b) :
        ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support := by
      let p := (F.path i).copy rfl hi
      let q := (F.path j).copy rfl hj
      have hp : p.IsPath := Walk.IsPath.mk' (by simpa [p] using (F.isPath i).support_nodup)
      have hq : q.IsPath := Walk.IsPath.mk' (by simpa [q] using (F.isPath j).support_nodup)
      have hd (v : V) (hvp : v ∈ p.reverse.support) (hvq : v ∈ q.support) : v = x := by
        apply F.disjoint i j hij v
        · simpa [p] using hvp
        · simpa [q] using hvq
      exact ⟨p.reverse.append q, path_append_of_common_endpoint G hp.reverse hq hd,
        (Walk.mem_support_append_iff p.reverse q).mpr (Or.inr q.start_mem_support)⟩
    have h0 : F.terminal 0 = a ∨ F.terminal 0 = b := by simpa [T] using F.terminal_mem 0
    have h1 : F.terminal 1 = a ∨ F.terminal 1 = b := by simpa [T] using F.terminal_mem 1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hNe (h0.trans h1.symm)).elim
    · exact mk_path 0 1 (by decide) h0 h1
    · exact mk_path 1 0 (by decide) h1 h0
    · exact (hNe (h0.trans h1.symm)).elim
  · have hlo := sep_card_two_le G hG (by simp [T]) (by simp [T]) hab hS
    omega

end Flow8.DevosSeed.Linkage

namespace Flow8.SignedGraph

open SimpleGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- The two-connected-block case of DeVos Claim 4. Any two prescribed
vertices of a balanced subcubic shore with at most three exits are
joined by a concrete path through a degree-two vertex. -/
theorem balanced_shrubbery_path_through_degreeTwo (A : Finset E) (X : Finset V)
    (hShrub : G.ShrubberyOn A) (hSize : 2 ≤ X.card)
    (hCut : (G.boundaryOn A X).card ≤ 3)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected
      ((G.underlyingOn (↑(G.edgesInside A X) : Set E)).induce (↑X : Set V)))
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) (hBal : G.BalancedOn (G.edgesInside A X))
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ p : G.ActualWalk a b, p.vertices.Nodup ∧ p.edges.Nodup ∧
      (∀ e ∈ p.edges, e ∈ G.edgesInside A X) ∧
      (∀ v ∈ p.vertices, v ∈ X) ∧
      ∃ v ∈ p.vertices, G.subgraphDegree A v = 2 := by
  classical
  let B := G.edgesInside A X
  let H := G.underlyingOn (↑B : Set E)
  let K := H.induce (↑X : Set V)
  let u : ↥(↑X : Set V) := ⟨a, ha⟩
  let w : ↥(↑X : Set V) := ⟨b, hb⟩
  letI : Nonempty ↥(↑X : Set V) := ⟨u⟩
  have hConn : G.ConnectedOn B X := ⟨hTwo.connected⟩
  have hCount := G.balanced_shrubbery_shore_cut_plus_degreeTwo A X hShrub hConn hSize hMin hBal
  have hn : 0 < (X.filter fun v => G.subgraphDegree A v = 2).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hn
  have ⟨hvX, hvD⟩ := Finset.mem_filter.mp hv
  let z : ↥(↑X : Set V) := ⟨v, hvX⟩
  have hne : u ≠ w := fun h => hab (congrArg Subtype.val h)
  obtain ⟨p, hp, hz⟩ := Flow8.DevosSeed.Linkage.path_through_vertex K hTwo hne z
  let emb : K →g H := { toFun := Subtype.val, map_rel' := id }
  let r := p.map emb
  have hr : r.IsPath := hp.map Subtype.val_injective
  obtain ⟨q, hqV, hqE, hqB⟩ := G.exists_lift_supported_walk B r
  refine ⟨q, hqV ▸ hr.support_nodup, ?_, hqB, ?_, v, ?_, hvD⟩
  · apply List.Nodup.of_map G.unorderedEnds
    rw [hqE]
    exact hr.isTrail.edges_nodup
  · intro t ht
    rw [hqV, Walk.support_map] at ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact j.property
  · rw [hqV, Walk.support_map]
    exact List.mem_map_of_mem hz

end Flow8.SignedGraph

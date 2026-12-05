import Flow8.DevosSeed.LinkageFan
import Mathlib.Data.Fintype.Pigeonhole

namespace Flow8.DevosSeed.Linkage

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- A path may be appended to another path if their only common
vertex is the joining endpoint. -/
theorem path_append_of_common_endpoint {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ v, v ∈ p.support → v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  have h := hp.support_nodup
  rw [← p.dropLast_support_concat, List.nodup_append'] at h
  apply Walk.IsPath.mk'
  rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append']
  refine ⟨h.1, hq.support_nodup, ?_⟩
  intro v hv hqv
  have hpv : v ∈ p.support := by
    rw [← p.dropLast_support_concat]
    exact List.mem_append_left _ hv
  have he := hd v hpv hqv
  exact h.2.2 hv (by simp [he])

/-- Decompose a cycle through a second vertex into its two arcs. -/
theorem cycle_arcs {x y : V} (hne : x ≠ y)
    (c : G.Walk x x) (hc : c.IsCycle) (hy : y ∈ c.support) :
    ∃ p q : G.Walk x y, p.IsPath ∧ q.IsPath ∧
      (∀ v, v ∈ p.support → v ∈ q.support → v = x ∨ v = y) ∧
      ∀ v, v ∈ c.support ↔ v ∈ p.support ∨ v ∈ q.support := by
  classical
  let p := c.takeUntil y hy
  let r := c.dropUntil y hy
  have happ : p.append r = c := c.take_spec hy
  have hs := hc.support_nodup
  rw [← happ, Walk.tail_support_append, List.nodup_append'] at hs
  have hyt : y ∈ p.support.tail := Walk.end_mem_tail_support_of_ne hne p
  have hxt : x ∈ r.support.tail := Walk.end_mem_tail_support_of_ne hne.symm r
  have hp : p.IsPath := Walk.IsPath.mk' (by
    rw [← p.cons_tail_support, List.nodup_cons]
    exact ⟨fun h => hs.2.2 h hxt, hs.1⟩)
  have hr : r.IsPath := Walk.IsPath.mk' (by
    rw [← r.cons_tail_support, List.nodup_cons]
    exact ⟨fun h => hs.2.2 hyt h, hs.2.1⟩)
  refine ⟨p, r.reverse, hp, hr.reverse, ?_, ?_⟩
  · intro v h₁ h₂
    have h₂' : v ∈ r.support := by simpa using h₂
    rw [← p.cons_tail_support, List.mem_cons] at h₁
    rw [← r.cons_tail_support, List.mem_cons] at h₂'
    rcases h₁ with h₁ | h₁
    · exact Or.inl h₁
    · rcases h₂' with h₂' | h₂'
      · exact Or.inr h₂'
      · exact (hs.2.2 h₁ h₂').elim
  · intro v
    rw [← happ, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]

def CommonCycle (x y z : V) : Prop :=
  ∃ c : G.Walk y y, c.IsCycle ∧ x ∈ c.support ∧ z ∈ c.support

private theorem use_two_fan_ends_ordered {x y z : V} {p q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ v, v ∈ p.support → v ∈ q.support → v = y ∨ v = z)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ v ∈ p.support ∨ v ∈ q.support)
    (hx : x ∉ S)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    {f : G.Walk x (p.getVert i)} {g : G.Walk x (p.getVert j)}
    (hf : f.IsPath) (hg : g.IsPath)
    (hfhit : ∀ v, v ∈ f.support → v ∈ S → v = p.getVert i)
    (hghit : ∀ v, v ∈ g.support → v ∈ S → v = p.getVert j)
    (hfg : ∀ v, v ∈ f.support → v ∈ g.support → v = x) :
    CommonCycle G x y z := by
  let a := p.getVert i
  let b := p.getVert j
  let p₀ := p.take i
  let p₂ := p.drop j
  let m := f.reverse.append g
  have hp₀ (v : V) (hv : v ∈ p₀.support) : v ∈ p.support := by
    rw [Walk.support_take] at hv
    exact List.mem_of_mem_take hv
  have hp₂ (v : V) (hv : v ∈ p₂.support) : v ∈ p.support := by
    rw [Walk.drop_support_eq_support_drop_min] at hv
    exact List.mem_of_mem_drop hv
  have hab : p₀.support.Disjoint p₂.support := by
    rw [Walk.support_take, Walk.drop_support_eq_support_drop_min, min_eq_left hj]
    have hnd : ((p.support.take j) ++ (p.support.drop j)).Nodup := by
      rw [List.take_append_drop]
      exact hp.support_nodup
    have hdd := (List.nodup_append'.mp hnd).2.2
    intro v hv hy
    exact hdd (List.take_subset_take_left _ (by omega) hv) hy
  have hmPath : m.IsPath := by
    apply path_append_of_common_endpoint G hf.reverse hg
    intro v hv hy
    exact hfg v (by simpa using hv) hy
  have hm_support : ∀ v, v ∈ m.support → v ∈ S → v = a ∨ v = b := by
    intro v hv hvS
    rcases (Walk.mem_support_append_iff f.reverse g).mp hv with h | h
    · exact Or.inl (hfhit v (by simpa using h) hvS)
    · exact Or.inr (hghit v h hvS)
  let first := p₀.append m
  have hfirst : first.IsPath := by
    apply path_append_of_common_endpoint G (hp.take i) hmPath
    intro v hv hw
    rcases hm_support v hw ((hS v).mpr (Or.inl (hp₀ v hv))) with h | h
    · exact h
    · have hb : b ∈ p₀.support := h ▸ hv
      exact (hab hb p₂.start_mem_support).elim
  let whole := first.append p₂
  have hwhole : whole.IsPath := by
    apply path_append_of_common_endpoint G hfirst (hp.drop j)
    intro v hv hw
    rcases (Walk.mem_support_append_iff p₀ m).mp hv with h | h
    · exact (hab h hw).elim
    · rcases hm_support v h ((hS v).mpr (Or.inl (hp₂ v hw))) with he | he
      · have ha : a ∈ p₂.support := he ▸ hw
        exact (hab p₀.end_mem_support ha).elim
      · exact he
  have hOther : ∀ v, v ∈ whole.support → v ∈ q.support → v = y ∨ v = z := by
    intro v hv hqv
    apply hd v _ hqv
    rcases (Walk.mem_support_append_iff first p₂).mp hv with hf' | ht
    · rcases (Walk.mem_support_append_iff p₀ m).mp hf' with hh | hz
      · exact hp₀ v hh
      · rcases hm_support v hz ((hS v).mpr (Or.inr hqv)) with he | he
        · exact he.symm ▸ hp₀ _ p₀.end_mem_support
        · exact he.symm ▸ hp₂ _ p₂.start_mem_support
    · exact hp₂ v ht
  have hfa : x ≠ a := fun h => hx ((hS x).mpr (Or.inl (h.symm ▸ hp₀ _ p₀.end_mem_support)))
  have hfb : x ≠ b := fun h => hx ((hS x).mpr (Or.inl (h.symm ▸ hp₂ _ p₂.start_mem_support)))
  have hfl : 0 < f.length := f.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hfa)
  have hgl : 0 < g.length := g.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hfb)
  have hall : 1 < whole.length := by
    simp only [whole, first, m, Walk.length_append, Walk.length_reverse]
    omega
  have hxs : x ∈ whole.support := by
    apply (Walk.mem_support_append_iff first p₂).mpr
    apply Or.inl
    apply (Walk.mem_support_append_iff p₀ m).mpr
    apply Or.inr
    exact (Walk.mem_support_append_iff f.reverse g).mpr (Or.inr g.start_mem_support)
  have out := cycle_of_two_paths G hwhole hq hOther (Or.inl hall)
  exact ⟨whole.append q.reverse, out.1,
    (Walk.mem_support_append_iff whole q.reverse).mpr (Or.inl hxs), out.2⟩

theorem use_two_fan_ends {x y z a b : V} {p q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ v, v ∈ p.support → v ∈ q.support → v = y ∨ v = z)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ v ∈ p.support ∨ v ∈ q.support)
    (hx : x ∉ S) (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : a ≠ b)
    {f : G.Walk x a} {g : G.Walk x b}
    (hf : f.IsPath) (hg : g.IsPath)
    (hfhit : ∀ v, v ∈ f.support → v ∈ S → v = a)
    (hghit : ∀ v, v ∈ g.support → v ∈ S → v = b)
    (hfg : ∀ v, v ∈ f.support → v ∈ g.support → v = x) :
    CommonCycle G x y z := by
  obtain ⟨i, hai, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, hbj, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  have hij : i ≠ j := fun h => hab (hai.symm.trans (h ▸ hbj))
  rcases lt_or_gt_of_ne hij with h | h
  · subst a
    subst b
    exact use_two_fan_ends_ordered G hp hq hd S hS hx h hj hf hg hfhit hghit hfg
  · subst a
    subst b
    exact use_two_fan_ends_ordered G hp hq hd S hS hx h hi hg hf hghit hfhit
      (fun _ hv hw => hfg _ hw hv)

/-- A three-fan into a cycle can be spliced in to obtain a cycle
through all three specified vertices. -/
theorem commonCycle_of_three_fan {x y z : V} (hne : y ≠ z)
    (c : G.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support)
    (hx : x ∉ c.support) [DecidableEq V] (F : Fan G x c.support.toFinset 3) :
    CommonCycle G x y z := by
  obtain ⟨p, q, hp, hq, hd, hS⟩ := cycle_arcs G hne c hc hz
  let S := c.support.toFinset
  have hS' (v : V) : v ∈ S ↔ v ∈ p.support ∨ v ∈ q.support := by
    simpa [S] using hS v
  have hx' : x ∉ S := by simpa [S] using hx
  let grp (i : Fin 3) : Bool := decide (F.terminal i ∈ p.support)
  obtain ⟨i, j, hij, hgrp⟩ := Fintype.exists_ne_map_eq_of_card_lt grp (by decide)
  have hEnds : F.terminal i ≠ F.terminal j := by
    intro he
    have ht := F.disjoint i j hij (F.terminal i) (F.path i).end_mem_support
      (he.symm ▸ (F.path j).end_mem_support)
    exact hx' (ht ▸ F.terminal_mem i)
  have hDis := F.disjoint i j hij
  by_cases hpi : F.terminal i ∈ p.support
  · have hpj : F.terminal j ∈ p.support := by simpa [grp, hpi] using hgrp.symm
    exact use_two_fan_ends G hp hq hd S hS' hx' hpi hpj hEnds (F.isPath i) (F.isPath j)
      (F.firstHit i) (F.firstHit j) hDis
  · have hpj : F.terminal j ∉ p.support := by simpa [grp, hpi] using hgrp.symm
    have hqi := ((hS' _).mp (F.terminal_mem i)).resolve_left hpi
    have hqj := ((hS' _).mp (F.terminal_mem j)).resolve_left hpj
    exact use_two_fan_ends G hq hp (fun v hv hw => hd v hw hv) S
      (fun v => (hS' v).trans or_comm) hx' hqi hqj hEnds (F.isPath i) (F.isPath j)
        (F.firstHit i) (F.firstHit j) hDis

/-- If a third vertex not on a given cycle cannot join its two specified
vertices on any common cycle, then at most two vertices separate it from
the entire given cycle. -/
theorem cycle_separator_of_no_commonCycle [Fintype V] [DecidableEq V]
    {x y z : V} (hne : y ≠ z)
    (c : G.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support)
    (hx : x ∉ c.support) (hNo : ¬ CommonCycle G x y z) :
    ∃ S : Finset V, S.card ≤ 2 ∧ SeparatesTargets G x c.support.toFinset S := by
  rcases fan_or_small_separator G x c.support.toFinset (by simpa) 3 with hF | ⟨S, hS, hsep⟩
  · obtain ⟨F⟩ := hF
    exact (hNo (commonCycle_of_three_fan G hne c hc hz hx F)).elim
  · exact ⟨S, by omega, hsep⟩

end Flow8.DevosSeed.Linkage

import Flow8.DevosSeed.LinkageSeparator

/-! The union of all terminal-to-terminal simple paths. A branch outside
this hull attaches at only one hull vertex; otherwise a two-fan gives a
new terminal path through the branch. -/

namespace Flow8.DevosSeed.Linkage

open SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def pathHull (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ p : G.Walk a b, p.IsPath ∧ v ∈ p.support)

@[simp] theorem mem_pathHull {a b v : V} :
    v ∈ pathHull G a b ↔ ∃ p : G.Walk a b, p.IsPath ∧ v ∈ p.support := by
  classical
  simp [pathHull]

lemma pathHull_terminals {a b y : V} (hy : y ∈ pathHull G a b) :
    a ∈ pathHull G a b ∧ b ∈ pathHull G a b := by
  obtain ⟨p,hp,_⟩ := (mem_pathHull G).mp hy
  exact ⟨(mem_pathHull G).mpr ⟨p,hp,p.start_mem_support⟩,
    (mem_pathHull G).mpr ⟨p,hp,p.end_mem_support⟩⟩

lemma pathHull_of_fan [DecidableEq V] {a b d : V}
    (hd : d ∉ ({a,b} : Finset V))
    (F : Fan G d {a,b} 2) : d ∈ pathHull G a b := by
  have hne : F.terminal 0 ≠ F.terminal 1 := by
    intro he
    have h := F.disjoint 0 1 (by decide) (F.terminal 0) (F.path 0).end_mem_support
      (he.symm ▸ (F.path 1).end_mem_support)
    exact hd (h ▸ F.terminal_mem 0)
  let p := (F.path 0).reverse.append (F.path 1)
  have hp : p.IsPath := path_append_of_common_endpoint G (F.isPath 0).reverse (F.isPath 1)
    (fun v h₀ h₁ => F.disjoint 0 1 (by decide) v (by simpa using h₀) h₁)
  have hd' : d ∈ p.support := (Walk.mem_support_append_iff _ _).mpr
    (Or.inr (F.path 1).start_mem_support)
  have ht₀ : F.terminal 0 = a ∨ F.terminal 0 = b := by simpa using F.terminal_mem 0
  have ht₁ : F.terminal 1 = a ∨ F.terminal 1 = b := by simpa using F.terminal_mem 1
  apply (mem_pathHull G).mpr
  rcases ht₀ with h₀ | h₀ <;> rcases ht₁ with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · exact ⟨p.copy h₀ h₁, (Walk.isPath_copy p h₀ h₁).mpr hp, by simpa using hd'⟩
  · exact ⟨p.reverse.copy h₁ h₀, (Walk.isPath_copy p.reverse h₁ h₀).mpr hp.reverse,
    by simpa using hd'⟩
  · exact (hne (h₀.trans h₁.symm)).elim

/-- A vertex in the hull can get to one terminal without passing through
any other specified vertex. -/
theorem pathHull_reach_terminal_avoiding [DecidableEq V] {a b y c : V}
    (hy : y ∈ pathHull G a b) (hcy : c ≠ y) :
    ∃ t ∈ ({a,b} : Finset V), ∃ p : G.Walk y t, c ∉ p.support := by
  obtain ⟨p,hp,hv⟩ := (mem_pathHull G).mp hy
  let l := p.takeUntil y hv
  let r := p.dropUntil y hv
  have happ : l.append r = p := p.take_spec hv
  have hs := hp.support_nodup
  rw [← happ, Walk.support_append_eq_support_dropLast_append, List.nodup_append'] at hs
  by_cases hc : c ∈ l.support
  · have hcl : c ∈ l.support.dropLast := by
      rw [← l.dropLast_support_concat, List.mem_append, List.mem_singleton] at hc
      exact hc.resolve_right hcy
    exact ⟨b,by simp,r,fun hm => hs.2.2 hcl hm⟩
  · exact ⟨a,by simp,l.reverse,by simpa using hc⟩

theorem pathHull_attachment_unique [DecidableEq V] {a b y y' d d' : V}
    (hy : y ∈ pathHull G a b) (hy' : y' ∈ pathHull G a b)
    (hd : d ∉ pathHull G a b)
    (hEdge : G.Adj d y) (hEdge' : G.Adj d' y')
    (branch : G.Walk d d') (hbranch : ∀ v ∈ branch.support, v ∉ pathHull G a b) :
    y = y' := by
  let S : Finset V := {a,b}
  have hdS : d ∉ S := by
    have hT := pathHull_terminals G hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with rfl | rfl
    · exact hd hT.1
    · exact hd hT.2
  rcases fan_or_small_separator G d S hdS 2 with H | ⟨Q,hQ,hsep⟩
  · exact (hd (pathHull_of_fan G hdS (Classical.choice H))).elim
  have hhit (t : V) (ht : t ∈ S) (p : G.Walk d t) : ∃ u, u ∈ p.support ∧ u ∈ Q :=
    hsep.2 t ht p
  have hnon : Q.Nonempty := by
    obtain ⟨p,_,_⟩ := (mem_pathHull G).mp hy
    let l := p.takeUntil y ‹y ∈ p.support›
    obtain ⟨z,_,hz⟩ := hhit a (by simp [S]) (.cons hEdge l.reverse)
    exact ⟨z,hz⟩
  have h1 : Q.card = 1 := by
    have qpos := Finset.card_pos.mpr hnon
    omega
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp h1
  have hdc : d ≠ c := by simpa [hc] using hsep.1
  have hcy : c = y := by
    by_contra hn
    obtain ⟨t,ht,p,hp⟩ := pathHull_reach_terminal_avoiding G hy hn
    obtain ⟨z,hz,hzQ⟩ := hhit t ht (.cons hEdge p)
    have hz' : z = c := by simpa [hc] using hzQ
    subst z
    simp [Walk.support, hdc.symm, hp] at hz
  by_contra hne
  have hn : c ≠ y' := fun h => hne (hcy.symm.trans h)
  obtain ⟨t,ht,p,hp⟩ := pathHull_reach_terminal_avoiding G hy' hn
  let w := branch.append (.cons hEdge' p)
  obtain ⟨z,hz,hzQ⟩ := hhit t ht w
  have hz' : z = c := by simpa [hc] using hzQ
  subst z
  rcases (Walk.mem_support_append_iff _ _).mp hz with hB | hP
  · exact hbranch c hB (hcy.symm ▸ hy)
  · have hcd' : c ≠ d' := fun h => hbranch d' branch.end_mem_support
      ((h.symm.trans hcy).symm ▸ hy)
    simp [Walk.support, hcd', hp] at hP

/-- The hull induces a connected graph. -/
theorem pathHull_connected [DecidableEq V] {a b : V} (h : G.Reachable a b) :
    (G.induce (↑(pathHull G a b) : Set V)).Connected := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  let Y := pathHull G a b
  have ha : a ∈ Y := (mem_pathHull G).mpr ⟨p,hp,p.start_mem_support⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a,ha⟩, ?_⟩
  intro v
  obtain ⟨q,hq,hv⟩ := (mem_pathHull G).mp v.property
  let r := q.takeUntil v.val hv
  have hR (u : V) (hu : u ∈ r.support) : u ∈ (↑Y : Set V) :=
    (mem_pathHull G).mpr ⟨q,hq,q.support_takeUntil_subset_support hv hu⟩
  exact ⟨r.induce _ hR⟩

theorem pathHull_neighbour_left {a b : V} (hab : a ≠ b) (h : G.Reachable a b) :
    ∃ v ∈ pathHull G a b, G.Adj a v := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  have hnil := Walk.not_nil_of_ne (p := p) hab
  exact ⟨p.snd, (mem_pathHull G).mpr ⟨p,hp,List.mem_of_mem_tail (Walk.snd_mem_tail_support hnil)⟩,
    Walk.adj_snd hnil⟩

theorem pathHull_neighbour_right {a b : V} (hab : a ≠ b) (h : G.Reachable a b) :
    ∃ v ∈ pathHull G a b, G.Adj b v := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  have hnil := Walk.not_nil_of_ne (p := p.reverse) hab.symm
  exact ⟨p.reverse.snd, (mem_pathHull G).mpr ⟨p,hp,
    by simpa using List.mem_of_mem_tail (Walk.snd_mem_tail_support hnil)⟩,
    Walk.adj_snd hnil⟩

theorem pathHull_two_neighbours {a b y : V} (hy : y ∈ pathHull G a b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    ∃ u ∈ pathHull G a b, ∃ v ∈ pathHull G a b, u ≠ v ∧ G.Adj y u ∧ G.Adj y v := by
  obtain ⟨p,hp,hym⟩ := (mem_pathHull G).mp hy
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hym
  have hi0 : 0 < i := by
    by_contra h
    have hiz : i = 0 := by omega
    exact hya (by simp [hiz])
  have hil : i < p.length := by
    by_contra h
    exact hyb (p.getVert_of_length_le (by omega))
  have ha : p.getVert (i - 1) ∈ p.support := p.getVert_mem_support _
  have hb : p.getVert (i + 1) ∈ p.support := p.getVert_mem_support _
  refine ⟨_,(mem_pathHull G).mpr ⟨p,hp,ha⟩,_,(mem_pathHull G).mpr ⟨p,hp,hb⟩,?_,?_,?_⟩
  · intro hh
    have he := hp.getVert_injOn (by simp; omega : i - 1 ∈ {i | i ≤ p.length})
      (by simp; omega : i + 1 ∈ {i | i ≤ p.length}) hh
    omega
  · have hh := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hh
    exact hh.symm
  · exact p.adj_getVert_succ hil

end Flow8.DevosSeed.Linkage

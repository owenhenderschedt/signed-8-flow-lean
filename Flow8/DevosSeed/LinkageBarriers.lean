import Flow8.DevosSeed.LinkageSeparator

namespace Flow8.DevosSeed.Linkage

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

private theorem commonCycle_of_two_fan_marked_end [DecidableEq V] {x y z : V}
    (hyz : y ≠ z) (c : G.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support)
    (hx : x ∉ c.support) (F : Fan G x c.support.toFinset 2)
    (i : Fin 2) (hm : F.terminal i = y ∨ F.terminal i = z) :
    CommonCycle G x y z := by
  obtain ⟨p,q,hp,hq,hd,hS⟩ := cycle_arcs G hyz c hc hz
  let j : Fin 2 := ⟨1 - i.val, by omega⟩
  have hij : i ≠ j := by
    intro he
    have he' := congrArg Fin.val he
    change i.val = 1 - i.val at he'
    have hi := i.isLt
    omega
  have hf : F.terminal i ≠ F.terminal j := by
    intro he
    have hroot := F.disjoint i j hij (F.terminal i)
      (F.path i).end_mem_support (he.symm ▸ (F.path j).end_mem_support)
    exact hx (hroot ▸ List.mem_toFinset.mp (F.terminal_mem i))
  let S := c.support.toFinset
  have hS' (v : V) : v ∈ S ↔ v ∈ p.support ∨ v ∈ q.support := by
    simpa [S] using hS v
  have hx' : x ∉ S := by simpa [S] using hx
  have hpi : F.terminal i ∈ p.support := hm.elim
    (fun he => he.symm ▸ p.start_mem_support) (fun he => he.symm ▸ p.end_mem_support)
  have hqi : F.terminal i ∈ q.support := hm.elim
    (fun he => he.symm ▸ q.start_mem_support) (fun he => he.symm ▸ q.end_mem_support)
  have hj := (hS' _).mp (F.terminal_mem j)
  rcases hj with hpj | hqj
  · exact use_two_fan_ends G hp hq hd S hS' hx' hpi hpj hf (F.isPath i) (F.isPath j)
      (F.firstHit i) (F.firstHit j) (F.disjoint i j hij)
  · exact use_two_fan_ends G hq hp (fun v hv hw => hd v hw hv) S
      (fun v => (hS' v).trans or_comm) hx' hqi hqj hf (F.isPath i) (F.isPath j)
        (F.firstHit i) (F.firstHit j) (F.disjoint i j hij)

/-- With no common cycle, the size-two separator to a cycle cannot
contain either marked vertex on the cycle. -/
theorem two_separator_avoids_marked_cycle_vertices [Fintype V] [DecidableEq V]
    (hG : TwoConnected G) {x y z : V} (hyz : y ≠ z)
    (c : G.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support)
    (hNo : ¬ CommonCycle G x y z) {S : Finset V}
    (hS : S.card = 2) (hSep : SeparatesTargets G x c.support.toFinset S) :
    y ∉ S ∧ z ∉ S := by
  have hx : x ∉ c.support := fun h => hNo ⟨c,hc,h,hz⟩
  have hfan : Nonempty (Fan G x c.support.toFinset 2) := by
    rcases fan_or_small_separator G x c.support.toFinset
      (fun h => hx (List.mem_toFinset.mp h)) 2 with h | ⟨U,hU,hSepU⟩
    · exact h
    · have hcard := sep_card_two_le G hG (by simpa using c.start_mem_support)
        (by simpa using hz) hyz hSepU
      omega
  obtain ⟨F⟩ := hfan
  have hHit (i : Fin 2) := hSep.2 _ (F.terminal_mem i) (F.path i)
  choose v hp hmem using hHit
  have hne : v 0 ≠ v 1 := by
    intro he
    have h := F.disjoint 0 1 (by decide) (v 0) (hp 0) (he.symm ▸ hp 1)
    exact hSep.1 (h ▸ hmem 0)
  have heq : ({v 0, v 1} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_insert.mp hw with e | h
      · exact e.symm ▸ hmem 0
      · exact (Finset.mem_singleton.mp h).symm ▸ hmem 1
    · rw [hS, Finset.card_pair hne]
  have hit_marked {w : V} (hw : w ∈ S) (hCycle : w ∈ c.support)
      (hxy : w = y ∨ w = z) : False := by
    rw [← heq] at hw
    rcases Finset.mem_insert.mp hw with he | he
    · have hend := F.firstHit 0 w (he.symm ▸ hp 0) (List.mem_toFinset.mpr hCycle)
      exact hNo (commonCycle_of_two_fan_marked_end G hyz c hc hz hx F 0
        (hxy.imp (hend.symm.trans ·) (hend.symm.trans ·)))
    · have he' := Finset.mem_singleton.mp he
      have hend := F.firstHit 1 w (he'.symm ▸ hp 1) (List.mem_toFinset.mpr hCycle)
      exact hNo (commonCycle_of_two_fan_marked_end G hyz c hc hz hx F 1
        (hxy.imp (hend.symm.trans ·) (hend.symm.trans ·)))
  exact ⟨fun h => hit_marked h c.start_mem_support (Or.inl rfl),
    fun h => hit_marked h hz (Or.inr rfl)⟩

/-- One terminal's two-vertex separator from both others. The three
terminals are not themselves part of the cut. -/
structure Barrier (x y z : V) where
  cut : Finset V
  two : cut.card = 2
  root_out : x ∉ cut
  left_out : y ∉ cut
  right_out : z ∉ cut
  sep_left : ¬ ReachAvoid G cut x y
  sep_right : ¬ ReachAvoid G cut x z

theorem Barrier.disjoint_cycle [DecidableEq V]
    {x y z v : V} (R : Barrier G x y z) (c : G.Walk v v)
    (hsep : SeparatesTargets G x c.support.toFinset R.cut) :
    ∀ w, w ∈ c.support → ¬ ReachAvoid G R.cut x w :=
  fun _ hw => reachAvoid_disjoint_targets G hsep (List.mem_toFinset.mpr hw)

/-- A prescribed cycle through two terminals furnishes a verified
barrier separating the remaining terminal from the entire cycle. -/
theorem barrier_avoiding_cycle [Fintype V] [DecidableEq V]
    (hG : TwoConnected G) {x y z : V} (hyz : y ≠ z)
    (c : G.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support)
    (hNo : ¬ CommonCycle G x y z) :
    ∃ R : Barrier G x y z, SeparatesTargets G x c.support.toFinset R.cut := by
  obtain ⟨S,hS,hSep⟩ := two_separator_of_no_commonCycle G hG hyz c hc hz hNo
  obtain ⟨hyout,hzout⟩ := two_separator_avoids_marked_cycle_vertices G hG hyz c hc hz hNo hS hSep
  exact ⟨⟨S,hS,hSep.1,hyout,hzout,reachAvoid_disjoint_targets G hSep
    (List.mem_toFinset.mpr c.start_mem_support), reachAvoid_disjoint_targets G hSep
      (List.mem_toFinset.mpr hz)⟩,hSep⟩

private theorem path_hits_cut {a b : V} {S : Finset V}
    (h : ¬ ReachAvoid G S a b) (p : G.Walk a b) : ∃ v ∈ p.support, v ∈ S := by
  classical
  by_contra hn
  exact h ⟨p, fun _ hv hvS => hn ⟨_,hv,hvS⟩⟩

/-- Every cycle through the root and a separated terminal contains both
vertices of the root's barrier. -/
theorem Barrier.cut_on_cycle_left [DecidableEq V] {x y z : V}
    (R : Barrier G x y z) (hxy : x ≠ y)
    (c : G.Walk x x) (hc : c.IsCycle) (hy : y ∈ c.support) :
    ∀ u ∈ R.cut, u ∈ c.support := by
  classical
  obtain ⟨p,q,hp,hq,hd,hS⟩ := cycle_arcs G hxy c hc hy
  obtain ⟨a,ha,haC⟩ := path_hits_cut G R.sep_left p
  obtain ⟨b,hb,hbC⟩ := path_hits_cut G R.sep_left q
  have hne : a ≠ b := by
    intro he
    rcases hd a ha (he.symm ▸ hb) with h | h
    · exact R.root_out (h ▸ haC)
    · exact R.left_out (h ▸ haC)
  have he : ({a,b} : Finset V) = R.cut := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rcases Finset.mem_insert.mp hu with hu | hu
      · exact hu.symm ▸ haC
      · exact (Finset.mem_singleton.mp hu).symm ▸ hbC
    · rw [R.two, Finset.card_pair hne]
  intro u hu
  rw [← he] at hu
  rcases Finset.mem_insert.mp hu with hu | hu
  · exact (hS u).mpr (Or.inl (hu.symm ▸ ha))
  · exact (hS u).mpr (Or.inr ((Finset.mem_singleton.mp hu).symm ▸ hb))

def Barrier.swap {x y z : V} (R : Barrier G x y z) : Barrier G x z y :=
  ⟨R.cut,R.two,R.root_out,R.right_out,R.left_out,R.sep_right,R.sep_left⟩

theorem reachAvoid_prefix [DecidableEq V] {x v : V} {S : Finset V}
    (p : G.Walk x v) (hp : ∀ w ∈ p.support, w ∉ S) {w : V} (hw : w ∈ p.support) :
    ReachAvoid G S x w :=
  ⟨p.takeUntil w hw, fun _ hu => hp _ (p.support_takeUntil_subset_support hw hu)⟩

/-- If the second terminal's reachable shore avoids the first separator,
then those two shores are disjoint. -/
theorem reachAvoid_disjoint_of_sep [DecidableEq V] {x y : V} {S T : Finset V}
    (hxy : ¬ ReachAvoid G S x y)
    (hd : ∀ w, ReachAvoid G T y w → w ∉ S) :
    ∀ v, ReachAvoid G S x v → ReachAvoid G T y v → False := by
  intro v hp hq
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  apply hxy
  refine ⟨p.append q.reverse, ?_⟩
  intro w hw
  rcases (Walk.mem_support_append_iff p q.reverse).mp hw with h | h
  · exact hp w h
  · exact hd w (reachAvoid_prefix G q hq (by simpa using h))

/-- The first structural stage of Watkins–Mesner: the three terminal
shores can be chosen pairwise disjoint. -/
theorem exists_disjoint_barriers [Fintype V] [DecidableEq V]
    (hG : TwoConnected G) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNo : ¬ CommonCycle G x y z) :
    ∃ (X : Barrier G x y z) (Y : Barrier G y x z) (Z : Barrier G z x y),
      (∀ v, ReachAvoid G X.cut x v → ¬ ReachAvoid G Y.cut y v) ∧
      (∀ v, ReachAvoid G X.cut x v → ¬ ReachAvoid G Z.cut z v) ∧
      (∀ v, ReachAvoid G Y.cut y v → ¬ ReachAvoid G Z.cut z v) := by
  obtain ⟨Cₓ,hCₓ,hCxz⟩ := exists_cycle_through_two G hG hyz
  obtain ⟨X,_⟩ := barrier_avoiding_cycle G hG hyz Cₓ hCₓ hCxz hNo
  obtain ⟨Cᵧ,hCᵧ,hCyz⟩ := exists_cycle_through_two G hG hxz
  have hNy : ¬ CommonCycle G y x z := fun h => hNo ((commonCycle_swap_first G).mpr h)
  obtain ⟨Y,hY⟩ := barrier_avoiding_cycle G hG hxz Cᵧ hCᵧ hCyz hNy
  obtain ⟨C𝓏,hC𝓏,hCzy⟩ := exists_cycle_through_two G hG hxy
  have hNz : ¬ CommonCycle G z x y := fun h => hNy ((commonCycle_swap_ends G).mpr h)
  obtain ⟨Z,hZ⟩ := barrier_avoiding_cycle G hG hxy C𝓏 hC𝓏 hCzy hNz
  refine ⟨X,Y,Z,?_,?_,?_⟩
  · apply reachAvoid_disjoint_of_sep G X.sep_left
    intro w h hw
    have hwC := (X.swap).cut_on_cycle_left G hxz Cᵧ hCᵧ hCyz w hw
    exact Y.disjoint_cycle G Cᵧ hY w hwC h
  · apply reachAvoid_disjoint_of_sep G X.sep_right
    intro w h hw
    have hwC := X.cut_on_cycle_left G hxy C𝓏 hC𝓏 hCzy w hw
    exact Z.disjoint_cycle G C𝓏 hZ w hwC h
  · apply reachAvoid_disjoint_of_sep G Y.sep_right
    intro w h hw
    let Cy := C𝓏.rotate y hCzy
    have hCy : Cy.IsCycle := by simpa only [Cy] using hC𝓏.rotate hCzy
    have hxCy : x ∈ Cy.support := by
      simpa only [Cy] using (C𝓏.mem_support_rotate_iff y hCzy).mpr C𝓏.start_mem_support
    have hwC := Y.cut_on_cycle_left G hxy.symm Cy hCy hxCy w hw
    have hwC' := (C𝓏.mem_support_rotate_iff y hCzy).mp (by simpa only [Cy] using hwC)
    exact Z.disjoint_cycle G C𝓏 hZ w hwC' h

end Flow8.DevosSeed.Linkage

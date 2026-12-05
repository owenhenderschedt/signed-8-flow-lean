import Flow8.DevosSeed.LinkageBarriers

namespace Flow8.DevosSeed.Linkage

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem exists_two_fan [Fintype V] [DecidableEq V] (hG : TwoConnected G)
    {x a b : V} {S : Finset V} (hx : x ∉ S) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    Nonempty (Fan G x S 2) := by
  rcases fan_or_small_separator G x S hx 2 with h | ⟨T,hT,hSep⟩
  · exact h
  · have h := sep_card_two_le G hG ha hb hne hSep
    omega

theorem fan_terminal_injective [DecidableEq V] {x : V} {S : Finset V} {k : ℕ}
    (F : Fan G x S k) (hx : x ∉ S) : Function.Injective F.terminal := by
  intro i j he
  by_contra hne
  have hf := F.disjoint i j hne (F.terminal i)
    (F.path i).end_mem_support (he.symm ▸ (F.path j).end_mem_support)
  exact hx (hf ▸ F.terminal_mem i)

lemma reachAvoid_before_first_hit [DecidableEq V] {x b v : V} {S : Finset V}
    (p : G.Walk x b) (hp : p.IsPath) (hv : v ∈ p.support) (hvS : v ∉ S) (hbS : b ∈ S)
    (hfirst : ∀ a, a ∈ p.support → a ∈ S → a = b) : ReachAvoid G S x v := by
  have hne : b ≠ v := fun h => hvS (h ▸ hbS)
  have hpre := Walk.endpoint_notMem_support_takeUntil hp hv hne
  exact ⟨p.takeUntil v hv, fun w hw hwS =>
    hpre ((hfirst w (p.support_takeUntil_subset_support hv hw) hwS) ▸ hw)⟩

theorem reachAvoid_before_first_hit_avoiding [DecidableEq V] {x b v : V} {S U : Finset V}
    (p : G.Walk x b) (hp : p.IsPath) (hv : v ∈ p.support) (hvS : v ∉ S) (hbS : b ∈ S)
    (hfirst : ∀ a, a ∈ p.support → a ∈ S → a = b)
    (hExtra : ∀ a ∈ p.support, a ∉ U) : ReachAvoid G (S ∪ U) x v := by
  have hne : b ≠ v := fun h => hvS (h ▸ hbS)
  have hpre := Walk.endpoint_notMem_support_takeUntil hp hv hne
  refine ⟨p.takeUntil v hv, ?_⟩
  intro w hw hwSU
  have hwp := p.support_takeUntil_subset_support hv hw
  rcases Finset.mem_union.mp hwSU with h | h
  · exact hpre (hfirst w hwp h ▸ hw)
  · exact hExtra w hwp h

/-- The two paths of a fan to a two-element target combine into a
single path through the root. -/
theorem two_fan_path_through_root_avoiding [DecidableEq V] {x a b : V} {S U : Finset V}
    (F : Fan G x S 2) (hx : x ∉ S) (hcut : S = {a,b})
    (hU : ∀ i v, v ∈ (F.path i).support → v ∉ U) :
    ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support ∧ (∀ v ∈ p.support, v ∉ U) ∧
      ∀ v, v ∈ p.support → v ∉ S → ReachAvoid G (S ∪ U) x v := by
  have hInj := fan_terminal_injective G F hx
  have ht (i : Fin 2) : F.terminal i = a ∨ F.terminal i = b := by
    have h : F.terminal i ∈ ({a,b} : Finset V) := by
      simpa only [← hcut] using F.terminal_mem i
    simpa using h
  have hidx : ∃ i j : Fin 2, i ≠ j ∧ F.terminal i = a ∧ F.terminal j = b := by
    rcases ht 0 with h₀ | h₀
    · rcases ht 1 with h₁ | h₁
      · have he := hInj (h₀.trans h₁.symm)
        contradiction
      · exact ⟨0,1,by decide,h₀,h₁⟩
    · rcases ht 1 with h₁ | h₁
      · exact ⟨1,0,by decide,h₁,h₀⟩
      · have he := hInj (h₀.trans h₁.symm)
        contradiction
  obtain ⟨i,j,hij,hai,hbj⟩ := hidx
  let p := (F.path i).copy rfl hai
  let q := (F.path j).copy rfl hbj
  have hp : p.IsPath := (Walk.isPath_copy _ rfl hai).mpr (F.isPath i)
  have hq : q.IsPath := (Walk.isPath_copy _ rfl hbj).mpr (F.isPath j)
  have hSupport (v : V) : v ∈ p.support ↔ v ∈ (F.path i).support := by simp [p]
  have hSupport' (v : V) : v ∈ q.support ↔ v ∈ (F.path j).support := by simp [q]
  refine ⟨p.reverse.append q, path_append_of_common_endpoint G hp.reverse hq ?_,
    (Walk.mem_support_append_iff _ _).mpr (Or.inr q.start_mem_support), ?_, ?_⟩
  · intro v hv hqv
    exact F.disjoint i j hij v ((hSupport v).mp (by simpa using hv)) ((hSupport' v).mp hqv)
  · intro v hv
    rcases (Walk.mem_support_append_iff p.reverse q).mp hv with hv | hv
    · exact hU i v ((hSupport v).mp (by simpa using hv))
    · exact hU j v ((hSupport' v).mp hv)
  · intro v hv hvS
    rcases (Walk.mem_support_append_iff p.reverse q).mp hv with hv | hv
    · exact reachAvoid_before_first_hit_avoiding G (F.path i) (F.isPath i)
        ((hSupport v).mp (by simpa using hv)) hvS (F.terminal_mem i) (F.firstHit i) (hU i)
    · exact reachAvoid_before_first_hit_avoiding G (F.path j) (F.isPath j)
        ((hSupport' v).mp hv) hvS (F.terminal_mem j) (F.firstHit j) (hU j)

theorem two_fan_path_through_root [DecidableEq V] {x a b : V} {S : Finset V}
    (F : Fan G x S 2) (hx : x ∉ S) (hcut : S = {a,b}) :
    ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support ∧
      ∀ v, v ∈ p.support → v ∉ S → ReachAvoid G S x v := by
  obtain ⟨p,hp,hx',_,h⟩ := two_fan_path_through_root_avoiding G (U := ∅) F hx hcut
    (fun _ _ _ => Finset.notMem_empty _)
  exact ⟨p,hp,hx',fun v hv hS => by simpa using h v hv hS⟩

/-- Every two-port separator has a path through its root that otherwise
stays on the reachable side. -/
theorem barrier_path_through_root [Fintype V] [DecidableEq V] (hG : TwoConnected G)
    {x y z a b : V} (B : Barrier G x y z) (hcut : B.cut = {a,b}) (hne : a ≠ b) :
    ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support ∧
      ∀ v, v ∈ p.support → v ∉ B.cut → ReachAvoid G B.cut x v := by
  have ha : a ∈ B.cut := by simp [hcut]
  have hb : b ∈ B.cut := by simp [hcut]
  obtain ⟨F⟩ := exists_two_fan G hG B.root_out ha hb hne
  exact two_fan_path_through_root G F B.root_out hcut

/-- If two specified vertices are adjacent in a two-connected graph,
there is always a cycle containing them and a third distinct vertex. -/
theorem commonCycle_of_adjacent_marks [Fintype V] [DecidableEq V] (hG : TwoConnected G)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : G.Adj y z) :
    CommonCycle G x y z := by
  let S : Finset V := {y,z}
  have hx : x ∉ S := by simp [S,hxy,hxz]
  obtain ⟨F⟩ := exists_two_fan G hG hx
    (show y ∈ S by simp [S]) (show z ∈ S by simp [S]) hyz.ne
  obtain ⟨p,hp,hxp,_⟩ := two_fan_path_through_root G F hx rfl
  have hlen : 1 < p.length := by
    by_contra h
    have he : p = hyz.toWalk := Walk.eq_of_length_le_one (by omega) (by simp)
    simp [he, hxy, hxz] at hxp
  have hd (v : V) (_ : v ∈ p.support) (hv : v ∈ hyz.toWalk.support) : v = y ∨ v = z := by
    simpa using hv
  have hq : hyz.toWalk.IsPath := Walk.IsPath.mk' (by simp [hyz.ne])
  obtain ⟨hc,hz⟩ := cycle_of_two_paths G hp hq hd (Or.inl hlen)
  exact ⟨p.append hyz.toWalk.reverse,hc,
    (Walk.mem_support_append_iff p _).mpr (.inl hxp),hz⟩

end Flow8.DevosSeed.Linkage

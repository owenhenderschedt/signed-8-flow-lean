import Flow8.DevosSeed.LinkageSplice

namespace Flow8.DevosSeed.Linkage

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem commonCycle_swap_ends {x y z : V} :
    CommonCycle G x y z ↔ CommonCycle G z y x := by
  constructor <;> rintro ⟨c,hc,hx,hz⟩ <;> exact ⟨c,hc,hz,hx⟩

theorem commonCycle_swap_first [DecidableEq V] {x y z : V} :
    CommonCycle G x y z ↔ CommonCycle G y x z := by
  have rotate (a b z : V) (h : CommonCycle G a b z) : CommonCycle G b a z := by
    obtain ⟨c,hc,ha,hz⟩ := h
    exact ⟨c.rotate a ha, hc.rotate ha,
      (c.mem_support_rotate_iff a ha).mpr c.start_mem_support,
      (c.mem_support_rotate_iff a ha).mpr hz⟩
  exact ⟨rotate x y z, rotate y x z⟩

/-- A finite two-connected graph cannot have a zero- or one-vertex
separator between a vertex and two distinct targets. -/
theorem sep_card_two_le (hG : TwoConnected G)
    {x : V} {T S : Finset V} {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v)
    (hsep : SeparatesTargets G x T S) : 2 ≤ S.card := by
  classical
  by_contra h
  have hcard : S.card = 0 ∨ S.card = 1 := by omega
  rcases hcard with hcard | hcard
  · have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    obtain ⟨p⟩ := hG.connected x u
    obtain ⟨w,_,hw⟩ := hsep.2 u hu p
    simpa [hS] using hw
  · obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hcard
    have hxc : x ≠ c := by simpa [hc] using hsep.1
    have htarget : ∃ t ∈ T, t ≠ c := by
      by_cases ht : u = c
      · exact ⟨v,hv,fun he => hne (ht.trans he.symm)⟩
      · exact ⟨u,hu,ht⟩
    obtain ⟨t,ht,htc⟩ := htarget
    obtain ⟨p,hp⟩ := hG.avoidsOne c x t hxc htc
    obtain ⟨w,hw,hS⟩ := hsep.2 t ht p
    have hEq : w = c := by simpa [hc] using hS
    exact hp (hEq ▸ hw)

/-- If the three-vertex cycle is missing, every cycle containing the other
two terminals can be separated from the distinguished terminal by exactly
two vertices. -/
theorem two_separator_of_no_commonCycle [Fintype V] [DecidableEq V]
    (hG : TwoConnected G) {x y z : V} (hyz : y ≠ z)
    (c : G.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support)
    (hNo : ¬ CommonCycle G x y z) :
    ∃ S : Finset V, S.card = 2 ∧ SeparatesTargets G x c.support.toFinset S := by
  have hx : x ∉ c.support := fun h => hNo ⟨c,hc,h,hz⟩
  obtain ⟨S,hS,hsep⟩ := cycle_separator_of_no_commonCycle G hyz c hc hz hx hNo
  have hle := sep_card_two_le G hG (by simpa using c.start_mem_support)
    (by simpa using hz) hyz hsep
  exact ⟨S,by omega,hsep⟩

/-- The vertices reachable from a root without visiting the specified
separator. -/
def ReachAvoid (S : Finset V) (x v : V) : Prop :=
  ∃ p : G.Walk x v, ∀ w ∈ p.support, w ∉ S

theorem reachAvoid_refl {S : Finset V} {x : V} (hx : x ∉ S) : ReachAvoid G S x x :=
  ⟨.nil, by simpa using hx⟩

theorem reachAvoid_not_mem {S : Finset V} {x v : V} (hv : ReachAvoid G S x v) : v ∉ S :=
  hv.elim (fun p hp => hp v p.end_mem_support)

theorem reachAvoid_extend {S : Finset V} {x u v : V} (he : G.Adj u v)
    (h : ReachAvoid G S x u) (hv : v ∉ S) : ReachAvoid G S x v := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.concat he, ?_⟩
  intro w hw
  rw [Walk.support_concat, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hp w hw
  · rcases List.mem_singleton.mp hw with rfl
    exact hv

theorem reachAvoid_disjoint_targets {S T : Finset V} {x v : V}
    (hsep : SeparatesTargets G x T S) (hv : v ∈ T) : ¬ ReachAvoid G S x v := by
  rintro ⟨p,hp⟩
  obtain ⟨w,hw,hwS⟩ := hsep.2 v hv p
  exact hp w hw hwS

/-- A verified separator shore around one terminal. Its boundary neighbors
are confined to a two-element set. -/
theorem exists_two_vertex_shore_of_no_commonCycle [Fintype V] [DecidableEq V]
    (hG : TwoConnected G) {x y z : V} (hyz : y ≠ z) (hNo : ¬ CommonCycle G x y z) :
    ∃ (S : Finset V) (D : Finset V), S.card = 2 ∧ x ∈ D ∧ y ∉ D ∧ z ∉ D ∧
      Disjoint S D ∧ ∀ u ∈ D, ∀ v, G.Adj u v → v ∉ D → v ∈ S := by
  classical
  obtain ⟨c,hc,hz⟩ := exists_cycle_through_two G hG hyz
  obtain ⟨S,hS,hsep⟩ := two_separator_of_no_commonCycle G hG hyz c hc hz hNo
  let D := Finset.univ.filter (ReachAvoid G S x)
  have hD (u : V) : u ∈ D ↔ ReachAvoid G S x u := by simp [D]
  refine ⟨S,D,hS,(hD x).mpr (reachAvoid_refl G hsep.1), ?_, ?_, ?_, ?_⟩
  · exact fun h => reachAvoid_disjoint_targets G hsep (by simpa using c.start_mem_support) ((hD _).mp h)
  · exact fun h => reachAvoid_disjoint_targets G hsep (by simpa using hz) ((hD _).mp h)
  · exact Finset.disjoint_left.mpr (fun _ hS' hD' => reachAvoid_not_mem G ((hD _).mp hD') hS')
  · intro u hu v he hv
    by_contra hn
    exact hv ((hD v).mpr (reachAvoid_extend G he ((hD u).mp hu) hn))

end Flow8.DevosSeed.Linkage

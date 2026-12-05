import Flow8.DevosSeed.ClaimEightLastCut

/-! The last non-singleton box contradicts Claim 4. Its branch behind
the two marked ports gives the final path substitution. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

namespace SingleNegativeChart

variable {G} {A : Finset E} {e : E} {W X : Finset V}

local notation "F" => G.seriesClass A e
local notation "B" => A \ F

private theorem no_left_false_first (M : G.SingleNegativeChart A e W X)
    (hFirst : M.first ∈ M.board.shore (.inl false)) : False := by
  classical
  let H := M.board
  let L := H.shore (.inl false)
  have hLarge : G.ConnectedOn (G.edgesInside B L) L :=
    H.connected_shore M.core.connected M.core.bridgeless (.inl false)
  have hR : (H.shore (.inl true)).card = 1 :=
    M.left_singleton_if_first_away true (M.first_not_other_box hFirst (by simp))
  have h₁ : (H.shore (.inr 1)).card = 1 :=
    M.other_right_singleton_if_first_away 1 (by decide) (M.first_not_nonzero_right (by decide))
  have h₂ : (H.shore (.inr 2)).card = 1 :=
    M.other_right_singleton_if_first_away 2 (by decide) (M.first_not_nonzero_right (by decide))
  have hPorts : H.leftPort false 1 ≠ H.leftPort false 2 := by
    intro hn
    let P : H.Rectangle 1 2 :=
      ⟨PathOn.nil (H.leftPort_mem false 2) hn.symm,
      PathOn.nil (H.rightPort_mem false 1)
        (K23On.eq_of_card_one h₁ (H.rightPort_mem false 1) (H.rightPort_mem true 1)),
      PathOn.nil (H.leftPort_mem true 1)
        (K23On.eq_of_card_one hR (H.leftPort_mem true 1) (H.leftPort_mem true 2)),
      PathOn.nil (H.rightPort_mem true 2)
        (K23On.eq_of_card_one h₂ (H.rightPort_mem true 2) (H.rightPort_mem false 2))⟩
    obtain ⟨C,Y,hC,hCY,_,hCard,_,_,_,_⟩ := P.exists_circuit (by decide)
    have hFour : C.card = 4 := by simpa [P] using hCard
    exact M.bad.shrubbery.no_balanced_four C Y (hC.trans Finset.sdiff_subset) hCY hFour
      (G.balancedOn_of_all_positive (fun f hf => M.core.positive f (hC hf)))
  have hNo : ¬ ∃ p : G.ActualWalk (H.leftPort false 1) (H.leftPort false 2), p.vertices.Nodup ∧
      (∀ f ∈ p.edges, f ∈ G.edgesInside B L) ∧
      (∀ v ∈ p.vertices, v ∈ L) ∧ M.first ∈ p.vertices := by
    rintro ⟨p,hpV,hpB,hpL,hF⟩
    let q : G.PathOn B L (H.leftPort false 1) (H.leftPort false 2) :=
      ⟨p,hpV,fun f hf => (G.mem_edgesInside.mp (hpB f hf)).1,hpL⟩
    obtain ⟨P,hP₁,hP₂⟩ := M.exists_rect_through 1 2 _ (M.marks_mem 1) _ (M.marks_mem 2)
    let R : H.Rectangle 1 2 := {P with leftFalse := q.reverse}
    obtain ⟨C,Y,hC,hCir,hY,_,_,_,_,_⟩ := R.exists_circuit (by decide)
    have hfY : M.first ∈ Y := (hY _).mpr (Or.inl (by simpa [R,q,PathOn.reverse] using hF))
    have hfPort : G.subgraphDegree F M.first = 1 := by
      rw [M.ports _ M.first_mem,if_pos (Or.inl rfl)]
    exact M.bad.no_core_circuit_through_port_and_two_degreeTwo G M.core M.positive_other hC hCir
      hfY hfPort ((hY _).mpr (Or.inr (Or.inl hP₁)))
      ((hY _).mpr (Or.inr (Or.inr (Or.inr hP₂))))
      (fun h => (by decide : (1 : Fin 3) ≠ 2) (M.marks_inj h))
      (M.degree_two 1 (by decide)) (M.degree_two 2 (by decide))
  have hMax (v : V) : G.subgraphDegree B v ≤ 3 :=
    (G.subgraphDegree_mono (show B ⊆ A from Finset.sdiff_subset) v).trans (M.bad.shrubbery.subcubic v)
  obtain ⟨U,hU,hFU,hb,hc,f,d,hfB,hdU,hdZ,hCut⟩ := G.exists_terminal_branch hMax L hLarge
    _ _ hPorts ⟨H.link false 1,H.bit false 1,H.cross_left false 1,rfl⟩
    ⟨H.link false 2,H.bit false 2,H.cross_left false 2,rfl⟩ M.first hFirst hNo
  let Z := L \ U
  have hZD : G.vertex f (!d) ∈ Z := hdZ
  obtain ⟨ha,hUB,hZB⟩ := H.cut_partition_last_left M.core.bridgeless hU.le hb hc hCut
  have heqZ : Z ⊆ L := Finset.sdiff_subset
  have hfIn : f ∈ B := (G.mem_edgesInside.mp hfB).1
  have hfne (j : Fin 3) : f ≠ H.link false j := by
    intro he
    have hIn := (G.mem_edgesInside.mp hfB).2
    have hOut := (H.cross_left false j).2.2
    apply hOut
    rw [← he]
    cases H.bit false j
    · exact hIn.2
    · exact hIn.1
  have hUcard : (G.boundaryOn B U).card = 2 := by
    rw [hUB,Finset.card_insert_of_notMem (by simpa using (hfne 0).symm),Finset.card_singleton]
  have hZcard : (G.boundaryOn B Z).card = 3 := by
    have hneq : H.link false 1 ≠ H.link false 2 :=
      fun hh => (by decide : (1 : Fin 3) ≠ 2) (H.link_injective hh).2
    change (G.boundaryOn B (L \ U)).card = 3
    rw [hZB,Finset.card_insert_of_notMem (by simp [hfne]),
      Finset.card_insert_of_notMem (by simpa using hneq),Finset.card_singleton]
  have hLX : L ⊂ X := H.shore_ssubset _
  have hUC : G.ConnectedOn (G.edgesInside B U) U :=
    G.connectedOn_inside_of_small_boundary M.core.connected M.core.bridgeless ⟨_,hFU⟩
      (lt_of_le_of_lt hU.le hLX) (by rw [hUcard]; decide)
  obtain ⟨p,hp⟩ := PathOn.exists_through_two_cut G M.two_connected (lt_of_le_of_lt hU.le hLX) hUC
    hUB M.first hFU ha hdU
  have hxZ : M.first ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 hFU
  have hyZ : M.mark 0 ∉ Z := fun h => M.mark_not_other_box 0 (a := .inl false) (by simp) (heqZ h)
  obtain ⟨hi,hN⟩ := G.core_shore_count M.first_ne (heqZ.trans hLX.le) M.ports (fun h => hxZ h.1)
  have hZA : (G.boundaryOn A Z).card = 3 := by
    rw [hN,hZcard,if_neg hxZ,if_neg hyZ]
  have hZC : G.ConnectedOn (G.edgesInside A Z) Z := by
    rw [hi]
    exact G.connectedOn_inside_of_small_boundary M.core.connected M.core.bridgeless ⟨_,hZD⟩
      (lt_of_le_of_lt heqZ hLX) (by rw [hZcard])
  have hZPos : G.BalancedOn (G.edgesInside A Z) := by
    rw [hi]
    exact G.balancedOn_of_all_positive (fun g hg => M.core.positive g (G.mem_edgesInside.mp hg).1)
  obtain ⟨j,hj,hjZ,hjne⟩ : ∃ j : Fin 3, j ≠ 0 ∧ H.leftPort false j ∈ Z ∧
      G.vertex f (!d) ≠ H.leftPort false j := by
    by_cases h : G.vertex f (!d) = H.leftPort false 1
    · exact ⟨2,by decide,Finset.mem_sdiff.mpr ⟨H.leftPort_mem false 2,hc⟩,fun he => hPorts (h.symm.trans he)⟩
    · exact ⟨1,by decide,Finset.mem_sdiff.mpr ⟨H.leftPort_mem false 1,hb⟩,h⟩
  have port_f : G.CrossIncidence A Z f (!d) := by
    refine ⟨Finset.sdiff_subset hfIn,hZD,?_⟩
    have hh : G.vertex f d ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 hdU
    simpa using hh
  have port_j : G.CrossIncidence A Z (H.link false j) (H.bit false j) :=
    ⟨Finset.sdiff_subset (H.link_mem false j),hjZ,
      fun h => (H.cross_left false j).2.2 (heqZ h)⟩
  obtain ⟨q,hqV,_,hqA,z,hz,hzD⟩ := G.exists_degreeTwo_path_of_balanced_shore M.bad.shrubbery
    M.bridges Z hZC hZPos (le_of_eq hZA) _ _ hjne ⟨f,!d,port_f,rfl⟩ ⟨_,_,port_j,rfl⟩
  have hqB (g : E) (hg : g ∈ q.edges) : g ∈ G.edgesInside B Z := hi ▸ hqA g hg
  let Q : G.PathOn B Z (G.vertex f (!d)) (H.leftPort false j) :=
    ⟨q,hqV,fun g hg => (G.mem_edgesInside.mp (hqB g hg)).1,fun v hv => by
        obtain ⟨g,hg,b,h⟩ := q.exists_incidence_of_mem_vertices_of_ne_nil
          (q.edges_ne_nil_of_endpoints_ne hjne) hv
        have hP := (G.mem_edgesInside.mp (hqB g hg)).2
        exact h ▸ (by cases b; exact hP.1; exact hP.2)⟩
  have hDis : Disjoint U Z := Finset.disjoint_sdiff
  let K := p.bridge Q hDis hfIn d rfl rfl
  have hKL : U ∪ Z = L := Finset.union_sdiff_of_subset hU.le
  let T : G.PathOn B L (H.leftPort false 0) (H.leftPort false j) :=
    ⟨K.walk,K.nodup,K.support,fun v hv => hKL ▸ K.confined v hv⟩
  have hzT : z ∈ T.walk.vertices := by
    change z ∈ K.walk.vertices
    exact (PathOn.mem_vertices_bridge p Q hDis hfIn d rfl rfl z).mpr (Or.inr hz)
  obtain ⟨P,_,hPj⟩ := M.exists_rect_through 0 j _ (M.marks_mem 0) _ (M.marks_mem j)
  let R : H.Rectangle 0 j := {P with leftFalse := T.reverse}
  have hzR : R.Used z := Or.inl (by simpa [R,PathOn.reverse] using hzT)
  have hzj : z ≠ M.mark j := by
    intro h
    exact M.mark_not_other_box j (a := .inl false) (by simp) (h ▸ T.confined z hzT)
  exact M.no_rect_two_degreeTwo hj R
    (Or.inl (M.first_not_other_box hFirst (by simp))) hzR (Or.inr (Or.inr (Or.inr hPj)))
    hzj hzD (M.degree_two j hj)

theorem impossible (M : G.SingleNegativeChart A e W X) : False := by
  obtain ⟨i,hi⟩ := M.first_in_left
  cases i
  · exact M.no_left_false_first hi
  · exact M.flip.no_left_false_first (by simpa [SingleNegativeChart.flip,M.board.flip_left_shore] using hi)

end SingleNegativeChart

end Flow8.SignedGraph

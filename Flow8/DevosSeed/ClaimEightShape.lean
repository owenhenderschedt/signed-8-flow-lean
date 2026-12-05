import Flow8.DevosSeed.ClaimEightBoard

/-! Shape restrictions (iii)--(v) for the single-negative chart. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

namespace PathOn

theorem vertices_eq_singleton_of_eq_ends {B : Finset E} {Z : Finset V} {u v : V}
    (p : G.PathOn B Z u v) (heq : u = v) : p.walk.vertices = [u] := by
  have aux {u v : V} (p : G.ActualWalk u v) (hp : p.vertices.Nodup) (h : u = v) : p.vertices = [u] := by
    cases p with
    | nil => rfl
    | cons e b t => exact ((List.nodup_cons.mp hp).1 (h.symm ▸ t.end_mem_vertices)).elim
  exact aux p.walk p.nodup heq

end PathOn

namespace K23On

variable {G} {B : Finset E} {X : Finset V}

theorem left_incidence (H : G.K23On B X) (i : Bool) (j : Fin 3) :
    ∃ f b, f ∈ G.boundaryOn B (H.shore (.inl i)) ∧
      G.vertex f b ∈ H.shore (.inl i) ∧ G.vertex f b = H.leftPort i j :=
  ⟨H.link i j,H.bit i j,(H.mem_boundary_link_iff i j _).mpr (Or.inl rfl),H.leftPort_mem i j,rfl⟩

theorem right_incidence (H : G.K23On B X) (i : Bool) (j : Fin 3) :
    ∃ f b, f ∈ G.boundaryOn B (H.shore (.inr j)) ∧
      G.vertex f b ∈ H.shore (.inr j) ∧ G.vertex f b = H.rightPort i j :=
  ⟨H.link i j,!(H.bit i j),(H.mem_boundary_link_iff i j _).mpr (Or.inr rfl),H.rightPort_mem i j,rfl⟩

lemma eq_of_card_one {Z : Finset V} (h : Z.card = 1) {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) : x = y := by
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp h
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

end K23On

namespace SingleNegativeChart

variable {G} {A : Finset E} {e : E} {W X : Finset V}

local notation "B" => A \ G.seriesClass A e

theorem mark_not_other_box (M : G.SingleNegativeChart A e W X) (j : Fin 3) {a : Box}
    (hne : (.inr j : Box) ≠ a) : M.mark j ∉ M.board.shore a :=
  fun h => Finset.disjoint_left.mp (M.board.disjoint_shores hne) (M.marks_mem j) h

theorem first_not_other_box (M : G.SingleNegativeChart A e W X) {a b : Box}
    (h : M.first ∈ M.board.shore a) (hne : a ≠ b) : M.first ∉ M.board.shore b :=
  fun h' => Finset.disjoint_left.mp (M.board.disjoint_shores hne) h h'

theorem right_ports_equal_imp_card_one (M : G.SingleNegativeChart A e W X) (j : Fin 3)
    (he : M.board.rightPort false j = M.board.rightPort true j) :
    (M.board.shore (.inr j)).card = 1 := by
  have hSub : M.board.shore (.inr j) ⊆ {M.board.rightPort false j} := by
    intro w hw
    obtain ⟨p,hp⟩ := M.right_path_through j w hw
    rw [p.vertices_eq_singleton_of_eq_ends G he] at hp
    exact Finset.mem_singleton.mpr (List.mem_singleton.mp hp)
  have hEq := Finset.Subset.antisymm hSub (Finset.singleton_subset_iff.mpr (M.board.rightPort_mem false j))
  rw [hEq,Finset.card_singleton]

theorem left_ports_equal_if_first_away (M : G.SingleNegativeChart A e W X) (i : Bool) (j : Fin 3)
    (hj : j ≠ 0) (hF : M.first ∉ M.board.shore (.inl i)) :
    M.board.leftPort i 0 = M.board.leftPort i j := by
  classical
  have hMark := M.mark_not_other_box 0 (a := .inl i) (by simp)
  have hNB : ¬ (M.first ∈ M.board.shore (.inl i) ∧ M.mark 0 ∈ M.board.shore (.inl i)) :=
    fun h => hF h.1
  have hcard : (G.boundaryOn B (M.board.shore (.inl i))).card +
      (if M.first ∈ M.board.shore (.inl i) then 1 else 0) +
      (if M.mark 0 ∈ M.board.shore (.inl i) then 1 else 0) ≤ 3 := by
    rw [M.board.card_boundary_left,if_neg hF,if_neg hMark]
  by_contra hne
  obtain ⟨p,z,hz,hzD⟩ := M.degree_two_box_path (.inl i) hne hNB hcard
    (M.board.left_incidence i 0) (M.board.left_incidence i j)
  obtain ⟨P,h₀,hjP⟩ := M.exists_rect_through 0 j _ (M.marks_mem 0) _ (M.marks_mem j)
  have hZne : z ≠ M.mark j := by
    intro h
    exact M.mark_not_other_box j (a := .inl i) (by simp) (h ▸ p.confined z hz)
  cases i
  · let R : M.board.Rectangle 0 j := {P with leftFalse := p.reverse}
    have hzR : R.Used z := Or.inl (by simpa [R,PathOn.reverse] using hz)
    exact M.no_rect_two_degreeTwo hj R (Or.inr h₀) hzR
      (Or.inr (Or.inr (Or.inr hjP))) hZne hzD (M.degree_two j hj)
  · let R : M.board.Rectangle 0 j := {P with leftTrue := p}
    exact M.no_rect_two_degreeTwo hj R (Or.inr h₀) (Or.inr (Or.inr (Or.inl hz)))
      (Or.inr (Or.inr (Or.inr hjP))) hZne hzD (M.degree_two j hj)

theorem left_singleton_if_first_away (M : G.SingleNegativeChart A e W X) (i : Bool)
    (hF : M.first ∉ M.board.shore (.inl i)) :
    (M.board.shore (.inl i)).card = 1 := by
  classical
  let Z := M.board.shore (.inl i)
  let v := M.board.leftPort i 0
  let T := G.boundaryOn B Z
  let inc (j : Fin 3) : Incidence E := (M.board.link i j,M.board.bit i j)
  have hInj : Function.Injective inc := fun a b h => (M.board.link_injective (congrArg Prod.fst h)).2
  have hEvery (j : Fin 3) : M.board.leftPort i j = v := by
    by_cases h : j = 0
    · subst j; rfl
    · exact (M.left_ports_equal_if_first_away i j h hF).symm
  have hTD : 3 ≤ G.subgraphDegree T v := by
    let S := (Finset.univ : Finset (Fin 3)).image inc
    have hS : S.card = 3 := by rw [Finset.card_image_of_injective _ hInj,Finset.card_univ]; decide
    have hp : S ⊆ (T.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v) := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(M.board.mem_boundary_link_iff i j _).mpr (Or.inl rfl),Finset.mem_univ _⟩,hEvery j⟩
    rw [← hS]
    exact Finset.card_le_card hp
  have hTB : T ⊆ B := fun f hf => (G.mem_boundaryOn.mp hf).1
  have hEq : G.subgraphDegree T v = G.subgraphDegree B v := by
    have hB := M.bad.shrubbery.subcubic v
    have hBB := G.subgraphDegree_mono (show B ⊆ A from Finset.sdiff_subset) v
    have hBT := G.subgraphDegree_mono hTB v
    omega
  have hv : v ∈ Z := M.board.leftPort_mem i 0
  have hZsub : Z ⊆ {v} := by
    intro z hz
    by_contra h
    have hZConn := M.board.connected_shore M.core.connected M.core.bridgeless (.inl i)
    have hReach := G.reachable_of_connectedOn hZConn hz hv
    obtain ⟨f,hf⟩ := G.boundaryOn_nonempty_of_reachable hReach h (Finset.mem_singleton_self v)
    have hfM := (G.mem_boundaryOn.mp hf).1
    obtain ⟨b,hb⟩ := G.exists_crossIncidence hf
    have hEnd : G.vertex f b = v := Finset.mem_singleton.mp hb.2.1
    have hfB := (G.mem_edgesInside.mp hfM).1
    have hfT := G.endpoint_mem_of_same_subgraphDegree hTB hfB b (hEnd.symm ▸ hEq)
    have ⟨_,h₀,h₁⟩ := G.mem_edgesInside.mp hfM
    exact (G.mem_boundaryOn.mp hfT).2 (propext ⟨fun _ => h₁,fun _ => h₀⟩)
  have hs := Finset.Subset.antisymm hZsub (Finset.singleton_subset_iff.mpr hv)
  change Z.card = 1
  rw [hs,Finset.card_singleton]

theorem zero_right_singleton_if_first_away (M : G.SingleNegativeChart A e W X)
    (hF : M.first ∉ M.board.shore (.inr 0)) : (M.board.shore (.inr 0)).card = 1 := by
  apply M.right_ports_equal_imp_card_one
  by_contra hne
  have hcard : (G.boundaryOn B (M.board.shore (.inr 0))).card +
      (if M.first ∈ M.board.shore (.inr 0) then 1 else 0) +
      (if M.mark 0 ∈ M.board.shore (.inr 0) then 1 else 0) ≤ 3 := by
    rw [M.board.card_boundary_right,if_neg hF,if_pos (M.marks_mem 0)]
  obtain ⟨p,z,hz,hzD⟩ := M.degree_two_box_path (.inr 0) hne (fun h => hF h.1) hcard
    (M.board.right_incidence false 0) (M.board.right_incidence true 0)
  obtain ⟨P,_,hjP⟩ := M.exists_rect_through 0 1 _ (M.marks_mem 0) _ (M.marks_mem 1)
  let R : M.board.Rectangle 0 1 := {P with firstRight := p}
  have hne : z ≠ M.mark 1 := by
    intro h
    exact M.mark_not_other_box 1 (a := .inr 0) (by decide) (h ▸ p.confined z hz)
  exact M.no_rect_two_degreeTwo (by decide) R (Or.inl hF) (Or.inr (Or.inl hz))
    (Or.inr (Or.inr (Or.inr hjP))) hne hzD (M.degree_two 1 (by decide))

theorem other_right_singleton_if_first_away (M : G.SingleNegativeChart A e W X) (j : Fin 3)
    (hj : j ≠ 0) (hF : M.first ∉ M.board.shore (.inr j)) :
    (M.board.shore (.inr j)).card = 1 := by
  classical
  let Z := M.board.shore (.inr j)
  have h0 : M.mark 0 ∉ Z := M.mark_not_other_box 0 (fun h => hj (Sum.inr.inj h).symm)
  have hZX : Z ⊆ X := Finset.filter_subset _ _
  obtain ⟨hInside,hCount⟩ := G.core_shore_count M.first_ne hZX M.ports (fun h => hF h.1)
  have hCut : (G.boundaryOn A Z).card = 2 := by
    rw [hCount,if_neg hF,if_neg h0,M.board.card_boundary_right]
  have hZPos : G.BalancedOn (G.edgesInside A Z) := by
    rw [hInside]
    exact G.balancedOn_of_all_positive (fun f hf => M.core.positive f (G.mem_edgesInside.mp hf).1)
  have hBcut : (G.boundaryOn B Z).card = 2 := M.board.card_boundary_right j
  have hS := M.board.shore_ssubset (.inr j)
  have hRO := G.connectedOn_outside_of_two_cut M.core.inside M.core.connected M.core.bridgeless
    (M.board.shore_nonempty _) hS hBcut
  have hR := G.reachable_of_connectedOn hRO (Finset.mem_sdiff.mpr ⟨M.first_mem,hF⟩)
    (Finset.mem_sdiff.mpr ⟨M.mark_mem_core 0,h0⟩)
  obtain ⟨k,hk,hkj⟩ : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j := by
    fin_cases j
    · exact (hj rfl).elim
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  obtain ⟨P,hP,_⟩ := M.exists_rect_through 0 k _ (M.marks_mem 0) _ (M.marks_mem k)
  obtain ⟨C,Y,hC,hCir,hY,_,_,_,_,_⟩ := P.exists_circuit hk.symm
  have hCO : C ⊆ G.outsideSupport B Z := by
    intro f hf
    obtain ⟨_,h₀,h₁⟩ := G.mem_edgesInside.mp (hCir.inside hf)
    exact Finset.mem_filter.mpr ⟨hC hf,
      P.avoid_other_right hj hkj.symm ((hY _).mp h₀),
      P.avoid_other_right hj hkj.symm ((hY _).mp h₁)⟩
  obtain ⟨seg,hPV,_,hFseg,hPX⟩ := M.core.exists_series_path G M.bridges M.loopless
    M.first_mem (M.mark_mem_core 0) M.first_ne M.ports
  have hTheta := M.core.theta_outside_of_core_circuit_and_reachable G M.bad.shrubbery
    M.positive_other M.negative_mem M.negative M.loopless hZX hF h0 M.first_ne seg hPV hFseg hPX
    hCO hCir ((hY _).mpr (Or.inr (Or.inl hP))) M.second_degree hR
  change Z.card = 1
  by_contra hnot
  have hlarge : 2 ≤ Z.card := by
    have hn : 0 < Z.card := Finset.card_pos.mpr (M.board.shore_nonempty (.inr j))
    omega
  have hZD := M.no_cubic_with_theta_outside Z (lt_of_lt_of_le hS M.core.vertices) hlarge hCut hZPos hTheta
  have hpne : M.board.rightPort true j ≠ M.board.rightPort false j :=
    fun h => hnot (M.right_ports_equal_imp_card_one j h.symm)
  obtain ⟨Q,hQ,_⟩ := M.exists_rect_through 0 j _ (M.marks_mem 0) _ (M.marks_mem j)
  exact M.no_rect_two_degreeTwo hj Q (Or.inr hQ)
    (Or.inr (Or.inr (Or.inr Q.lastRight.walk.start_mem_vertices)))
    (Or.inr (Or.inr (Or.inr Q.lastRight.walk.end_mem_vertices))) hpne
    (hZD _ (M.board.rightPort_mem true j)) (hZD _ (M.board.rightPort_mem false j))

theorem no_all_singleton_rectangle (M : G.SingleNegativeChart A e W X) {j k : Fin 3} (hjk : j ≠ k)
    (hL : (M.board.shore (.inl false)).card = 1) (hR : (M.board.shore (.inl true)).card = 1)
    (hA : (M.board.shore (.inr j)).card = 1) (hB : (M.board.shore (.inr k)).card = 1) : False := by
  let H := M.board
  let P : H.Rectangle j k :=
    ⟨PathOn.nil (H.leftPort_mem false k)
      (K23On.eq_of_card_one hL (H.leftPort_mem false k) (H.leftPort_mem false j)),
    PathOn.nil (H.rightPort_mem false j)
      (K23On.eq_of_card_one hA (H.rightPort_mem false j) (H.rightPort_mem true j)),
    PathOn.nil (H.leftPort_mem true j)
      (K23On.eq_of_card_one hR (H.leftPort_mem true j) (H.leftPort_mem true k)),
    PathOn.nil (H.rightPort_mem true k)
      (K23On.eq_of_card_one hB (H.rightPort_mem true k) (H.rightPort_mem false k))⟩
  obtain ⟨C,Y,hC,hCir,_,hCard,_,_,_,_⟩ := P.exists_circuit hjk
  have h4 : C.card = 4 := by simpa [P] using hCard
  exact M.bad.shrubbery.no_balanced_four C Y (hC.trans Finset.sdiff_subset) hCir h4
    (G.balancedOn_of_all_positive (fun f hf => M.core.positive f (hC hf)))

theorem first_not_nonzero_right (M : G.SingleNegativeChart A e W X) {j : Fin 3} (hj : j ≠ 0) :
    M.first ∉ M.board.shore (.inr j) := by
  intro hF
  obtain ⟨k,hk,hkj⟩ : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j := by
    fin_cases j
    · exact (hj rfl).elim
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  exact M.no_all_singleton_rectangle hk.symm
    (M.left_singleton_if_first_away false (M.first_not_other_box hF (by simp)))
    (M.left_singleton_if_first_away true (M.first_not_other_box hF (by simp)))
    (M.zero_right_singleton_if_first_away (M.first_not_other_box hF (by simpa)))
    (M.other_right_singleton_if_first_away k hk (M.first_not_other_box hF (by simpa using hkj.symm)))

theorem first_in_left (M : G.SingleNegativeChart A e W X) :
    ∃ i : Bool, M.first ∈ M.board.shore (.inl i) := by
  by_contra! h
  have h₁ : (M.board.shore (.inr 1)).card = 1 :=
    M.other_right_singleton_if_first_away 1 (by decide) (M.first_not_nonzero_right (by decide))
  have h₂ : (M.board.shore (.inr 2)).card = 1 :=
    M.other_right_singleton_if_first_away 2 (by decide) (M.first_not_nonzero_right (by decide))
  exact M.no_all_singleton_rectangle (j := 1) (k := 2) (by decide)
    (M.left_singleton_if_first_away false (h false)) (M.left_singleton_if_first_away true (h true)) h₁ h₂

end SingleNegativeChart

end Flow8.SignedGraph

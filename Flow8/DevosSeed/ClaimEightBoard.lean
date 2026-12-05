import Flow8.DevosSeed.ClaimEightChecks
import Flow8.DevosSeed.ClaimEightTwoCut
import Flow8.DevosSeed.ClaimEightEar
import Flow8.DevosSeed.ClaimThreeTheta

/-! The marked K₂,₃ chart for Claim 8 and its basic substitutions. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage
open scoped BigOperators

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

structure SingleNegativeChart (A : Finset E) (e : E) (W X : Finset V) where
  core : G.SingleNegativeCore A e W X
  board : G.K23On (A \ G.seriesClass A e) X
  bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0)
  bridges : G.BridgelessOn A
  loopless : ∀ f ∈ A, G.vertex f false ≠ G.vertex f true
  negative_mem : e ∈ A
  negative : G.negative e
  positive_other : ∀ f ∈ A, f ≠ e → ¬ G.negative f
  two_connected : TwoConnected ((G.underlyingOn (↑(A \ G.seriesClass A e) : Set E)).induce (↑X : Set V))
  first : V
  first_mem : first ∈ X
  mark : Fin 3 → V
  marks_mem : ∀ j, mark j ∈ board.shore (.inr j)
  first_ne : first ≠ mark 0
  ports : ∀ v ∈ X, G.subgraphDegree (G.seriesClass A e) v =
    if v = first ∨ v = mark 0 then 1 else 0
  second_degree : G.subgraphDegree (A \ G.seriesClass A e) (mark 0) = 2
  degree_two : ∀ j, j ≠ 0 → G.subgraphDegree A (mark j) = 2
  no_cubic_with_theta_outside : ∀ Z ⊂ W, 2 ≤ Z.card → (G.boundaryOn A Z).card = 2 →
    G.BalancedOn (G.edgesInside A Z) → G.UnbalancedThetaOn (G.outsideSupport A Z) →
    ∀ v ∈ Z, G.subgraphDegree A v = 2

namespace K23On

variable {G} {B : Finset E} {X : Finset V}

theorem boundary_right_pair (H : G.K23On B X) (j : Fin 3) :
    G.boundaryOn B (H.shore (.inr j)) = {H.link false j,H.link true j} := by
  rw [H.boundary_right]
  ext f
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

structure Rectangle (H : G.K23On B X) (j k : Fin 3) where
  leftFalse : G.PathOn B (H.shore (.inl false)) (H.leftPort false k) (H.leftPort false j)
  firstRight : G.PathOn B (H.shore (.inr j)) (H.rightPort false j) (H.rightPort true j)
  leftTrue : G.PathOn B (H.shore (.inl true)) (H.leftPort true j) (H.leftPort true k)
  lastRight : G.PathOn B (H.shore (.inr k)) (H.rightPort true k) (H.rightPort false k)

abbrev Rectangle.Used {H : G.K23On B X} {j k : Fin 3} (P : H.Rectangle j k) (v : V) : Prop :=
  v ∈ P.leftFalse.walk.vertices ∨ v ∈ P.firstRight.walk.vertices ∨
    v ∈ P.leftTrue.walk.vertices ∨ v ∈ P.lastRight.walk.vertices

theorem Rectangle.exists_circuit {H : G.K23On B X} {j k : Fin 3}
    (P : H.Rectangle j k) (hjk : j ≠ k) :
    ∃ C Y, C ⊆ B ∧ G.CircuitOn C Y ∧ (∀ v, v ∈ Y ↔ P.Used v) ∧
      C.card = 4 + P.leftFalse.walk.edges.length + P.firstRight.walk.edges.length +
        P.leftTrue.walk.edges.length + P.lastRight.walk.edges.length ∧
      H.link false j ∈ C ∧ H.link true j ∈ C ∧ H.link true k ∈ C ∧ H.link false k ∈ C :=
  H.circuit_four_paths hjk P.leftFalse P.firstRight P.leftTrue P.lastRight

theorem Rectangle.avoid_other_right {H : G.K23On B X} {j k l : Fin 3} (P : H.Rectangle j k)
    (hlj : l ≠ j) (hlk : l ≠ k) {v : V} (hv : P.Used v) : v ∉ H.shore (.inr l) := by
  intro hh
  rcases hv with h | h | h | h
  · exact Finset.disjoint_left.mp (H.disjoint_shores (by simp)) (P.leftFalse.confined _ h) hh
  · exact Finset.disjoint_left.mp (H.disjoint_shores (by simpa using hlj.symm))
      (P.firstRight.confined _ h) hh
  · exact Finset.disjoint_left.mp (H.disjoint_shores (by simp)) (P.leftTrue.confined _ h) hh
  · exact Finset.disjoint_left.mp (H.disjoint_shores (by simpa using hlk.symm))
      (P.lastRight.confined _ h) hh

end K23On

namespace SingleNegativeChart

variable {G} {A : Finset E} {e : E} {W X : Finset V}

local notation "F" => G.seriesClass A e
local notation "B" => A \ F

theorem mark_mem_core (M : G.SingleNegativeChart A e W X) (j : Fin 3) : M.mark j ∈ X :=
  (M.board.mem_shore.mp (M.marks_mem j)).1

theorem marks_inj (M : G.SingleNegativeChart A e W X) : Function.Injective M.mark :=
  fun i j h => Sum.inr.inj ((M.board.mem_shore.mp (M.marks_mem i)).2.symm.trans
    ((congrArg M.board.box h).trans (M.board.mem_shore.mp (M.marks_mem j)).2))

theorem right_path_through (M : G.SingleNegativeChart A e W X) (j : Fin 3)
    (v : V) (hv : v ∈ M.board.shore (.inr j)) :
    ∃ p : G.PathOn B (M.board.shore (.inr j))
      (M.board.rightPort false j) (M.board.rightPort true j), v ∈ p.walk.vertices :=
  PathOn.exists_through_two_cut G M.two_connected (M.board.shore_ssubset _)
    (M.board.connected_shore M.core.connected M.core.bridgeless _)
    (M.board.boundary_right_pair j) v hv (M.board.rightPort_mem false j) (M.board.rightPort_mem true j)

theorem exists_rect_through (M : G.SingleNegativeChart A e W X) (j k : Fin 3)
    (v : V) (hv : v ∈ M.board.shore (.inr j))
    (w : V) (hw : w ∈ M.board.shore (.inr k)) :
    ∃ P : M.board.Rectangle j k, v ∈ P.firstRight.walk.vertices ∧ w ∈ P.lastRight.walk.vertices := by
  obtain ⟨pL⟩ := PathOn.exists_of_connected G
    (M.board.connected_shore M.core.connected M.core.bridgeless (.inl false))
    (M.board.leftPort_mem false k) (M.board.leftPort_mem false j)
  obtain ⟨pR⟩ := PathOn.exists_of_connected G
    (M.board.connected_shore M.core.connected M.core.bridgeless (.inl true))
    (M.board.leftPort_mem true j) (M.board.leftPort_mem true k)
  obtain ⟨q,hq⟩ := M.right_path_through j v hv
  obtain ⟨t,ht⟩ := M.right_path_through k w hw
  exact ⟨⟨pL,q,pR,t.reverse⟩,hq,by simpa [PathOn.reverse] using ht⟩

theorem no_rect_two_degreeTwo (M : G.SingleNegativeChart A e W X) {j : Fin 3} (hj : j ≠ 0)
    (P : M.board.Rectangle 0 j)
    (hFirst : M.first ∉ M.board.shore (.inr 0) ∨ M.mark 0 ∈ P.firstRight.walk.vertices)
    {v w : V} (hv : P.Used v) (hw : P.Used w) (hne : v ≠ w)
    (hvD : G.subgraphDegree A v = 2) (hwD : G.subgraphDegree A w = 2) : False := by
  classical
  obtain ⟨C,Y,hC,hCir,hY,_,h₀,h₁,_,_⟩ := P.exists_circuit hj.symm
  rcases hFirst with hF | hM
  · have hHit : G.boundaryOn B (M.board.shore (.inr 0)) ⊆ C := by
      rw [M.board.boundary_right_pair]
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact h₀
      · rcases Finset.mem_singleton.mp hf with rfl
        exact h₁
    have hOne := G.sum_series_degree_eq_terminal_count M.first_ne
      (show M.board.shore (.inr 0) ⊆ X from Finset.filter_subset _ _) M.ports
    rw [if_neg hF,if_pos (M.marks_mem 0),zero_add] at hOne
    have hBal := G.balanced_outside_of_cut_hit_series_core M.positive_other hCir hHit hOne
    exact M.bad.no_positive_circuit_two_degreeTwo_of_balanced_outside G (hC.trans Finset.sdiff_subset)
      hCir (fun f hf => M.core.positive f (hC hf)) hBal ((hY _).mpr hv) ((hY _).mpr hw) hne hvD hwD
  · have hPort : G.subgraphDegree F (M.mark 0) = 1 := by
      rw [M.ports _ (M.mark_mem_core 0),if_pos (Or.inr rfl)]
    exact M.bad.no_core_circuit_through_port_and_two_degreeTwo G M.core M.positive_other hC hCir
      ((hY _).mpr (Or.inr (Or.inl hM))) hPort ((hY _).mpr hv) ((hY _).mpr hw) hne hvD hwD

/-- Choose a degree-two vertex on an internal route between distinct
ports in any box whose original boundary still has size at most three. -/
theorem degree_two_box_path (M : G.SingleNegativeChart A e W X) (a : Box) {x y : V}
    (hxy : x ≠ y) (hNotBoth : ¬ (M.first ∈ M.board.shore a ∧ M.mark 0 ∈ M.board.shore a))
    (hcard : (G.boundaryOn B (M.board.shore a)).card +
      (if M.first ∈ M.board.shore a then 1 else 0) + (if M.mark 0 ∈ M.board.shore a then 1 else 0) ≤ 3)
    (hx : ∃ f b, f ∈ G.boundaryOn B (M.board.shore a) ∧
      G.vertex f b ∈ M.board.shore a ∧ G.vertex f b = x)
    (hy : ∃ f b, f ∈ G.boundaryOn B (M.board.shore a) ∧
      G.vertex f b ∈ M.board.shore a ∧ G.vertex f b = y) :
    ∃ p : G.PathOn B (M.board.shore a) x y,
      ∃ z ∈ p.walk.vertices, G.subgraphDegree A z = 2 := by
  classical
  let Z := M.board.shore a
  have hZX : Z ⊆ X := Finset.filter_subset _ _
  obtain ⟨hInside,hCount⟩ := G.core_shore_count M.first_ne hZX M.ports hNotBoth
  have hConn := M.board.connected_shore M.core.connected M.core.bridgeless a
  change G.ConnectedOn (G.edgesInside B Z) Z at hConn
  have hXpos : G.BalancedOn (G.edgesInside A Z) := by
    rw [hInside]
    exact G.balancedOn_of_all_positive (fun f hf => M.core.positive f (G.mem_edgesInside.mp hf).1)
  have crosses {v : V} (h : ∃ f b, f ∈ G.boundaryOn B Z ∧ G.vertex f b ∈ Z ∧ G.vertex f b = v) :
      ∃ f b, G.CrossIncidence A Z f b ∧ G.vertex f b = v := by
    obtain ⟨f,b,hf,hIn,hEq⟩ := h
    obtain ⟨hfB,hCross⟩ := G.mem_boundaryOn.mp hf
    have hnot : G.vertex f (!b) ∉ Z := by
      intro hh
      apply hCross
      cases b
      · exact propext ⟨fun _ => hh,fun _ => hIn⟩
      · exact propext ⟨fun _ => hIn,fun _ => hh⟩
    exact ⟨f,b,⟨(Finset.mem_sdiff.mp hfB).1,hIn,hnot⟩,hEq⟩
  have hCut : (G.boundaryOn A Z).card ≤ 3 := hCount.trans_le hcard
  obtain ⟨p,hPV,_,hp,z,hvz,hz⟩ := G.exists_degreeTwo_path_of_balanced_shore M.bad.shrubbery M.bridges
    Z (hInside.symm ▸ hConn) hXpos hCut x y hxy (crosses hx) (crosses hy)
  have hp' (f : E) (hf : f ∈ p.edges) : f ∈ G.edgesInside B Z := hInside ▸ hp f hf
  refine ⟨⟨p,hPV,fun f hf => (G.mem_edgesInside.mp (hp' f hf)).1,?_⟩,z,hvz,hz⟩
  intro v hv
  obtain ⟨f,hf,b,hEq⟩ := p.exists_incidence_of_mem_vertices_of_ne_nil
    (p.edges_ne_nil_of_endpoints_ne hxy) hv
  have he := (G.mem_edgesInside.mp (hp' f hf)).2
  exact hEq ▸ (by cases b; exact he.1; exact he.2)

end SingleNegativeChart

end Flow8.SignedGraph

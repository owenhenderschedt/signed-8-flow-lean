import Flow8.DevosSeed.LLZInput
import Flow8.DevosSeed.STGraph
import GraphMinor.GM13.Section8
import GraphMinor.GM09.Basic

/-! Apply the kernel-checked rural-division theorem to the two-pair
obstruction, using the terminal ordering `a₀,a₁,b₀,b₁`. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Set GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM13
open Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

private def fourIndex (i : Fin 4) : Fin 2 × Bool :=
  (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, decide (2 ≤ i.val))

private theorem fourIndex_injective : Function.Injective fourIndex := by decide

/-- Four terminal positions, with the two pairs opposite. -/
def fourSeat (T : PairTerminals V 2) : Fin 4 → V := T ∘ fourIndex

private theorem fourSeat_list_nodup (T : PairTerminals V 2) (hT : Function.Injective T) :
    (List.ofFn (fourSeat T)).Nodup :=
  List.nodup_ofFn.mpr (hT.comp fourIndex_injective)

private theorem fourSeat_list_nonempty (T : PairTerminals V 2) :
    List.ofFn (fourSeat T) ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

/-- The four-terminal society for Robertson–Seymour's cross theorem. -/
noncomputable def fourSociety (A : Finset E) (T : PairTerminals V 2) (hT : Function.Injective T)
    [Finite V] : Society V E where
  G := G.graphMinorOn A
  Ω := CyclicPerm.ofNodupList (List.ofFn (fourSeat T)) (fourSeat_list_nodup T hT) (fourSeat_list_nonempty T)
  finite_V := G.graphMinorOn_vertexSet A ▸ Set.finite_univ
  finite_E := G.graphMinorOn_edgeSet A ▸ A.finite_toSet
  bar_subset := by simp only [G.graphMinorOn_vertexSet]; exact Set.subset_univ _

@[simp] theorem fourSociety_graph (A : Finset E) (T : PairTerminals V 2) (hT : Function.Injective T)
    [Finite V] : (fourSociety G A T hT).G = G.graphMinorOn A := rfl

@[simp] theorem fourSociety_bar (A : Finset E) (T : PairTerminals V 2) (hT : Function.Injective T)
    [Finite V] : (fourSociety G A T hT).Ω.bar = Set.range T := by
  classical
  change (CyclicPerm.ofNodupList (List.ofFn (fourSeat T)) (fourSeat_list_nodup T hT)
    (fourSeat_list_nonempty T)).bar = _
  rw [CyclicPerm.ofNodupList_bar]
  ext v
  change v ∈ List.ofFn (fourSeat T) ↔ v ∈ Set.range T
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fourIndex i,rfl⟩
  · rintro ⟨i,rfl⟩
    have hs : Function.Surjective fourIndex := by decide
    obtain ⟨j,rfl⟩ := hs i
    exact ⟨j,rfl⟩

private theorem no_two_pairs_of_cross_sorted [Finite V]
    {A : Finset E} {T : PairTerminals V 2} (hT : Function.Injective T)
    {a b c d : Fin 4} (hab : a < b) (hcd : c < d)
    {P Q : Graph V E} (hp : IsGraphPathWithEnds (G.graphMinorOn A) P (fourSeat T a) (fourSeat T b))
    (hq : IsGraphPathWithEnds (G.graphMinorOn A) Q (fourSeat T c) (fourSeat T d))
    (hDisj : Disjoint P.vertexSet Q.vertexSet)
    (hCross : (fourSociety G A T hT).Ω.Crosses (fourSeat T a) (fourSeat T b) (fourSeat T c) (fourSeat T d)) :
    HasWeakTwoLinks G A T := by
  classical
  let L := List.ofFn (fourSeat T)
  have hb : b.val < L.length := by simpa [L] using b.isLt
  have hd : d.val < L.length := by simpa [L] using d.isLt
  have hc' := (CyclicPerm.ofNodupList_crosses_iff L (fourSeat_list_nodup T hT)
    (fourSeat_list_nonempty T) hab hb hcd hd)
  simp only [L,List.getElem_ofFn] at hc'
  have hC := hc'.mp hCross
  have hSeq : (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨ (c = 0 ∧ d = 2 ∧ a = 1 ∧ b = 3) := by
    rcases hC with h | h
    · left
      refine ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩
    · right
      refine ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩
  obtain ⟨hPG,p,hpN,_,hpE⟩ := hp
  obtain ⟨hQG,q,hqN,_,hqE⟩ := hq
  obtain ⟨p',hp'⟩ := G.graphMinorOn_actualWalk hPG p
  obtain ⟨q',hq'⟩ := G.graphMinorOn_actualWalk hQG q
  have hpA : ∀ e ∈ p'.edges, e ∈ A := by
    rw [hp'.1]
    exact fun e he => hPG.edgeSet_mono (hpE.symm ▸ he)
  have hqA : ∀ e ∈ q'.edges, e ∈ A := by
    rw [hq'.1]
    exact fun e he => hQG.edgeSet_mono (hqE.symm ▸ he)
  have hD' : ∀ e ∈ p'.edges, e ∉ q'.edges := by
    intro e hpe hqe
    have hPe : e ∈ P.edgeSet := hpE.symm ▸ (hp'.1 ▸ hpe)
    have hQe : e ∈ Q.edgeSet := hqE.symm ▸ (hq'.1 ▸ hqe)
    obtain ⟨u,v,hl⟩ := P.exists_isLink_of_mem_edgeSet hPe
    obtain ⟨x,y,hl'⟩ := Q.exists_isLink_of_mem_edgeSet hQe
    have hlink : (G.graphMinorOn A).IsLink e u v := hl.mono hPG
    have hlink' : (G.graphMinorOn A).IsLink e x y := hl'.mono hQG
    rcases hlink.inc_left.eq_or_eq_of_isLink hlink' with rfl | rfl
    · exact Set.disjoint_left.mp hDisj hl.left_mem hl'.left_mem
    · exact Set.disjoint_left.mp hDisj hl.left_mem hl'.right_mem
  have hpN' : p'.edges.Nodup := hp'.1.symm ▸ hpN.edges_nodup
  have hqN' : q'.edges.Nodup := hq'.1.symm ▸ hqN.edges_nodup
  rcases hSeq with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨0,1,by decide,p',q',hpN',hqN',hpA,hqA,hD'⟩
  · exact ⟨1,0,by decide,p',q',hpN',hqN',hpA,hqA,hD'⟩

/-- A cross in this four-mark society would be two weak links with
identical concrete edge labels. -/
theorem fourSociety_no_cross [Finite V]
    {A : Finset E} {T : PairTerminals V 2} (hT : Function.Injective T)
    (hNo : ¬ HasWeakTwoLinks G A T) : ¬ HasCross (fourSociety G A T hT) := by
  intro hc
  obtain ⟨P,Q,hPQ,s,t,u,v,hs,ht,hCross⟩ := hc
  let S := fourSociety G A T hT
  have hSeat : ∀ {x : V}, x ∈ S.Ω.bar → ∃ i, fourSeat T i = x := by
    intro x hx
    simpa only [S,fourSociety,CyclicPerm.ofNodupList_bar,Set.mem_setOf_eq,List.mem_ofFn] using hx
  obtain ⟨a,rfl⟩ := hSeat hs.2.2.1
  obtain ⟨b,rfl⟩ := hSeat hs.2.2.2
  obtain ⟨c,rfl⟩ := hSeat ht.2.2.1
  obtain ⟨d,rfl⟩ := hSeat ht.2.2.2
  have hab : a ≠ b := fun e => hs.2.1 (congrArg (fourSeat T) e)
  have hcd : c ≠ d := fun e => ht.2.1 (congrArg (fourSeat T) e)
  apply hNo
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hcd with hcd | hcd
  · exact no_two_pairs_of_cross_sorted G hT hab hcd hs.1 ht.1 hPQ hCross
  · exact no_two_pairs_of_cross_sorted G hT hab hcd hs.1 ht.1.symm hPQ hCross.swap_right
  · exact no_two_pairs_of_cross_sorted G hT hab hcd hs.1.symm ht.1 hPQ hCross.swap_left
  · exact no_two_pairs_of_cross_sorted G hT hab hcd hs.1.symm ht.1.symm hPQ hCross.swap_left.swap_right

theorem fourSociety_exists_ruralDivision [Finite V]
    {A : Finset E} {T : PairTerminals V 2} (hT : Function.Injective T)
    (hNo : ¬ HasWeakTwoLinks G A T) :
    ∃ 𝒜 : Set (Graph V E), IsRuralDivision (fourSociety G A T hT) 𝒜 := by
  rcases theorem_8_6_proof (fourSociety G A T hT) with hc | hr
  · exact ((fourSociety_no_cross G hT hNo) hc.2).elim
  · exact hr.2

end Flow8.DevosSeed.LinkageObstruction

import Flow8.DevosSeed.LLZRestoredDegree
import Flow8.DevosSeed.SubdivisionDegree

/-! Restoring a positive bridge in a contracted fibre is an edge
subdivision: exactly one old incidence moves to the fresh midpoint. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem restoreBridgeCover {A B F : Finset E} {e : E}
    (he : e ∈ B) (hA : B ∪ F = A) (hBF : Disjoint B F) :
    B.erase e ∪ insert e F = A ∧ Disjoint (B.erase e) (insert e F) := by
  constructor
  · rw [← hA]
    ext f
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    by_cases hf : f = e
    · subst f
      simp [he]
    · simp [hf]
  · apply Finset.disjoint_left.mpr
    intro f hf hF
    obtain ⟨hne,hfB⟩ := Finset.mem_erase.mp hf
    exact Finset.disjoint_left.mp hBF hfB ((Finset.mem_insert.mp hF).resolve_left hne)

theorem forgetRestored_eq_iff_split {B : Finset E} {e : E} (he : e ∈ B)
    (c : Bool) (x y : G.supportComponent (B.erase e)) :
    let q := G.supportComponentOf (B.erase e)
    let m := q (G.vertex e c)
    let k := q (G.vertex e (!c))
    G.forgetRestored B e x = G.forgetRestored B e y ↔
      x = y ∨ (x = m ∧ y = k) ∨ (x = k ∧ y = m) := by
  induction x using ConnectedComponent.ind with
  | h x =>
    induction y using ConnectedComponent.ind with
    | h y =>
      rcases c with _ | _
      · exact G.component_old_eq_iff_split he x y
      · exact (G.component_old_eq_iff_split he x y).trans (or_congr Iff.rfl or_comm)

theorem restoreBridgeSubdivision
    {A B F : Finset E} {e : E} (he : e ∈ B) (hA : B ∪ F = A) (hBF : Disjoint B F)
    (hF : ∀ f ∈ F, G.supportComponentOf B (G.vertex f false) ≠ G.supportComponentOf B (G.vertex f true))
    (hBr : G.BridgelessOn A)
    (hBridge : ¬ (G.underlyingOn (↑(B.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true))
    (hMax : ∀ v, (G.supportQuotient B F).subgraphDegree Finset.univ v ≤ 3)
    (hPos : ¬ G.negative e) :
    Nonempty ((G.supportQuotient B F).EdgeSubdivision (G.supportQuotient (B.erase e) (insert e F))) := by
  classical
  let J := B.erase e
  let U := insert e F
  let V₀ := G.supportComponent B
  let V₁ := G.supportComponent J
  let G₀ := G.supportQuotient B F
  let G₁ := G.supportQuotient J U
  let q₀ := G.supportComponentOf B
  let q := G.supportComponentOf J
  let φ := G.forgetRestored B e
  obtain ⟨_,c,d,hPort⟩ := G.restored_bridge_subdivision_counts he hA hBF hF hBr hBridge hMax
  let m := q (G.vertex e c)
  let k := q (G.vertex e (!c))
  have hAB : q (G.vertex e false) ≠ q (G.vertex e true) :=
    fun h => hBridge (ConnectedComponent.exact h)
  have hmK : m ≠ k := by
    cases c
    · exact hAB
    · exact hAB.symm
  have hφ : φ m = φ k := G.supportComponent_edge B e he c
  have hPair (x y : V₁) : φ x = φ y ↔ x = y ∨ (x = m ∧ y = k) ∨ (x = k ∧ y = m) :=
    G.forgetRestored_eq_iff_split he c x y
  let kept := {w : V₁ // w ≠ m}
  let forget : kept → V₀ := fun w => φ w.val
  have forget_inj : Function.Injective forget := by
    intro x y h
    apply Subtype.ext
    rcases (hPair x.val y.val).mp h with h | ⟨h,_⟩ | ⟨_,h⟩
    · exact h
    · exact (x.property h).elim
    · exact (y.property h).elim
  have forget_surj : Function.Surjective forget := by
    intro v
    induction v using ConnectedComponent.ind with
    | h x =>
      by_cases hx : q x = m
      · exact ⟨⟨k,hmK.symm⟩,hφ.symm.trans (congrArg φ hx.symm)⟩
      · exact ⟨⟨q x,hx⟩,rfl⟩
  let inv := (Equiv.ofBijective forget ⟨forget_inj,forget_surj⟩).symm
  let ve : V₀ ↪ V₁ := inv.toEmbedding.trans (Function.Embedding.subtype _)
  have hKept (v : V₀) : ve v ≠ m := (inv v).property
  have hInv (w : V₁) (hw : w ≠ m) : ve (φ w) = w := by
    have heq : inv (forget ⟨w,hw⟩) = (⟨w,hw⟩ : kept) := inv.apply_symm_apply ⟨w,hw⟩
    exact congrArg Subtype.val heq
  let ee : ↥F ↪ ↥U :=
    ⟨fun f => ⟨f.val,Finset.mem_insert_of_mem f.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun f : ↥U => f.val) h)⟩
  let ex : ↥U := ⟨e,Finset.mem_insert_self ..⟩
  have heF : e ∉ F := fun h => Finset.disjoint_left.mp hBF he h
  have hFresh (f : ↥F) : ee f ≠ ex := by
    intro h
    have hEq : f.val = e := congrArg (fun g : ↥U => g.val) h
    exact heF (hEq ▸ f.property)
  have hEC (f : ↥U) : f = ex ∨ ∃ g, ee g = f := by
    rcases Finset.mem_insert.mp f.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨⟨f.val,h⟩,rfl⟩
  have hd : d ∈ G.quotientPorts J F m := by
    change G.quotientPorts J F m = {d} at hPort
    rw [hPort]
    exact Finset.mem_singleton_self _
  obtain ⟨hdF,hdAt⟩ := G.mem_quotientPorts.mp hd
  let cut : ↥F := ⟨d.1,hdF⟩
  let side := d.2
  have hAt : q (G.vertex cut.val side) = m := hdAt
  have hOld (f : ↥F) (b : Bool) :
      G₁.vertex (ee f) b = if f = cut ∧ b = side then m else ve (G₀.vertex f b) := by
    by_cases hh : f = cut ∧ b = side
    · rw [if_pos hh,hh.1,hh.2]
      exact hAt
    · rw [if_neg hh]
      have hNe : q (G.vertex f.val b) ≠ m := by
        intro h
        have hd' : (f.val,b) ∈ G.quotientPorts J F m := G.mem_quotientPorts.mpr ⟨f.property,h⟩
        rw [hPort,Finset.mem_singleton] at hd'
        exact hh ⟨Subtype.ext (congrArg Prod.fst hd'),congrArg Prod.snd hd'⟩
      exact (hInv _ hNe).symm
  have hExKeep : G₁.vertex ex (!c) = ve (G₀.vertex cut side) := by
    change k = ve (q₀ (G.vertex cut.val side))
    have hVk : φ k = q₀ (G.vertex cut.val side) := hφ.symm.trans (congrArg φ hAt.symm)
    rw [← hVk]
    exact (hInv k hmK.symm).symm
  have hExMid : G₁.vertex ex (!(!c)) = m := by
    change q (G.vertex e (!(!c))) = q (G.vertex e c)
    simp
  have hMid : G₁.degree m = 2 := by
    have h := G.insert_cut_edge_degree (J := J) heF hAB c
    change G₁.subgraphDegree Finset.univ m = _ at h
    rw [G₁.subgraphDegree_univ,hPort,Finset.card_singleton] at h
    exact h
  refine ⟨{
    vert := ve
    edge := ee
    cut := cut
    side := side
    mid := m
    extra := ex
    extraSide := !c
    mid_fresh := hKept
    extra_fresh := hFresh
    vert_cover := ?_
    edge_cover := hEC
    old_end := hOld
    extra_end_old := hExKeep
    extra_end_mid := hExMid
    old_sign := fun _ _ => rfl
    extra_positive := hPos
    degree_keep := G₀.degree_keep_of_subdivision G₁ ve ee cut side m ex (!c)
      hKept hFresh hEC hOld hExKeep hExMid
    degree_mid := hMid }⟩
  intro w
  by_cases hw : w = m
  · exact Or.inl hw
  · exact Or.inr ⟨φ w,hInv w hw⟩

end Flow8.SignedGraph

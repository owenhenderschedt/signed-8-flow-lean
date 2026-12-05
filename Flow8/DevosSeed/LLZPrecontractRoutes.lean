import Flow8.DevosSeed.LLZContraction
import Flow8.DevosSeed.LLZCoreDegree

/-! Linkage transfers through a contraction of positive edges. The
lift retains edge signs and the relevant selected support. -/
namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false
universe u
variable {V E W : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype W] [DecidableEq W]
variable {G : SignedGraph V E}

theorem SupportContraction.weakPositiveLinks_of_vertexDisjointTwoLinks
    {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R)
    (hPos : ∀ e ∈ A, e ∉ R → ¬ G.negative e)
    {k : ℕ} {T : PairTerminals V k}
    (hLinks : HasVertexDisjointTwoLinks (quotientBy G owner R)
      ((quotientBy G owner R).positiveOn Finset.univ) (owner ∘ T)) :
    HasWeakTwoLinks G (G.positiveOn A) T := by
  classical
  let Q := quotientBy G owner R
  obtain ⟨i,j,hij,p,q,hpPos,hqPos,hDis⟩ := hLinks
  obtain ⟨p',hp⟩ := h.exists_lift_walk p (T (i,false)) (T (i,true)) rfl rfl
  obtain ⟨q',hq⟩ := h.exists_lift_walk q (T (j,false)) (T (j,true)) rfl rfl
  have hLift (e : E) (he : e ∈ A ∧ e ∉ R ∨ ∃ d : ↥R, ¬ Q.negative d ∧ d.val = e) :
      e ∈ G.positiveOn A := by
    rcases he with ⟨hA,hOut⟩ | ⟨d,hd,rfl⟩
    · exact G.mem_positiveOn.mpr ⟨hA,hPos e hA hOut⟩
    · exact G.mem_positiveOn.mpr ⟨h.retained_subset d.property,hd⟩
  have hpA : p'.edges.toFinset ⊆ G.positiveOn A := by
    intro e he
    apply hLift
    rcases (hp e (List.mem_toFinset.mp he)).1 with hDel | ⟨d,hd,heq⟩
    · exact Or.inl hDel
    · exact Or.inr ⟨d,(Q.mem_positiveOn.mp (hpPos d hd)).2,heq⟩
  have hqA : q'.edges.toFinset ⊆ G.positiveOn A := by
    intro e he
    apply hLift
    rcases (hq e (List.mem_toFinset.mp he)).1 with hDel | ⟨d,hd,heq⟩
    · exact Or.inl hDel
    · exact Or.inr ⟨d,(Q.mem_positiveOn.mp (hqPos d hd)).2,heq⟩
  have hEdges : ∀ e ∈ p'.edges, e ∉ q'.edges := by
    intro e heP heQ
    exact hDis (owner (G.vertex e false)) ((hp e heP).2 false) ((hq e heQ).2 false)
  obtain ⟨pp,_,hppD,hpp⟩ := G.exists_actual_path_of_reachable p'.edges.toFinset
    (G.reachable_of_actualWalk _ p' (fun e he => List.mem_toFinset.mpr he))
  obtain ⟨qq,_,hqqD,hqq⟩ := G.exists_actual_path_of_reachable q'.edges.toFinset
    (G.reachable_of_actualWalk _ q' (fun e he => List.mem_toFinset.mpr he))
  exact ⟨i,j,hij,pp,qq,hppD,hqqD,
    fun e he => hpA (hpp e he), fun e he => hqA (hqq e he),
    fun e he hQ => hEdges e (List.mem_toFinset.mp (hpp e he)) (List.mem_toFinset.mp (hqq e hQ))⟩

end Flow8.DevosSeed.LinkageObstruction

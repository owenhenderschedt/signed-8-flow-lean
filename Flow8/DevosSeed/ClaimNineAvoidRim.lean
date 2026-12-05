import Flow8.DevosSeed.ClaimNineAvoid
import Flow8.DevosSeed.SignedRim

/-! Instantiate the avoidance certificate for the signed rim used by
the quotient structural endgame. -/

namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {k : ℕ} (S : SignedRim G A k)

noncomputable def oddLink (i : Fin k) : S.rim.OddLink A (S.pos (i,false)) (S.pos (i,true)) where
  walk := S.link i
  nodup := S.link_simple i
  supported := S.link_in i
  off_edges := S.link_off_rim i
  off_vertices := by
    intro v hv hR
    by_contra! h
    exact S.link_interior_off_rim i v hv h.1 h.2 hR
  one_negative := by
    classical
    obtain ⟨e,he,hN,hOnly⟩ := S.link_negative i
    have hExact : (S.link i).edges.toFinset.filter G.negative = {e} := by
      ext f
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
      refine ⟨fun h => hOnly f h.1 h.2,?_⟩
      rintro rfl
      exact ⟨he,hN⟩
    simp [negCount,hExact]

include S in
theorem avoid_degree_two (hk : 2 ≤ k)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) {z : V} (hz : G.subgraphDegree A z = 2) :
    Nonempty (G.AvoidingCircuitCertificate A z) := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hne : i ≠ j := by
    intro h
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have pair_ne (t : Fin k) : S.pos (t,false) ≠ S.pos (t,true) :=
    fun h => Bool.false_ne_true (congrArg Prod.snd (S.pos_inj h))
  have diff_ne (b c : Bool) : S.pos (j,b) ≠ S.pos (i,c) :=
    fun h => hne (congrArg Prod.fst (S.pos_inj h)).symm
  exact S.rim.avoid_degree_two_with_crossed_links (S.oddLink i) (S.oddLink j) (pair_ne i) (pair_ne j)
    (diff_ne false false) (diff_ne false true) (diff_ne true false) (diff_ne true true)
    (S.alternate i j hne) S.rim_in S.rim_positive hMax (S.link_interior_disjoint i j hne) hz

end Flow8.DevosSeed.LinkageObstruction.SignedRim

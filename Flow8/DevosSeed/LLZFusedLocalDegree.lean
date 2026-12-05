import Flow8.DevosSeed.LLZTwoExterior
import Flow8.DevosSeed.LLZFiberConnectivity

/-! When a new terminal and an old terminal are fused in a degree-two
quotient vertex, its bridge-free fibre has four distinct local marks.
The marks have degree two for the local two-pair theorem. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor.FusedExterior

open Flow8.SignedGraph
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T} {j : Fin m} {c d : Bool} (D : M.FusedExterior j c d)

noncomputable abbrev localGraph (D : M.FusedExterior j c d) :=
  G.fiberGraph M.contraction D.origin

private theorem mark_ne_port
    (hMin : ∀ u, 2 ≤ D.localGraph.degree u)
    {w : V} (hw : G.subgraphDegree A w = 2)
    (e : ↥M.retained) (b : Bool) (he : M.owner (G.vertex e.val b) = D.origin) :
    w ≠ G.vertex e.val b := by
  intro h
  let u : OwnerFiber M.owner D.origin := ⟨G.vertex e.val b,he⟩
  have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
    G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.origin u
  have hm := hMin u
  have hP := G.subgraphDegree_pos_of_endpoint e.property b
  change 0 < G.subgraphDegree M.retained u.val at hP
  rw [h] at hw
  have hw' : G.subgraphDegree A u.val = 2 := hw
  omega

private theorem ports_ne
    (hMin : ∀ u, 2 ≤ D.localGraph.degree u)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3) :
    G.vertex D.toNew.val D.newBit ≠ G.vertex D.toOld.val D.oldBit := by
  intro he
  let u : OwnerFiber M.owner D.origin := ⟨G.vertex D.toNew.val D.newBit,D.newInside⟩
  have hTwo : 2 ≤ G.subgraphDegree M.retained u.val :=
    G.two_le_subgraphDegree_of_incidence_ne D.toNew.property D.toOld.property rfl he.symm
      (fun h => D.distinct (Subtype.ext (congrArg Prod.fst h)))
  have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
    G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.origin u
  have hm := hMin u
  have hA := hSub u.val
  omega

/-- The two original marks and the two old concrete incidence ports are
all distinct in a local part of minimum degree two. -/
theorem localTerminals_injective_of_min_degree
    (hMin : ∀ u, 2 ≤ D.localGraph.degree u)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T)
    (hTD : ∀ a, G.subgraphDegree A (T a) = 2) :
    Function.Injective D.localTerminals := by
  have h01 := D.mark_ne_port hMin (hTD (Fin.last m,d)) D.toNew D.newBit D.newInside
  have h03 := D.mark_ne_port hMin (hTD (Fin.last m,d)) D.toOld D.oldBit D.oldInside
  have h21 := D.mark_ne_port hMin (hTD (j.castSucc,c)) D.toNew D.newBit D.newInside
  have h23 := D.mark_ne_port hMin (hTD (j.castSucc,c)) D.toOld D.oldBit D.oldInside
  have h13 := D.ports_ne hMin hSub
  have h02 : T (Fin.last m,d) ≠ T (j.castSucc,c) :=
    fun h => (Fin.castSucc_lt_last j).ne (congrArg Prod.fst (hT h)).symm
  rintro ⟨i,b⟩ ⟨l,a⟩ h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases l <;> cases b <;> cases a <;> try rfl
  all_goals simp only [localTerminals_new,localTerminals_newPort,
    localTerminals_old,localTerminals_oldPort] at hh
  all_goals first
    | exact (h01 hh).elim | exact (h01 hh.symm).elim
    | exact (h03 hh).elim | exact (h03 hh.symm).elim
    | exact (h21 hh).elim | exact (h21 hh.symm).elim
    | exact (h23 hh).elim | exact (h23 hh.symm).elim
    | exact (h13 hh).elim | exact (h13 hh.symm).elim
    | exact (h02 hh).elim | exact (h02 hh.symm).elim

theorem localTerminals_degree_two_of_min_degree
    (hMin : ∀ u, 2 ≤ D.localGraph.degree u)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3)
    (hTD : ∀ a, G.subgraphDegree A (T a) = 2) :
    ∀ i, D.localGraph.degree (D.localTerminals i) = 2 := by
  have mark (u : OwnerFiber M.owner D.origin) (h : G.subgraphDegree A u.val = 2) :
      D.localGraph.degree u = 2 := by
    have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
      G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.origin u
    have hm := hMin u
    omega
  have port (e : ↥M.retained) (b : Bool) (he : M.owner (G.vertex e.val b) = D.origin) :
      D.localGraph.degree (⟨G.vertex e.val b,he⟩ : OwnerFiber M.owner D.origin) = 2 := by
    let u : OwnerFiber M.owner D.origin := ⟨G.vertex e.val b,he⟩
    have hD : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
      G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.origin u
    have hm := hMin u
    have hP : 0 < G.subgraphDegree M.retained u.val := G.subgraphDegree_pos_of_endpoint e.property b
    have hA := hSub u.val
    change D.localGraph.degree u = 2
    omega
  rintro ⟨i,b⟩
  fin_cases i <;> cases b
  · exact mark _ (hTD (Fin.last m,d))
  · exact port D.toNew D.newBit D.newInside
  · exact mark _ (hTD (j.castSucc,c))
  · exact port D.toOld D.oldBit D.oldInside

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor.FusedExterior

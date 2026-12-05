import Flow8.DevosSeed.LLZThreeArmTrace

/-! The absence of two old-signature weak links descends to an exact
local two-pair obstruction in the refined original fibre (LLZ 6.6.2). -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E W : Type*} (G : SignedGraph V E)

theorem no_local_three_arm_linkage_oriented
    [Fintype V] [DecidableEq V] [DecidableEq E]
    {A R : Finset E} {owner : V → W} {x : W} {k : ℕ} {T : PairTerminals V k}
    (hc : G.SupportContraction A owner R) (hn : ¬ HasWeakTwoLinks G A T)
    {i j : Fin k} (hij : i ≠ j) (d : Bool)
    (a : FiberArm G (R := R) owner x (T (i,!d)))
    (b : FiberArm G (R := R) owner x (T (j,false)))
    (c : FiberArm G (R := R) owner x (T (j,true)))
    (hab : ∀ v ∈ a.tail.vertices, v ∉ b.tail.vertices)
    (hac : ∀ v ∈ a.tail.vertices, v ∉ c.tail.vertices)
    (p : G.ActualWalk (T (i,d)) a.port) (q : G.ActualWalk b.port c.port)
    (hp : ∀ e ∈ p.edges, e ∈ G.fiberEdges hc x)
    (hq : ∀ e ∈ q.edges, e ∈ G.fiberEdges hc x)
    (hDis : ∀ e ∈ p.edges, e ∉ q.edges) : False := by
  obtain ⟨a',ha⟩ := a.exists_lift hc
  obtain ⟨b',hb⟩ := b.exists_lift hc
  obtain ⟨c',hc'⟩ := c.exists_lift hc
  let P := p.append a'
  let Q := (b'.reverse.append q).append c'
  have hL : G.fiberEdges hc x ⊆ A := fun e he => ((G.mem_fiberEdges hc x e).mp he).1
  have hpS : ∀ e ∈ P.edges, e ∈ A := by
    intro e he
    simp only [P,edges_append,List.mem_append] at he
    exact he.elim (fun h => hL (hp e h)) (fun h => (ha e h).1)
  have hqS : ∀ e ∈ Q.edges, e ∈ A := by
    intro e he
    simp only [Q,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he
    rcases he with (h | h) | h
    · exact (hb e h).1
    · exact hL (hq e h)
    · exact (hc' e h).1
  have hpq : ∀ e ∈ P.edges, e ∉ Q.edges := by
    intro e he₁ he₂
    simp only [P,edges_append,List.mem_append] at he₁
    simp only [Q,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he₂
    rcases he₁ with hp' | ha'
    · rcases he₂ with (hb' | hq') | hc''
      · exact hb.disjoint_fiber hc e hb' (hp e hp')
      · exact hDis e hp' hq'
      · exact hc'.disjoint_fiber hc e hc'' (hp e hp')
    · rcases he₂ with (hb' | hq') | hc''
      · exact ha.disjoint_of_tails hb hab e ha' hb'
      · exact ha.disjoint_fiber hc e ha' (hq e hq')
      · exact ha.disjoint_of_tails hc' hac e ha' hc''
  apply hn
  cases d
  · exact weakLinks_of_disjoint_walks G hij P Q hpS hqS hpq
  · have hRev := edges_reverse P
    exact weakLinks_of_disjoint_walks G hij P.reverse Q
      (fun e he => hpS e (List.mem_reverse.mp (hRev ▸ he))) hqS
      (fun e he => hpq e (List.mem_reverse.mp (hRev ▸ he)))

/-- No pair of original connectors in one fibre implies no weak
two-linkage on the exact vertex and edge subtypes of that fibre. -/
theorem no_fiberGraph_two_links_of_no_connectors
    {A R : Finset E} {owner : V → W} {x : W}
    (hc : G.SupportContraction A owner R) (T : PairTerminals (OwnerFiber owner x) 2)
    (hNo : ∀ (p : G.ActualWalk (T (0,false)).val (T (0,true)).val)
      (q : G.ActualWalk (T (1,false)).val (T (1,true)).val),
      (∀ e ∈ p.edges, e ∈ G.fiberEdges hc x) →
      (∀ e ∈ q.edges, e ∈ G.fiberEdges hc x) →
      (∀ e ∈ p.edges, e ∉ q.edges) → False) :
    ¬ HasWeakTwoLinks (G.fiberGraph hc x) Finset.univ T := by
  rintro ⟨i,j,hij,p,q,_,_,_,_,hDis⟩
  obtain ⟨P,hP,_⟩ := p.exists_map_vertices_edges Subtype.val Subtype.val (fun _ _ => rfl)
  obtain ⟨Q,hQ,_⟩ := q.exists_map_vertices_edges Subtype.val Subtype.val (fun _ _ => rfl)
  have Hp (e : E) (he : e ∈ P.edges) : e ∈ G.fiberEdges hc x := by
    rw [hP] at he
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    exact f.property
  have Hq (e : E) (he : e ∈ Q.edges) : e ∈ G.fiberEdges hc x := by
    rw [hQ] at he
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    exact f.property
  have HD (e : E) (he : e ∈ P.edges) (he' : e ∈ Q.edges) : False := by
    rw [hP] at he
    rw [hQ] at he'
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨g,hg,hg'⟩ := List.mem_map.mp he'
    exact hDis f hf ((Subtype.ext hg' : g = f) ▸ hg)
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hNo P Q Hp Hq HD
  · exact hNo Q P Hq Hp (fun e hq hp => HD e hp hq)
  · exact hij rfl

namespace PartialPairMinor

variable {G} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)} {M : PartialPairMinor G A T}

/-- The local pair labels are the marked original vertex and off-rim
port, and the two perimeter ports. -/
def LastExteriorArms.localPairTerminals {d : Bool} (D : M.LastExteriorArms d) :
    PairTerminals (OwnerFiber M.owner (M.owner (T (Fin.last m,d)))) 2 := fun i =>
  if i.1 = 0 then
    if i.2 then ⟨D.toMate.port,D.toMate.starts⟩ else ⟨T (Fin.last m,d),rfl⟩
  else
    if i.2 then ⟨D.toOldTrue.port,D.toOldTrue.starts⟩ else ⟨D.toOldFalse.port,D.toOldFalse.starts⟩

@[simp] theorem LastExteriorArms.localPairTerminals_zero_false {d : Bool} (D : M.LastExteriorArms d) :
    D.localPairTerminals (0,false) = ⟨T (Fin.last m,d),rfl⟩ := rfl

@[simp] theorem LastExteriorArms.localPairTerminals_zero_true {d : Bool} (D : M.LastExteriorArms d) :
    D.localPairTerminals (0,true) = ⟨D.toMate.port,D.toMate.starts⟩ := rfl

@[simp] theorem LastExteriorArms.localPairTerminals_one_false {d : Bool} (D : M.LastExteriorArms d) :
    D.localPairTerminals (1,false) = ⟨D.toOldFalse.port,D.toOldFalse.starts⟩ := rfl

@[simp] theorem LastExteriorArms.localPairTerminals_one_true {d : Bool} (D : M.LastExteriorArms d) :
    D.localPairTerminals (1,true) = ⟨D.toOldTrue.port,D.toOldTrue.starts⟩ := rfl

theorem LastExteriorArms.no_local_two_links {d : Bool} (D : M.LastExteriorArms d)
    (hNo : ¬ HasWeakTwoLinks G A T) :
    ¬ HasWeakTwoLinks (G.fiberGraph M.contraction (M.owner (T (Fin.last m,d))))
      Finset.univ D.localPairTerminals := by
  apply no_fiberGraph_two_links_of_no_connectors G M.contraction
  exact no_local_three_arm_linkage_oriented G M.contraction hNo
    (Fin.castSucc_lt_last D.old).ne.symm d D.toMate D.toOldFalse D.toOldTrue
    D.mate_false_disjoint D.mate_true_disjoint

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction

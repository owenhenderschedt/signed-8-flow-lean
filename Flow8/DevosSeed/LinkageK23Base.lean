import Flow8.DevosSeed.LinkageTwoMarks
import Flow8.DevosSeed.LinkageSubdivide
import Flow8.DevosSeed.ClaimThreeGeometry

namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- A K₂,₃ partition on selected edge IDs. -/
structure K23LayoutOn (A : Finset E) (t : Fin 3 → V) where
  box : V → Box
  terminal : ∀ j, box (t j) = .inr j
  noOther : ∀ e ∈ A, box (G.vertex e false) ≠ box (G.vertex e true) →
    ∃ i j, BoxLink i j (box (G.vertex e false)) (box (G.vertex e true))
  unique : ∀ (i : Bool) (j : Fin 3), ∃! e : E,
    e ∈ A ∧ BoxLink i j (box (G.vertex e false)) (box (G.vertex e true))

def K23LayoutOn.toPartition {t : Fin 3 → V} (P : G.K23LayoutOn Finset.univ t) :
    K23Partition G t where
  box := P.box
  terminal := P.terminal
  noOther := fun e => P.noOther e (Finset.mem_univ e)
  unique := by
    intro i j
    obtain ⟨e,he,honly⟩ := P.unique i j
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => Subtype.ext ((honly a.val ⟨Finset.mem_univ _,a.property⟩).trans
        (honly b.val ⟨Finset.mem_univ _,b.property⟩).symm)⟩,⟨⟨e,he.2⟩⟩⟩

/-- Since the concrete support is loopless, the edge boundary of a
singleton lists exactly the distinct edges incident with its vertex. -/
theorem mem_boundaryOn_singleton_iff_incident
    {A : Finset E} (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (e : E) (v : V) : e ∈ G.boundaryOn A {v} ↔ e ∈ A ∧ ∃ b, G.vertex e b = v := by
  classical
  constructor
  · intro h
    obtain ⟨ha,h⟩ := G.mem_boundaryOn.mp h
    refine ⟨ha,?_⟩
    by_cases hf : G.vertex e false = v
    · exact ⟨false,hf⟩
    · by_cases ht : G.vertex e true = v
      · exact ⟨true,ht⟩
      · exact (h (by simp [hf,ht])).elim
  · rintro ⟨ha,b,hb⟩
    apply G.mem_boundaryOn.mpr
    refine ⟨ha,?_⟩
    intro ht
    have h' : G.vertex e (!b) = v := by
      cases b
      · exact Finset.mem_singleton.mp (ht ▸ Finset.mem_singleton.mpr hb)
      · exact Finset.mem_singleton.mp (ht.symm ▸ Finset.mem_singleton.mpr hb)
    exact hLoop e ha (by cases b; exact hb.trans h'.symm; exact h'.trans hb.symm)

theorem CircuitOn.vertex_mem_of_incident {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {e : E} (he : e ∈ C) (b : Bool) : G.vertex e b ∈ X := by
  cases b
  · exact (G.mem_edgesInside.mp (hC.inside he)).2.1
  · exact (G.mem_edgesInside.mp (hC.inside he)).2.2

theorem CircuitOn.mem_edge_at_degree_two {A C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A) {e : E}
    (he : e ∈ A) (b : Bool) (hb : G.vertex e b ∈ X)
    (h₂ : G.subgraphDegree A (G.vertex e b) = 2) : e ∈ C :=
  G.endpoint_mem_of_same_subgraphDegree hCA he b ((hC.degree _ hb).trans h₂.symm)

/-- Three distinct degree-two terminals with no common circuit are
pairwise nonadjacent. -/
theorem three_terminal_nonadjacent
    {W : Finset V} {A : Finset E}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) (t : Fin 3 → V)
    (hTwo : ∀ j, G.subgraphDegree A (t j) = 2)
    (hNo : ¬ ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ ∀ j, t j ∈ X) :
    ∀ i j, i ≠ j → ∀ e ∈ A, ∀ b, G.vertex e b = t i → G.vertex e (!b) ≠ t j := by
  classical
  intro i j hij e he b hbi hbj
  have oth : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,hki,hkj⟩ := oth i j hij
  have hCard : (G.boundaryOn A {t k}).card = 2 :=
    (G.boundaryOn_singleton_card_eq_of_no_loop A (t k) hLoop).trans (hTwo k)
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by rw [hCard]; decide)
  obtain ⟨hfA,c,hc⟩ := (G.mem_boundaryOn_singleton_iff_incident hLoop f (t k)).mp hf
  obtain ⟨C,hCA,X,hC,heC,hfC⟩ := G.exists_circuit_through_two_edges hEnds hCut hLoop hDeg he hfA
  have hiX : t i ∈ X := hbi ▸ hC.vertex_mem_of_incident G heC b
  have hjX : t j ∈ X := hbj ▸ hC.vertex_mem_of_incident G heC (!b)
  have hkX : t k ∈ X := hc ▸ hC.vertex_mem_of_incident G hfC c
  apply hNo
  refine ⟨C,hCA,X,hC,?_⟩
  intro q
  have hCard' : ({i,j,k} : Finset (Fin 3)).card = 3 := by
    simp [hij,Ne.symm hki,Ne.symm hkj,Finset.card_insert_of_notMem]
  have hc : ({i,j,k} : Finset (Fin 3)) = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hCard')
  have hq : q ∈ ({i,j,k} : Finset (Fin 3)) := hc.symm ▸ Finset.mem_univ q
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

/-- The two distinct edges incident to a marked degree-two vertex. -/
structure DegreeTwoIncidence (A : Finset E) (v : V) where
  first : E
  second : E
  fst_mem : first ∈ A
  snd_mem : second ∈ A
  fst_end : Bool
  snd_end : Bool
  fst_at : G.vertex first fst_end = v
  snd_at : G.vertex second snd_end = v
  ne : first ≠ second
  only : ∀ e ∈ A, ∀ b, G.vertex e b = v → e = first ∨ e = second

theorem exists_degreeTwoIncidence {A : Finset E} {v : V}
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (h₂ : G.subgraphDegree A v = 2) : Nonempty (G.DegreeTwoIncidence A v) := by
  classical
  have hc := (G.boundaryOn_singleton_card_eq_of_no_loop A v hLoop).trans h₂
  obtain ⟨e,f,hef,hEq⟩ := Finset.card_eq_two.mp hc
  have he : e ∈ G.boundaryOn A {v} := by simp [hEq]
  have hf : f ∈ G.boundaryOn A {v} := by simp [hEq]
  obtain ⟨heA,b,hb⟩ := (G.mem_boundaryOn_singleton_iff_incident hLoop e v).mp he
  obtain ⟨hfA,c,hc⟩ := (G.mem_boundaryOn_singleton_iff_incident hLoop f v).mp hf
  refine ⟨⟨e,f,heA,hfA,b,c,hb,hc,hef,?_⟩⟩
  intro g hg a ha
  have hg' := (G.mem_boundaryOn_singleton_iff_incident hLoop g v).mpr ⟨hg,a,ha⟩
  simpa [hEq] using hg'

/-- Three independent marked degree-two vertices, with one edge from
each making a full cut, give the five-part obstruction. -/
theorem k23Layout_of_three_terminal_cut {X : Finset V} {A : Finset E}
    (t : Fin 3 → V) (hInj : Function.Injective t)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hd : ∀ j, G.DegreeTwoIncidence A (t j))
    (hNe : ∀ i j, i ≠ j → ∀ e ∈ A, ∀ b, G.vertex e b = t i → G.vertex e (!b) ≠ t j)
    (hCut : G.boundaryOn A X = Finset.univ.image (fun j => (hd j).first)) :
    Nonempty (G.K23LayoutOn A t) := by
  classical
  let other (e : E) (b : Bool) := G.vertex e (!b)
  let bit (v : V) : Bool := decide (v ∈ X)
  have hBit (u v : V) : bit u = bit v ↔ (u ∈ X ↔ v ∈ X) := by
    exact decide_eq_decide
  have hPort {i : Fin 3} {e : E} (he : e ∈ A) {b : Bool} (hb : G.vertex e b = t i) :
      ∀ j, other e b ≠ t j := by
    intro j h
    by_cases hji : i = j
    · subst j
      have hh := hb.trans h.symm
      exact hLoop e he (by cases b; exact hh; exact hh.symm)
    · exact hNe i j hji e he b hb h
  have hOf (e : E) {b c : Bool} (hbc : G.vertex e b ≠ G.vertex e c) : b ≠ c :=
    fun h => hbc (congrArg (G.vertex e) h)
  have hOtherEdge (j : Fin 3) : (hd j).second ∉ G.boundaryOn A X := by
    intro h
    rw [hCut] at h
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
    by_cases hkj : k = j
    · subst k
      exact (hd j).ne hk
    · have at₁ : G.vertex (hd j).second (hd k).fst_end = t k := by
        rw [← hk]
        exact (hd k).fst_at
      have at₂ := (hd j).snd_at
      have hb := hOf (hd j).second (fun h => hkj (hInj (at₁.symm.trans (h.trans at₂))))
      have hb' : (hd j).snd_end = !(hd k).fst_end := Bool.eq_not_of_ne hb.symm
      exact hNe k j hkj _ (hd j).snd_mem _ at₁ (hb' ▸ at₂)
  have hFirst (j : Fin 3) :
      bit (other (hd j).first (hd j).fst_end) ≠ bit (t j) := by
    have he : (hd j).first ∈ G.boundaryOn A X := hCut.symm ▸ Finset.mem_image.mpr
      ⟨j,Finset.mem_univ _,rfl⟩
    intro h
    have h' := ((hBit _ _).mp h).trans
      (Iff.of_eq (congrArg (fun v => v ∈ X) (hd j).fst_at.symm))
    apply (G.mem_boundaryOn.mp he).2
    cases hb : (hd j).fst_end
    · exact (propext (by simpa only [other,hb,Bool.not_false] using h')).symm
    · exact propext (by simpa only [other,hb,Bool.not_true] using h')
  have hSecond (j : Fin 3) :
      bit (other (hd j).second (hd j).snd_end) = bit (t j) := by
    have hh : (G.vertex (hd j).second false ∈ X) = (G.vertex (hd j).second true ∈ X) := by
      by_contra hh
      exact hOtherEdge j (G.mem_boundaryOn.mpr ⟨(hd j).snd_mem,hh⟩)
    apply (hBit _ _).mpr
    have aux : other (hd j).second (hd j).snd_end ∈ X ↔
        G.vertex (hd j).second (hd j).snd_end ∈ X := by
      cases hb : (hd j).snd_end
      · simpa only [other,hb,Bool.not_false] using Iff.of_eq hh.symm
      · simpa only [other,hb,Bool.not_true] using Iff.of_eq hh
    exact aux.trans (Iff.of_eq (congrArg (fun v => v ∈ X) (hd j).snd_at))
  let box (v : V) : Box := if h : ∃ j, t j = v then .inr h.choose else .inl (bit v)
  have hRight (v : V) (j : Fin 3) : box v = .inr j ↔ v = t j := by
    by_cases h : ∃ k, t k = v
    · have hk := h.choose_spec
      simp only [box,dif_pos h,Sum.inr.injEq]
      exact ⟨fun he => hk.symm.trans (congrArg t he),fun he => hInj (hk.trans he)⟩
    · constructor
      · simp [box,h]
      · intro he
        exact (h ⟨j,he.symm⟩).elim
  have hLeft (v : V) (i : Bool) : box v = .inl i ↔ (∀ j, v ≠ t j) ∧ bit v = i := by
    by_cases h : ∃ k, t k = v
    · have hh := h.choose_spec
      simp only [box,dif_pos h,reduceCtorEq,false_iff,not_and]
      exact fun hn => (hn h.choose hh.symm).elim
    · have hh (j : Fin 3) : v ≠ t j := fun he => h ⟨j,he.symm⟩
      simp [box,h,hh]
  have hLink {e : E} (he : e ∈ A) {b : Bool} {j : Fin 3} (hb : G.vertex e b = t j) :
      BoxLink (bit (other e b)) j (box (G.vertex e false)) (box (G.vertex e true)) := by
    have hr := (hRight _ j).mpr hb
    have hl := (hLeft _ _).mpr ⟨hPort he hb,rfl⟩
    cases b
    · exact Or.inr ⟨hr,hl⟩
    · exact Or.inl ⟨hl,hr⟩
  have hAllowed (e : E) (he : e ∈ A)
      (h : box (G.vertex e false) ≠ box (G.vertex e true)) :
      ∃ i j, BoxLink i j (box (G.vertex e false)) (box (G.vertex e true)) := by
    by_cases h₀ : ∃ j, t j = G.vertex e false
    · exact ⟨_,_,hLink (b := false) he h₀.choose_spec.symm⟩
    by_cases h₁ : ∃ j, t j = G.vertex e true
    · exact ⟨_,_,hLink (b := true) he h₁.choose_spec.symm⟩
    exfalso
    have h' : (G.vertex e false ∈ X) ≠ (G.vertex e true ∈ X) := by
      intro hp
      have heq := (hBit _ _).mpr (Iff.of_eq hp)
      exact h (by simp [box,h₀,h₁,heq])
    have he' : e ∈ G.boundaryOn A X := G.mem_boundaryOn.mpr ⟨he,h'⟩
    rw [hCut] at he'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    cases hb : (hd j).fst_end
    · exact h₀ ⟨j,by simpa only [hb] using (hd j).fst_at.symm⟩
    · exact h₁ ⟨j,by simpa only [hb] using (hd j).fst_at.symm⟩
  refine ⟨⟨box,fun j => (hRight _ _).mpr rfl,hAllowed,?_⟩⟩
  intro i j
  have hChoose₁ := hLink (hd j).fst_mem (hd j).fst_at
  have hChoose₂ := hLink (hd j).snd_mem (hd j).snd_at
  have ht (e : E) (he : e ∈ A)
      (h : BoxLink i j (box (G.vertex e false)) (box (G.vertex e true))) :
      ∃ b : Bool, G.vertex e b = t j ∧ bit (other e b) = i := by
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨true,(hRight _ _).mp hy,((hLeft _ _).mp hx).2⟩
    · exact ⟨false,(hRight _ _).mp hx,((hLeft _ _).mp hy).2⟩
  have hOnly₁ (e : E) (he : e ∈ A)
      (h : BoxLink i j (box (G.vertex e false)) (box (G.vertex e true))) :
      e = (hd j).first ∧ i ≠ bit (t j) ∨ e = (hd j).second ∧ i = bit (t j) := by
    obtain ⟨b,hb,hb'⟩ := ht e he h
    rcases (hd j).only e he b hb with rfl | rfl
    · have hEq : b = (hd j).fst_end := by
        by_contra hn
        have hp := hb.trans (hd j).fst_at.symm
        have hh : G.vertex _ b = G.vertex _ (!b) :=
          (congrArg (G.vertex _) (Bool.eq_not_of_ne (Ne.symm hn))) ▸ hp
        exact hLoop _ he (by cases b; exact hh; exact hh.symm)
      exact Or.inl ⟨rfl,fun hh => hFirst j (hEq ▸ (hb'.trans hh))⟩
    · have hEq : b = (hd j).snd_end := by
        by_contra hn
        have hp := hb.trans (hd j).snd_at.symm
        have hh : G.vertex _ b = G.vertex _ (!b) :=
          (congrArg (G.vertex _) (Bool.eq_not_of_ne (Ne.symm hn))) ▸ hp
        exact hLoop _ he (by cases b; exact hh; exact hh.symm)
      exact Or.inr ⟨rfl,hb'.symm.trans (hEq.symm ▸ hSecond j)⟩
  by_cases hi : i = bit (t j)
  · refine ⟨(hd j).second,⟨(hd j).snd_mem,?_⟩,?_⟩
    · exact (hSecond j |>.trans hi.symm) ▸ hChoose₂
    · intro e he
      exact ((hOnly₁ e he.1 he.2).resolve_left (fun h => h.2 hi)).1
  · have hi' : bit (other (hd j).first (hd j).fst_end) = i := by
      exact (Bool.eq_not_of_ne (hFirst j)).trans (Bool.eq_not_of_ne hi).symm
    refine ⟨(hd j).first,⟨(hd j).fst_mem,hi' ▸ hChoose₁⟩,?_⟩
    intro e he
    exact ((hOnly₁ e he.1 he.2).resolve_right (fun h => hi h.2)).1

theorem boundaryOn_complement_on {A : Finset E} {W X : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W) :
    G.boundaryOn A (W \ X) = G.boundaryOn A X := by
  classical
  ext e
  simp only [G.mem_boundaryOn]
  by_cases he : e ∈ A
  · simp only [he,true_and,Finset.mem_sdiff,hEnds e he false,hEnds e he true]
    by_cases hf : G.vertex e false ∈ X <;> by_cases ht : G.vertex e true ∈ X <;> simp [hf,ht]
  · simp [he]

end Flow8.SignedGraph

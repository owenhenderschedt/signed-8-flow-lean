import Flow8.DevosSeed.UnbalancedCircuits

/-! Concrete unbalanced theta witnesses. In a subcubic bridgeless shore,
a cubic vertex on an unbalanced circuit gives an ear of that circuit.
This is the local argument in DeVos et al. §6.3. -/

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

/-- A prefix reaching a vertex set for the first time, with its entry edge. -/
theorem exists_first_hit {u v : V} (p : Walk ends u v) (X : Finset V) (hu : u ∉ X) (hv : v ∈ X) :
    ∃ (z : V) (q : Walk ends u z), z ∈ X ∧ q.vertices.Sublist p.vertices ∧
      q.edges.Sublist p.edges ∧ (∀ x ∈ q.vertices, x ∈ X → x = z) ∧
      ∃ f ∈ q.edges, ∃ b : Bool, ends f b = z ∧ ends f (!b) ∉ X := by
  classical
  induction p with
  | nil => exact (hu hv).elim
  | cons e b t ih =>
    by_cases h : ends e (!b) ∈ X
    · let q : Walk ends (ends e b) (ends e (!b)) := .cons e b (.nil _)
      refine ⟨_, q, h, ?_, ?_, ?_, ⟨e, by simp [q,edges], !b, rfl, ?_⟩⟩
      · simpa only [q, vertices] using List.Sublist.cons_cons _
          (List.singleton_sublist.mpr t.start_mem_vertices)
      · apply List.Sublist.cons_cons
        exact List.nil_sublist _
      · intro x hx hxX
        simp only [q,vertices,List.mem_cons,List.not_mem_nil,or_false] at hx
        exact hx.resolve_left (fun hh => hu (hh ▸ hxX))
      · simpa using hu
    · obtain ⟨z,q,hz,hqV,hqE,hqX,f,hf,c,hc,hc'⟩ := ih h hv
      refine ⟨z, .cons e b q, hz, List.Sublist.cons_cons _ hqV,
        List.Sublist.cons_cons _ hqE, ?_, ⟨f,List.mem_cons_of_mem _ hf,c,hc,hc'⟩⟩
      intro x hx hxX
      rcases List.mem_cons.mp hx with rfl | hh
      · exact (hu hxX).elim
      · exact hqX _ hh hxX

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- Bridgelessness on an edge selection means every edge has an alternative
route between its endpoints. The selected graph need not be connected. -/
def BridgelessOn (A : Finset E) : Prop :=
  ∀ e ∈ A, (G.underlyingOn (↑(A.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true)

/-- An unbalanced circuit with an ear is an unbalanced theta. The ear is
coded with concrete edges, so a chord parallel to a cycle edge is valid. -/
def UnbalancedThetaOn (A : Finset E) : Prop :=
  ∃ (C : Finset E) (X : Finset V), C ⊆ A ∧ G.CircuitOn C X ∧ ¬ G.BalancedOn C ∧
    ∃ (u v : V) (p : G.ActualWalk u v), u ∈ X ∧ v ∈ X ∧ u ≠ v ∧
      p.vertices.Nodup ∧ p.edges.Nodup ∧ (∀ e ∈ p.edges, e ∈ A ∧ e ∉ C) ∧
      (∀ x ∈ p.vertices, x ∈ X → x = u ∨ x = v)

def NegativeLoopOn (A : Finset E) : Prop :=
  ∃ e ∈ A, G.vertex e false = G.vertex e true ∧ G.negative e

theorem unbalancedThetaOn_mono {A B : Finset E} (h : A ⊆ B) (ht : G.UnbalancedThetaOn A) :
    G.UnbalancedThetaOn B := by
  obtain ⟨C,X,hC,hCir,hB,u,v,p,hu,hv,hne,hV,hE,hP,hX⟩ := ht
  exact ⟨C,X,hC.trans h,hCir,hB,u,v,p,hu,hv,hne,hV,hE,
    fun e he => ⟨h (hP e he).1, (hP e he).2⟩,hX⟩

/-- A cubic vertex of a circuit has a concrete extra incident edge. -/
lemma extra_edge_at_circuit_vertex {A C : Finset E} {x : V} (hc : C ⊆ A)
    (hC : G.subgraphDegree C x = 2) (hA : G.subgraphDegree A x = 3) :
    ∃ f ∈ A, f ∉ C ∧ ∃ b : Bool, G.vertex f b = x := by
  classical
  by_contra h
  let fiber (B : Finset E) := (B.product (Finset.univ : Finset Bool)).filter
    (fun a => G.atVertex a = x)
  have hcA : fiber A ⊆ fiber C := by
    rintro ⟨f,b⟩ hf
    obtain ⟨ha, hv⟩ := Finset.mem_filter.mp hf
    have hfa := (Finset.mem_product.mp ha).1
    have hfc : f ∈ C := by
      by_contra hn
      exact h ⟨f,hfa,hn,b,hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfc,Finset.mem_univ _⟩,hv⟩
  have hs := Finset.card_le_card hcA
  change G.subgraphDegree A x ≤ G.subgraphDegree C x at hs
  omega

/-- At a vertex with circuit degree two there is at most one extra
incidence in the ambient subcubic graph. -/
lemma other_incidence_unique {A C : Finset E} {x : V} (hc : C ⊆ A)
    (hC : G.subgraphDegree C x = 2) (hA : G.subgraphDegree A x ≤ 3)
    {f g : E} {b d : Bool} (hf : f ∈ A) (hg : g ∈ A) (hfC : f ∉ C) (hgC : g ∉ C)
    (hfv : G.vertex f b = x) (hgv : G.vertex g d = x) : (f,b) = (g,d) := by
  classical
  by_contra hn
  let fiber (B : Finset E) := (B.product (Finset.univ : Finset Bool)).filter
    (fun a => G.atVertex a = x)
  let pair : Finset (Incidence E) := {(f,b),(g,d)}
  have hd : Disjoint (fiber C) pair := by
    rw [Finset.disjoint_left]
    intro a ha hpair
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · exact hfC (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    · exact hgC (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  have hs : fiber C ∪ pair ⊆ fiber A := by
    intro a ha
    rcases Finset.mem_union.mp ha with hcIn | hpair
    · obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hcIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hc (Finset.mem_product.mp hm).1,Finset.mem_univ _⟩,hv⟩
    · simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hpair
      rcases hpair with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,Finset.mem_univ _⟩, hfv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg,Finset.mem_univ _⟩, hgv⟩
  have h2 : pair.card = 2 := by simp [pair, Finset.card_insert_of_notMem,hn]
  have hc' := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,h2] at hc'
  change G.subgraphDegree C x + 2 ≤ G.subgraphDegree A x at hc'
  omega

/-- A circuit with a cubic vertex in a bridgeless subcubic support has an ear. -/
theorem unbalancedThetaOn_of_cubic_vertex_on_circuit {A C : Finset E} {X : Finset V} {x : V}
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3) (hBridge : G.BridgelessOn A) (hCA : C ⊆ A)
    (hCir : G.CircuitOn C X) (hNeg : ¬ G.BalancedOn C) (hx : x ∈ X)
    (hD : G.subgraphDegree A x = 3) : G.UnbalancedThetaOn A := by
  classical
  obtain ⟨f,hf,hfC,b,hfb⟩ := G.extra_edge_at_circuit_vertex hCA (hCir.degree x hx) hD
  let y := G.vertex f (!b)
  have hyx : y ≠ x := by
    intro hu
    have h := G.other_incidence_unique hCA (hCir.degree x hx) (hmax x) hf hf hfC hfC hfb hu
    have hh := congrArg Prod.snd h
    cases b <;> simp at hh
  have hReach : (G.underlyingOn (↑(A.erase f) : Set E)).Reachable y (G.vertex f b) := by
    cases b
    · exact (hBridge f hf).symm
    · exact hBridge f hf
  by_cases hy : y ∈ X
  · let p : G.ActualWalk (G.vertex f b) y := .cons f b (.nil _)
    refine ⟨C,X,hCA,hCir,hNeg,_,y,p,hfb ▸ hx,hy,?_,?_,?_,?_,?_⟩
    · exact fun he => hyx (he.symm.trans hfb)
    · have hn : G.vertex f b ≠ y := fun he => hyx (he.symm.trans hfb)
      change List.Nodup [G.vertex f b,y]
      simp [hn]
    · simp [p,Remaining.Data.Walk.edges]
    · intro e he
      have he' : e = f := by simpa [p,Remaining.Data.Walk.edges] using he
      exact he'.symm ▸ ⟨hf,hfC⟩
    · intro z hz _
      change z ∈ [G.vertex f b,y] at hz
      simpa using hz
  · obtain ⟨w,hWV,hWE,hW⟩ := G.exists_actual_path_of_reachable (A.erase f) hReach
    obtain ⟨z,q,hz,hQV,hQE,hQX,g,hg,d,hgd,hgd'⟩ := w.exists_first_hit X hy (hfb ▸ hx)
    have hg' : g ∈ A.erase f := hW g (hQE.subset hg)
    have hgA := (Finset.mem_erase.mp hg').2
    have hgf := (Finset.mem_erase.mp hg').1
    have hgC : g ∉ C := by
      intro hgc
      have h := (G.mem_edgesInside.mp (hCir.inside hgc)).2
      cases d
      · exact hgd' h.2
      · exact hgd' h.1
    have hzx : z ≠ x := by
      intro he
      have h := G.other_incidence_unique hCA (hCir.degree x hx) (hmax x)
        hf hgA hfC hgC hfb (hgd.trans he)
      exact hgf (congrArg Prod.fst h).symm
    let p : G.ActualWalk (G.vertex f b) z := .cons f b q
    refine ⟨C,X,hCA,hCir,hNeg,_,z,p,hfb ▸ hx,hz,?_,?_,?_,?_,?_⟩
    · exact fun he => hzx (he.symm.trans hfb)
    · apply List.nodup_cons.mpr
      exact ⟨fun h => hzx ((hQX _ h (hfb ▸ hx)).symm.trans hfb), hQV.nodup hWV⟩
    · apply List.nodup_cons.mpr
      exact ⟨fun h => (Finset.mem_erase.mp (hW f (hQE.subset h))).1 rfl, hQE.nodup hWE⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hq
      · exact ⟨hf,hfC⟩
      · refine ⟨(Finset.mem_erase.mp (hW e (hQE.subset hq))).2, ?_⟩
        intro hC
        have a := q.end_mem_vertices_of_edge hq false
        have c := q.end_mem_vertices_of_edge hq true
        obtain ⟨_,ha,hc⟩ := G.mem_edgesInside.mp (hCir.inside hC)
        have h1 := hQX _ a ha
        have h2 := hQX _ c hc
        have h' := hQV.nodup hWV
        -- A path cannot use a loop: its two adjacent endpoint occurrences
        -- would violate vertex distinctness.
        have impossible : ∀ {r s : V} (t : G.ActualWalk r s), t.vertices.Nodup →
            ∀ e ∈ t.edges, G.vertex e false ≠ G.vertex e true := by
          intro r s t
          induction t with
          | nil => simp [Remaining.Data.Walk.edges]
          | cons k j t IH =>
            intro hn l hl H
            have hv := List.nodup_cons.mp hn
            rcases List.mem_cons.mp hl with heq | hh
            · subst l
              apply hv.1
              have he : G.vertex k j = G.vertex k (!j) := by
                cases j
                · exact H
                · exact H.symm
              exact he.symm ▸ t.start_mem_vertices
            · exact IH hv.2 l hh H
        exact impossible q h' e hq (h1.trans h2.symm)
    · intro a ha haX
      rcases List.mem_cons.mp ha with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (hQX _ hw haX)

end Flow8.SignedGraph

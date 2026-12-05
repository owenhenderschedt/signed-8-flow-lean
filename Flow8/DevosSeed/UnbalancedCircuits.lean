import Flow8.DevosSeed.ConcretePath
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! A non-switchable signed edge selection contains an unbalanced concrete
circuit. This is proved using an inclusion-minimal non-switchable subset,
so positive loops, negative loops and pairs of parallel edges are all
handled by the same signed-connectivity argument. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} (G : SignedGraph V E)

lemma balancedOn_empty : G.BalancedOn ∅ := by
  exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩

lemma balancedOn_mono {A B : Finset E} (h : B ⊆ A) (ha : G.BalancedOn A) :
    G.BalancedOn B := by
  obtain ⟨s,hs,he⟩ := ha
  exact ⟨s,hs,fun e hB => he e (h hB)⟩

lemma unit_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

lemma unit_cancel_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) : (x * y) * x = y := by
  rcases hx with rfl | rfl <;> simp

/-- Two switches making an edge positive differ by the same sign at both
endpoints of that edge. -/
lemma compatible_switch_ratio (s t : V → ℤ) (e : E)
    (hle : G.compatible s e) (hre : G.compatible t e) :
    s (G.vertex e false) * t (G.vertex e false) = s (G.vertex e true) * t (G.vertex e true) := by
  let x := G.vertex e false
  let y := G.vertex e true
  have hL : s x * G.sign e false = -(s y * G.sign e true) := by
    change s x * G.sign e false + s y * G.sign e true = 0 at hle
    omega
  have hR : t x * G.sign e false = -(t y * G.sign e true) := by
    change t x * G.sign e false + t y * G.sign e true = 0 at hre
    omega
  change s x * t x = s y * t y
  calc
    _ = (s x * G.sign e false) * (t x * G.sign e false) := by
      calc
        _ = (s x * t x) * 1 := by simp
        _ = (s x * t x) * (G.sign e false * G.sign e false) := by rw [G.sign_mul_self]
        _ = _ := by ring
    _ = (s y * G.sign e true) * (t y * G.sign e true) := by rw [hL,hR,neg_mul_neg]
    _ = (s y * t y) * (G.sign e true * G.sign e true) := by ring
    _ = _ := by rw [G.sign_mul_self, mul_one]

lemma actualWalk_switch_ratio {u v : V} (p : G.ActualWalk u v) (s t : V → ℤ)
    (h : ∀ e ∈ p.edges, G.compatible s e ∧ G.compatible t e) : s u * t u = s v * t v := by
  induction p with
  | nil => rfl
  | cons e b p ih =>
    have h₁ := h e (List.mem_cons_self)
    have he := G.compatible_switch_ratio s t e h₁.1 h₁.2
    have hb : s (G.vertex e b) * t (G.vertex e b) = s (G.vertex e (!b)) * t (G.vertex e (!b)) := by
      cases b
      · exact he
      · exact he.symm
    exact hb.trans (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))

variable [DecidableEq V] [DecidableEq E]

/-- If only one edge could break positivity, its endpoints must already be
connected through the other edges. Otherwise a further switch on one whole
component makes that edge positive as well. -/
theorem reachable_of_balanced_erase_not_balanced (A : Finset E) (e : E)
    (hA : ¬ G.BalancedOn A) (hE : G.BalancedOn (A.erase e)) :
    (G.underlyingOn (↑(A.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true) := by
  classical
  obtain ⟨s,hs,hpos⟩ := hE
  by_contra hmiss
  let Q := G.underlyingOn (↑(A.erase e) : Set E)
  let L (v : V) := Q.Reachable (G.vertex e false) v
  let f (v : V) : ℤ := if L v then -1 else 1
  have hf (v : V) : f v = 1 ∨ f v = -1 := by unfold f; split <;> simp
  apply hA
  refine ⟨fun v => f v * s v, fun v => unit_mul (hf v) (hs v), ?_⟩
  intro d hd
  by_cases hdEq : d = e
  · subst d
    have hf₀ : f (G.vertex e false) = -1 := dif_pos (.refl _)
    have hf₁ : f (G.vertex e true) = 1 := dif_neg hmiss
    have heNo : ¬ G.compatible s e := by
      intro hc
      apply hA
      refine ⟨s,hs,fun d hd => ?_⟩
      by_cases hd' : d = e
      · simpa [hd'] using hc
      · exact hpos d (Finset.mem_erase.mpr ⟨hd',hd⟩)
    have compatOpp : s (G.vertex e false) * G.sign e false = s (G.vertex e true) * G.sign e true := by
      have u := unit_mul (hs (G.vertex e false)) (G.sign_eq e false)
      have v := unit_mul (hs (G.vertex e true)) (G.sign_eq e true)
      unfold compatible at heNo
      omega
    unfold compatible
    dsimp only
    rw [hf₀,hf₁,one_mul,neg_one_mul,neg_mul,compatOpp,neg_add_cancel]
  · have hde : d ∈ A.erase e := Finset.mem_erase.mpr ⟨hdEq,hd⟩
    have hD (b : Bool) : Q.Reachable (G.vertex d b) (G.vertex d (!b)) := by
      by_cases hh : G.vertex d b = G.vertex d (!b)
      · rw [hh]
      · exact (show Q.Adj _ _ from ⟨hh,d,hde,b,rfl,rfl⟩).reachable
    have hL : L (G.vertex d false) ↔ L (G.vertex d true) := by
      constructor <;> intro h
      · exact h.trans (hD false)
      · exact h.trans (hD true)
    have hEq : f (G.vertex d false) = f (G.vertex d true) := by simp [f,hL]
    have hS := hpos d hde
    unfold compatible at hS ⊢
    dsimp only
    rw [hEq, mul_assoc, mul_assoc, ← mul_add, hS, mul_zero]

/-- A simple path plus a new edge between its endpoints is a concrete
circuit, even if the path has length zero or one. -/
theorem circuitOn_insert_closing (e : E)
    (p : G.ActualWalk (G.vertex e false) (G.vertex e true))
    (hpV : p.vertices.Nodup) (hpE : p.edges.Nodup) (he : e ∉ p.edges) :
    G.CircuitOn (insert e p.edges.toFinset) p.vertices.toFinset := by
  classical
  let A : Finset E := insert e p.edges.toFinset
  let X : Finset V := p.vertices.toFinset
  have hU : G.vertex e false ∈ X := List.mem_toFinset.mpr p.start_mem_vertices
  have hV : G.vertex e true ∈ X := List.mem_toFinset.mpr p.end_mem_vertices
  have hA : ∀ f ∈ p.edges, f ∈ A := fun f hf => Finset.mem_insert_of_mem (List.mem_toFinset.mpr hf)
  have hX : ∀ x ∈ p.vertices, x ∈ X := fun x hx => List.mem_toFinset.mpr hx
  refine ⟨⟨_, hU⟩, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | h
    · exact G.mem_edgesInside.mpr ⟨hf,hU,hV⟩
    · exact G.mem_edgesInside.mpr ⟨hf,
        hX _ (p.end_mem_vertices_of_edge (List.mem_toFinset.mp h) false),
        hX _ (p.end_mem_vertices_of_edge (List.mem_toFinset.mp h) true)⟩
  · have base : ∀ x : (↑X : Set V), ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)).Reachable
        ⟨G.vertex e false,hU⟩ x := by
      rintro ⟨x,hx⟩
      exact G.actual_walk_reachable_inside p A X hA hX x (List.mem_toFinset.mp hx)
    letI : Nonempty (↑X : Set V) := ⟨⟨G.vertex e false,hU⟩⟩
    exact ⟨fun x y => (base x).symm.trans (base y)⟩
  · intro x hx
    have hd : Disjoint ({e} : Finset E) p.edges.toFinset := by simpa using he
    change G.subgraphDegree (insert e p.edges.toFinset) x = 2
    rw [← Finset.singleton_union, G.subgraphDegree_union hd, G.single_subgraphDegree]
    have h := G.actual_path_degree p hpV hpE x
    rw [if_pos (List.mem_toFinset.mp hx)] at h
    omega

/-- In a finite signed multigraph, failure of switchability has a concrete
unbalanced circuit witness. -/
theorem exists_unbalanced_circuitOn (A : Finset E) (hA : ¬ G.BalancedOn A) :
    ∃ C X, C ⊆ A ∧ G.CircuitOn C X ∧ ¬ G.BalancedOn C := by
  classical
  let S := A.powerset.filter (fun C => ¬ G.BalancedOn C)
  have hS : A ∈ S := by simp [S,hA]
  obtain ⟨B,hB,hMin⟩ := Finset.exists_min_image S Finset.card ⟨A,hS⟩
  obtain ⟨hBA,hBNo⟩ : B ⊆ A ∧ ¬ G.BalancedOn B := by simpa [S] using hB
  have minB (C : Finset E) (hC : C ⊂ B) : G.BalancedOn C := by
    by_contra hn
    have hm : C ∈ S := by simp [S, hC.le.trans hBA, hn]
    exact (not_lt_of_ge (hMin C hm)) (Finset.card_lt_card hC)
  have hbne : B.Nonempty := by
    by_contra hb
    have hb' := Finset.not_nonempty_iff_eq_empty.mp hb
    exact hBNo (hb' ▸ G.balancedOn_empty)
  obtain ⟨e,he⟩ := hbne
  have hDel : G.BalancedOn (B.erase e) := minB _ (Finset.erase_ssubset he)
  have hReach := G.reachable_of_balanced_erase_not_balanced B e hBNo hDel
  obtain ⟨p,hpv,hpe,hp⟩ := G.exists_actual_path_of_reachable (B.erase e) hReach
  have he' : e ∉ p.edges := fun h => (Finset.mem_erase.mp (hp e h)).1 rfl
  let C := insert e p.edges.toFinset
  let X := p.vertices.toFinset
  have hCB : C ⊆ B := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hm
    · exact he
    · exact (Finset.mem_erase.mp (hp d (List.mem_toFinset.mp hm))).2
  refine ⟨C, X, hCB.trans hBA, G.circuitOn_insert_closing e p hpv hpe he', ?_⟩
  rintro ⟨t,ht,htC⟩
  obtain ⟨s,hs,hsDel⟩ := hDel
  have hEq := G.actualWalk_switch_ratio p s t (fun d hd =>
    ⟨hsDel d (hp d hd), htC d (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hd))⟩)
  have ht_e := htC e (Finset.mem_insert_self ..)
  apply hBNo
  refine ⟨s,hs,fun d hd => ?_⟩
  by_cases hne : d ≠ e
  · exact hsDel d (Finset.mem_erase.mpr ⟨hne,hd⟩)
  · have tEq : d = e := not_ne_iff.mp hne
    subst d
    have hmul₀ := unit_cancel_mul (y := s (G.vertex e false)) (ht (G.vertex e false))
    have hmul₁ := unit_cancel_mul (y := s (G.vertex e true)) (ht (G.vertex e true))
    let a := s (G.vertex e false) * t (G.vertex e false)
    have h₀ : a * t (G.vertex e false) = s (G.vertex e false) := by
      change (s (G.vertex e false) * t (G.vertex e false)) * t (G.vertex e false) = _
      rw [mul_comm (s _) (t _), hmul₀]
    have h₁ : a * t (G.vertex e true) = s (G.vertex e true) := by
      change (s (G.vertex e false) * t (G.vertex e false)) * t (G.vertex e true) = _
      rw [hEq, mul_comm (s _) (t _), hmul₁]
    unfold compatible at ht_e ⊢
    calc
      _ = (a * t (G.vertex e false)) * G.sign e false +
          (a * t (G.vertex e true)) * G.sign e true :=
        congrArg₂ (· + ·) (congrArg (· * G.sign e false) h₀.symm)
          (congrArg (· * G.sign e true) h₁.symm)
      _ = a * (t (G.vertex e false) * G.sign e false +
          t (G.vertex e true) * G.sign e true) := by ring
      _ = 0 := by rw [ht_e, mul_zero]

end Flow8.SignedGraph

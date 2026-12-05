import Flow8.RemainingSeedGeometry
import Flow8.RemainingTutte
import Flow8.TwoShoreNormalize

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000

universe u
variable {V E H L D : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E) (S : Finset V)

def portEndIndex (e : G.Ports S) : Bool := if G.vertex e.val false ∈ S then false else true

theorem portEndIndex_mem (e : G.Ports S) : G.vertex e.val (G.portEndIndex S e) ∈ S := by
  have he := (G.mem_boundary_iff (S := S)).mp e.property
  by_cases h : G.vertex e.val false ∈ S
  · simp [portEndIndex, h]
  · have h' : G.vertex e.val true ∈ S := by
      by_contra hn
      exact he (propext ⟨fun h' => (h h').elim, fun h' => (hn h').elim⟩)
    simp [portEndIndex, h, h']

theorem portEndIndex_out (e : G.Ports S) : G.vertex e.val (!(G.portEndIndex S e)) ∉ S := by
  have he := (G.mem_boundary_iff (S := S)).mp e.property
  by_cases h : G.vertex e.val false ∈ S
  · intro hn
    simp only [portEndIndex, h, if_true, Bool.not_false] at hn
    exact he (propext ⟨fun _ => hn, fun _ => h⟩)
  · simp [portEndIndex, h]

def portAtLocal (e : G.Ports S) : LeftShore S :=
  ⟨G.vertex e.val (G.portEndIndex S e), G.portEndIndex_mem S e⟩

def normalizeInternal (e : G.LeftInternal S) : Bool :=
  G.outward e.val false != G.outward e.val true

private theorem sign_natAbs (e : E) (b : Bool) (x : ℤ) :
    (G.sign e b * x).natAbs = x.natAbs := by
  rcases G.sign_eq e b with h | h <;> simp [h]

private theorem internal_normalize_contrib (e : G.LeftInternal S) (b : Bool) (x : ℤ) :
    G.sign e.val b * (G.sign e.val false * x) =
      (if b && G.normalizeInternal S e then -x else x) := by
  cases b <;> cases h₀ : G.outward e.val false <;> cases h₁ : G.outward e.val true <;>
    simp [SignedGraph.sign, normalizeInternal, h₀, h₁]

/-- The edges incident with a shore are indexed without identifying distinct
ports or parallel edges. -/
noncomputable def splitShoreEdges : G.LeftInternal S ⊕ (G.Ports S ⊕ G.RightInternal S) ≃ E := by
  classical
  let includeEdge : G.LeftInternal S ⊕ (G.Ports S ⊕ G.RightInternal S) → E :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have hnotLeft (c : G.Ports S) :
      ¬ (G.vertex c.val false ∈ S ∧ G.vertex c.val true ∈ S) := by
    rintro ⟨a,b⟩
    exact ((G.mem_boundary_iff (S := S)).mp c.property) (propext ⟨fun _ => b, fun _ => a⟩)
  have hnotRight (c : G.Ports S) :
      ¬ (G.vertex c.val false ∉ S ∧ G.vertex c.val true ∉ S) := by
    rintro ⟨a,b⟩
    exact ((G.mem_boundary_iff (S := S)).mp c.property) (propext ⟨fun hh => (a hh).elim, fun hh => (b hh).elim⟩)
  refine Equiv.ofBijective includeEdge ⟨?_, ?_⟩
  · intro a b hab
    rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
      change a.val = b.val at hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact ((hnotLeft b) (hab ▸ a.property)).elim
    · exact (b.property.1 (hab ▸ a.property.1)).elim
    · exact ((hnotLeft a) (hab.symm ▸ b.property)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hab)
    · exact ((hnotRight a) (hab.symm ▸ b.property)).elim
    · exact (a.property.1 (hab.symm ▸ b.property.1)).elim
    · exact ((hnotRight b) (hab ▸ a.property)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hab)
  · intro e
    by_cases h0 : G.vertex e false ∈ S <;> by_cases h1 : G.vertex e true ∈ S
    · exact ⟨.inl ⟨e,h0,h1⟩, rfl⟩
    · let c : G.Ports S := ⟨e, (G.mem_boundary_iff).mpr (fun he => h1 (he ▸ h0))⟩
      exact ⟨.inr (.inl c), rfl⟩
    · let c : G.Ports S := ⟨e, (G.mem_boundary_iff).mpr (fun he => h0 (he.symm ▸ h1))⟩
      exact ⟨.inr (.inl c), rfl⟩
    · exact ⟨.inr (.inr ⟨e,h0,h1⟩), rfl⟩

variable (π : H ⊕ (L ⊕ D) ≃ G.Ports S) (vD : D → ℤ)

/-- Preserve the signed contribution of a port by multiplying by its
incidence sign to recover the literal edge value. -/
def portSignLocal (e : G.Ports S) : ℤ := G.sign e.val (G.portEndIndex S e)

noncomputable def remainingData (s : G.LeftInternal S → Fin 5) (t : L → Bool) :
    Remaining.Data (LeftShore S) (G.LeftInternal S) H L := by
  classical
  exact {
    ends := (G.leftShoreGraph S).vertex
    positive := G.normalizeInternal S
    heavyAt h := G.portAtLocal S (π (.inl h))
    lightAt l := G.portAtLocal S (π (.inr (.inl l)))
    fixedPort := if h : Nonempty D then
      let d := Classical.choice h
      let p := π (.inr (.inr d))
      some (G.portAtLocal S p, G.portSignLocal S p * vD d)
    else none
    seed := s
    lightSeed := t
  }

theorem remaining_fixed_light (s : G.LeftInternal S → Fin 5) (t : L → Bool)
    (hv : ∀ d, Light (vD d)) :
    ∀ r x, (G.remainingData S π vD s t).fixedPort = some (r,x) → Light x := by
  classical
  intro r x hx
  unfold remainingData at hx
  dsimp at hx
  split at hx
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    rw [← hx.2]
    have he := G.sign_natAbs (π (.inr (.inr (Classical.choice h)))).val
      (G.portEndIndex S (π (.inr (.inr (Classical.choice h))))) (vD (Classical.choice h))
    unfold Light portSignLocal at *
    rw [he]
    exact hv _
  · simp at hx

private theorem port_contrib_sum (r : LeftShore S) (p : G.Ports S) (a : ℤ) :
    (if G.vertex p.val false = r.val then G.sign p.val false * (G.portSignLocal S p * a) else 0) +
      (if G.vertex p.val true = r.val then G.sign p.val true * (G.portSignLocal S p * a) else 0) =
      if G.portAtLocal S p = r then a else 0 := by
  have ho := G.portEndIndex_out S p
  cases hb : G.portEndIndex S p
  · have hn : G.vertex p.val true ≠ r.val := fun h => ho (by simpa [hb, h] using r.property)
    have he : G.portAtLocal S p = r ↔ G.vertex p.val false = r.val := by
      simp [portAtLocal, Subtype.ext_iff, hb]
    simp only [hn, if_false, add_zero, he, portSignLocal, hb]
    split
    · rw [← mul_assoc, G.sign_mul_self, one_mul]
    · rfl
  · have hn : G.vertex p.val false ≠ r.val := fun h => ho (by simpa [hb, h] using r.property)
    have he : G.portAtLocal S p = r ↔ G.vertex p.val true = r.val := by
      simp [portAtLocal, Subtype.ext_iff, hb]
    simp only [hn, if_false, zero_add, he, portSignLocal, hb]
    split
    · rw [← mul_assoc, G.sign_mul_self, one_mul]
    · rfl

variable [Fintype H] [Fintype L] [Fintype D] [Subsingleton D]

/-- Explicit restoration from contributions to the original edge values.
The transfer uses the original bidirection for every edge. -/
theorem localFlow_of_remaining_solution
    (s : G.LeftInternal S → Fin 5) (t : L → Bool)
    (hv : ∀ d, Light (vD d))
    (f : G.LeftInternal S → ℤ) (g : H → ℤ) (l : L → ℤ)
    (hf : ∀ e, InRange 8 (f e)) (hg : ∀ h, Heavy (g h)) (hl : ∀ j, Light (l j))
    (hnet : ∀ r, (G.remainingData S π vD s t).remainderNet r f g l = 0) :
    ∃ x : E → ℤ, G.LocalFlow (↑S : Set V) 8 x ∧
      (∀ h, Heavy (x (π (.inl h)).val)) ∧
      (∀ j, Light (x (π (.inr (.inl j))).val)) ∧
      ∀ d, x (π (.inr (.inr d))).val = vD d := by
  classical
  let Φ := G.splitShoreEdges S
  let a : H ⊕ (L ⊕ D) → ℤ := Sum.elim g (Sum.elim l (fun d =>
    G.portSignLocal S (π (.inr (.inr d))) * vD d))
  let port (p : G.Ports S) := G.portSignLocal S p * a (π.symm p)
  let y : G.LeftInternal S ⊕ (G.Ports S ⊕ G.RightInternal S) → ℤ :=
    Sum.elim (fun e => G.sign e.val false * f e) (Sum.elim port (fun _ => 0))
  let x : E → ℤ := y ∘ Φ.symm
  have hInt (e : G.LeftInternal S) : x e.val = G.sign e.val false * f e := by
    change x (Φ (.inl e)) = _
    simp [x, y]
  have hPort (p : G.Ports S) : x p.val = port p := by
    change x (Φ (.inr (.inl p))) = _
    simp [x, y]
  have hH (h : H) : Heavy (x (π (.inl h)).val) := by
    rw [hPort]
    change ((G.sign _ _) * a _).natAbs = 6
    rw [G.sign_natAbs, π.symm_apply_apply]
    exact hg h
  have hL (b : L) : Light (x (π (.inr (.inl b))).val) := by
    rw [hPort]
    unfold Light port portSignLocal
    rw [G.sign_natAbs, π.symm_apply_apply]
    exact hl b
  have hD (d : D) : x (π (.inr (.inr d))).val = vD d := by
    rw [hPort]
    unfold port
    rw [π.symm_apply_apply]
    change G.sign _ _ * (G.sign _ _ * vD d) = vD d
    rw [← mul_assoc, G.sign_mul_self, one_mul]
  refine ⟨x, ⟨?_, ?_⟩, hH, hL, hD⟩
  · intro r hr
    let u : LeftShore S := ⟨r, hr⟩
    let term (e : E) := ((if G.vertex e false = r then G.sign e false * x e else 0) +
      (if G.vertex e true = r then G.sign e true * x e else 0))
    have h0 : G.net x r = ∑ e, term e := rfl
    rw [h0, ← Φ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hi (e : G.LeftInternal S) : term (Φ (.inl e)) =
        (if (G.leftShoreGraph S).vertex e false = u then f e else 0) +
        (if (G.leftShoreGraph S).vertex e true = u then
          (if G.normalizeInternal S e then -f e else f e) else 0) := by
      change term e.val = _
      unfold term
      rw [hInt]
      simp [G.internal_normalize_contrib, leftShoreGraph, Subtype.ext_iff, u]
    have ho (e : G.RightInternal S) : term (Φ (.inr (.inr e))) = 0 := by
      change term e.val = 0
      have hf : G.vertex e.val false ≠ r := fun h => e.property.1 (h.symm ▸ hr)
      have ht : G.vertex e.val true ≠ r := fun h => e.property.2 (h.symm ▸ hr)
      simp [term, hf, ht]
    simp only [hi, ho, Finset.sum_const_zero, add_zero]
    have hp (p : G.Ports S) : term (Φ (.inr (.inl p))) =
        if G.portAtLocal S p = u then a (π.symm p) else 0 := by
      change term p.val = _
      unfold term
      rw [hPort]
      exact G.port_contrib_sum S u p (a (π.symm p))
    simp only [hp]
    rw [← π.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [π.symm_apply_apply]
    have hfixed : (∑ d : D, if G.portAtLocal S (π (.inr (.inr d))) = u then
        G.portSignLocal S (π (.inr (.inr d))) * vD d else 0) =
        (G.remainingData S π vD s t).fixedAt u := by
      by_cases hd : Nonempty D
      · letI : Unique D := ⟨⟨Classical.choice hd⟩, fun d => Subsingleton.elim _ _⟩
        rw [Fintype.sum_unique]
        have he : (default : D) = Classical.choice hd := rfl
        simp [he, Remaining.Data.fixedAt, remainingData, hd, eq_comm]
      · letI : IsEmpty D := not_nonempty_iff.mp hd
        simp [Remaining.Data.fixedAt, remainingData, hd]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    rw [hfixed]
    let U : ℤ := ∑ e : G.LeftInternal S,
      ((if (G.leftShoreGraph S).vertex e false = u then f e else 0) +
        (if (G.leftShoreGraph S).vertex e true = u then
          (if G.normalizeInternal S e then -f e else f e) else 0))
    let Hsum : ℤ := ∑ h : H, if G.portAtLocal S (π (.inl h)) = u then g h else 0
    let Lsum : ℤ := ∑ l' : L, if G.portAtLocal S (π (.inr (.inl l'))) = u then l l' else 0
    let Dsum : ℤ := (G.remainingData S π vD s t).fixedAt u
    have hh : Dsum + U + Hsum + Lsum = 0 := hnet u
    change U + (Hsum + (Lsum + Dsum)) = 0
    omega
  · intro e he
    obtain ⟨q, rfl⟩ := Φ.surjective e
    rcases q with q | (p | o)
    · change InRange 8 (x q.val)
      rw [hInt]
      unfold InRange
      rw [G.sign_natAbs]
      exact hf q
    · change InRange 8 (x p.val)
      obtain ⟨q, rfl⟩ := π.surjective p
      rcases q with h | (b | d)
      · have hh := hH h
        unfold InRange Heavy at *
        omega
      · have hh := hL b
        unfold InRange Light at *
        omega
      · rw [hD]
        have hh := hv d
        unfold InRange Light at *
        omega
    · obtain ⟨b, hb⟩ := he
      exfalso
      cases b
      · exact o.property.1 hb
      · exact o.property.2 hb


/-- In the shore model a cut separates exactly the internal edges crossing
the subset and the ports incident with the subset. -/
theorem remainingData_isLargeCut
    (s : G.LeftInternal S → Fin 5) (t : L → Bool)
    (hcut : ∀ X : Finset V, X.Nonempty → X ⊂ S → 3 ≤ (G.boundary X).card) :
    (G.remainingData S π vD s t).IsLargeCut := by
  classical
  let A := G.remainingData S π vD s t
  intro P hP hnP
  let X : Finset V := S.filter fun v => ∃ h : v ∈ S, P ⟨v,h⟩
  have hX (v : V) : v ∈ X ↔ ∃ h : v ∈ S, P ⟨v,h⟩ := by
    unfold X
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩
  have hXsub : X ⊆ S := Finset.filter_subset _ _
  have hp (r : LeftShore S) : r.val ∈ X ↔ P r := by
    rw [hX]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨r.property, h⟩⟩
  obtain ⟨r,hr⟩ := hP
  obtain ⟨r',hr'⟩ := hnP
  have hn : X.Nonempty := ⟨r.val, (hp r).mpr hr⟩
  have hs : X ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, ?_⟩
    intro h
    exact hr' ((hp r').mp (h.symm ▸ r'.property))
  have hi (e : G.LeftInternal S) : e.val ∈ G.boundary X ↔ Remaining.Data.Crosses A.ends P e := by
    rw [G.mem_boundary_iff]
    change (G.vertex e.val false ∈ X) ≠ (G.vertex e.val true ∈ X) ↔ _
    have h₀ := hp (A.ends e false)
    have h₁ := hp (A.ends e true)
    change G.vertex e.val false ∈ X ↔ P (A.ends e false) at h₀
    change G.vertex e.val true ∈ X ↔ P (A.ends e true) at h₁
    rw [propext h₀, propext h₁]
    unfold Remaining.Data.Crosses
    by_cases h0 : P (A.ends e false) <;> by_cases h1 : P (A.ends e true) <;>
      simp [Bool.exists_bool, h0,h1]
  have hport (p : G.Ports S) : p.val ∈ G.boundary X ↔ P (G.portAtLocal S p) := by
    rw [G.mem_boundary_iff, ← hp]
    have ho := G.portEndIndex_out S p
    cases hb : G.portEndIndex S p
    · have ht : G.vertex p.val true ∉ X := by
        intro ht
        exact ho (by simpa [hb] using hXsub ht)
      simp [portAtLocal, hb, ht]
    · have hf : G.vertex p.val false ∉ X := by
        intro hf
        exact ho (by simpa [hb] using hXsub hf)
      simp [portAtLocal, hb, hf]
  have hout (e : G.RightInternal S) : e.val ∉ G.boundary X := by
    rw [G.mem_boundary_iff]
    have h₀ : G.vertex e.val false ∉ X := fun h => e.property.1 (hXsub h)
    have h₁ : G.vertex e.val true ∉ X := fun h => e.property.2 (hXsub h)
    simp [h₀,h₁]
  have hF :
      (∑ d : D, if P (G.portAtLocal S (π (.inr (.inr d)))) then (1 : ℕ) else 0) =
        A.fixedCount P := by
    unfold Remaining.Data.fixedCount
    by_cases hd : Nonempty D
    · letI : Unique D := ⟨⟨Classical.choice hd⟩, fun d => Subsingleton.elim _ _⟩
      rw [Fintype.sum_unique]
      have he : (default : D) = Classical.choice hd := rfl
      simp [he, A, remainingData, hd]
    · letI : IsEmpty D := not_nonempty_iff.mp hd
      simp [A, remainingData, hd]
  let Φ := G.splitShoreEdges S
  have hcard : (G.boundary X).card = A.internalCutSize P + A.heavyCount P + A.lightCount P + A.fixedCount P := by
    have hcard' : (G.boundary X).card = ∑ e : E, if e ∈ G.boundary X then (1 : ℕ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard', ← Φ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change ((∑ e : G.LeftInternal S, if e.val ∈ G.boundary X then (1 : ℕ) else 0) +
      ((∑ p : G.Ports S, if p.val ∈ G.boundary X then (1 : ℕ) else 0) +
      ∑ e : G.RightInternal S, if e.val ∈ G.boundary X then (1 : ℕ) else 0)) = _
    simp only [hi, hport, hout, if_false, Finset.sum_const_zero, add_zero]
    rw [← π.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, hF]
    unfold Remaining.Data.internalCutSize Remaining.Data.heavyCount Remaining.Data.lightCount
    simp only [Finset.card_filter]
    change (_ + (_ + (_ + A.fixedCount P))) = _
    simp [A, remainingData, add_assoc]
  rw [← hcard]
  exact hcut X hn hs


/-- Apply the remaining-component argument to the original signed graph,
retaining its bidirection and literal values at designated ports. -/
theorem local_remaining_extension [Nonempty L]
    (hDevos : DeVosBalancedSix.{u})
    (hconn : (G.leftShoreGraph S).underlying.Connected)
    (hcut : ∀ X : Finset V, X.Nonempty → X ⊂ S → 3 ≤ (G.boundary X).card)
    (hsize : 2 ≤ Fintype.card L + Fintype.card D)
    (hvalues : ∀ d, Light (vD d))
    (paths : (G.remainingData S π vD (fun _ => 0) (fun _ => false)).Routes) :
    ∃ x : E → ℤ, G.LocalFlow (↑S : Set V) 8 x ∧
      (∀ h, Heavy (x (π (.inl h)).val)) ∧
      (∀ j, Light (x (π (.inr (.inl j))).val)) ∧
      ∀ d, x (π (.inr (.inr d))).val = vD d := by
  classical
  let A := G.remainingData S π vD (fun _ => 0) (fun _ => false)
  haveI : Nontrivial A.SeedPort := by
    by_cases hd : Nonempty D
    · have hsome : A.fixedPort.isSome = true := by simp [A, remainingData, hd]
      let d : A.FixedIndex := ⟨(), hsome⟩
      let l : L := Classical.choice ‹Nonempty L›
      exact ⟨⟨.inl l, .inr d, by simp⟩⟩
    · letI : IsEmpty D := not_nonempty_iff.mp hd
      have hD : Fintype.card D = 0 := Fintype.card_eq_zero
      have hL : 1 < Fintype.card L := by omega
      letI : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp hL
      exact Function.Injective.nontrivial (f := (Sum.inl : L → A.SeedPort)) Sum.inl_injective
  have hLG : A.IsLargeCut := G.remainingData_isLargeCut S π vD _ _ hcut
  have hFL : ∀ r x, A.fixedPort = some (r,x) → Light x :=
    G.remaining_fixed_light S π vD _ _ hvalues
  have hm := hDevos _ _ A.seedGraph (A.seedGraph_admissible hconn hLG paths)
  obtain ⟨f,hf,hdiv,_⟩ := hm
  have hfn : ∀ e, f e % 6 ≠ 0 := fun e => by have := hf e; omega
  have hfm : ∀ r, A.seedGraph.net f r % 6 = 0 := fun r => by
    obtain ⟨k,hk⟩ := hdiv r
    omega
  obtain ⟨s,t,hmod⟩ := A.extract_seed f hfn hfm hFL
  let A' := G.remainingData S π vD s t
  have hpath' : A'.Routes := ⟨paths.pair, paths.pair_injective, paths.path, paths.disjoint⟩
  obtain ⟨f',g',l',hf',hg',hl',hn'⟩ := A'.extendFlow hpath' hLG hmod hFL
  exact G.localFlow_of_remaining_solution S π vD s t hvalues f' g' l' hf' hg' hl' hn'

end Flow8.SignedGraph

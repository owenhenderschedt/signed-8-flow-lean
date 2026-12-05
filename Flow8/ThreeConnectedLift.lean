import Flow8.Statements
import Flow8.FactorCriterion
import Flow8.RemainingTutte
import Flow8.CutPieceLift

namespace Flow8.Remaining.Data

open Finset
open scoped BigOperators

variable {R E : Type*} [Fintype R] [Fintype E] [DecidableEq R]
variable (A : Data R E Empty Empty)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem auxEnds_ne_terminal (q : A.Edge 0) (b : Bool) :
    A.auxEnds q b ≠ A.terminal := by
  rcases q with e | (e | (h | (l | i)))
  · cases b
    · simp [auxEnds, original, terminal]
    · by_cases h : A.positive e = true <;>
        simp [auxEnds, original, middle, terminal, h]
  · cases b <;> simp [auxEnds, original, middle, terminal]
  · exact h.elim
  · exact l.elim
  · exact Fin.elim0 i

private theorem noPorts_fixed_zero (hfix : A.fixedPort = none) (v : A.Vertex) :
    (A.network 0).fixed v = 0 := by
  rcases v with _ | (r | e) <;> simp [network, fixedAt, hfix]

private theorem weight_of_omitted_subdivision
    {C : Type*} [DecidableEq C] [Fintype C]
    (p : A.Vertex → FactorNetwork.Part C) (c : C) (e : A.Positive) (s : Bool)
    (hm : p (A.middle e) = .inl s)
    (hO : ∀ r, p (A.original r) = .inr c) :
    6 ≤ (A.network 0).weight p c := by
  classical
  let G := A.network 0
  let w (q : A.Edge 0) : ℤ :=
    ∑ b : Bool, if p (A.auxEnds q b) = .inr c then
      if p (A.auxEnds q (!b)) = .inl false then -G.start q else
        if p (A.auxEnds q (!b)) = .inl true then G.upper q else 0
      else 0
  have hne : A.base (n := 0) e ≠ A.sub e := by simp [base, sub]
  have hw q : 0 ≤ w q := by
    apply Finset.sum_nonneg
    intro b _
    have ha := A.start_le 0 q
    have hu := A.upper_ge 0 q
    change G.start q ≤ -2 at ha
    change 2 ≤ G.upper q at hu
    split_ifs <;> omega
  have hpair : w (A.base e) + w (A.sub e) ≤ G.weight p c := by
    change _ ≤ ∑ q, w q
    calc
      w (A.base e) + w (A.sub e) = ∑ q ∈ {A.base e, A.sub e}, w q := by simp [hne]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hw q
  have hbase : w (A.base e) = if s then G.upper (A.base e) else -G.start (A.base e) := by
    cases s <;> simp [w, Fintype.sum_bool, A.aux_base_true_positive e, aux_base_false, hm, hO]
  have hsub : w (A.sub e) = if s then G.upper (A.sub e) else -G.start (A.sub e) := by
    cases s <;> simp [w, Fintype.sum_bool, aux_sub_true, aux_sub_false, hm, hO]
  rw [hbase,hsub] at hpair
  obtain ⟨_, hn, hp⟩ := A.subdivision_stats (n := 0) e
  have hpos := A.mult_pos 0 (A.base e)
  change 0 < G.mult (A.base e) at hpos
  change G.start (A.base e) + G.start (A.sub e) = -6 * (G.mult (A.base e) : ℤ) at hn
  change G.upper (A.base e) + G.upper (A.sub e) = 6 * (G.mult (A.base e) : ℤ) at hp
  change 6 ≤ G.weight p c
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at hpair <;> omega

/-- The modular lift with no ports on a three-edge-connected graph.
The terminal of the remaining-component auxiliary graph is isolated and
has demand zero in this case, so it never contributes an odd component. -/
theorem noPorts_extension (hfix : A.fixedPort = none) (hlarge : A.IsLargeCut)
    (hmod : A.SeedConserved)
    (heven : Even (∑ e, (A.network 0).start e)) :
    ∃ f : E → ℤ, (∀ e, InRange 8 (f e)) ∧ ∀ r,
      A.remainderNet r f Empty.elim Empty.elim = 0 := by
  classical
  let G := A.network 0
  let d := A.required 0
  have hd (v : A.Vertex) : 0 ≤ d v :=
    A.required_nonneg 0 hmod (by simp [hfix]) v
  have hdZ : d A.terminal = 0 := by simp [d, required]
  have hb := A.required_balance 0 hmod
  have hevD : Even (∑ v, d v) := by
    apply G.even_demand_of_even_start d 0 hb
    · simp [G, A.noPorts_fixed_zero hfix]
    · simpa using heven
  obtain ⟨j, hj⟩ := G.exists_factor d hd (by
    intro S T hST
    let p := G.profile S T
    have hcoh := A.profile_coherent (n := 0) S T
    have hbu (v : A.Vertex) : G.budget v = 0 := by
      simp [FactorNetwork.budget, G, A.noPorts_fixed_zero hfix]
    have hpbu (c) : FactorNetwork.partSum p (.inr c) G.budget = 0 := by
      simp [FactorNetwork.partSum, hbu]
    apply G.delta_nonneg_of_counted_weights p d hb
      (fun e => le_trans (A.start_le 0 e) (by decide))
      (fun e => le_trans (by decide) (A.upper_ge 0 e)) hevD
      (by simp [hbu])
    intro c hc
    rw [hpbu, add_zero]
    have hodd := (Finset.mem_filter.mp hc).2
    change (FactorNetwork.partSum p (.inr c) d + G.toSecond p c) % 2 = 1 at hodd
    have hzc : p A.terminal ≠ .inr c := by
      intro hz
      have hv (v : A.Vertex) : p v = .inr c ↔ v = A.terminal := by
        constructor
        · intro hv
          exact G.profile_inr_isolated S T hz hv
            (fun e b _ h => (A.auxEnds_ne_terminal e b h).elim)
        · intro h
          simpa [h] using hz
      have hpart : FactorNetwork.partSum p (.inr c) d = 0 := by
        simp [FactorNetwork.partSum, hv, hdZ]
      have hsecond : G.toSecond p c = 0 := by
        unfold FactorNetwork.toSecond
        have he (e : A.Edge 0) (b : Bool) : p (G.ends e b) ≠ .inr c :=
          fun h => A.auxEnds_ne_terminal e b ((hv _).mp h)
        simp [he]
      simp [hpart,hsecond] at hodd
    by_cases horig : ∃ r, p (A.original r) = .inr c
    · by_cases hproper : ∃ r, p (A.original r) ≠ .inr c
      · have hcut := hlarge (A.originalCell p c) horig hproper
        have hN : 3 ≤ A.internalCutSize (A.originalCell p c) := by
          simpa [heavyCount, lightCount, fixedCount, hfix] using hcut
        have hinj := A.internalCutSize_le_auxCutSize (n := 0) (fun v => p v = .inr c)
        have hweight := A.weight_ge_cut p hcoh c
        change A.internalCutSize (A.originalCell p c) ≤ _ at hinj
        change _ ≤ G.weight p c at hweight
        omega
      · have hAll (r : R) : p (A.original r) = .inr c := by
          by_contra h
          exact hproper ⟨r,h⟩
        by_cases mid : ∃ e : A.Positive, p (A.middle e) ≠ .inr c
        · obtain ⟨e, he⟩ := mid
          rcases hs : p (A.middle e) with s | c'
          · exact A.weight_of_omitted_subdivision p c e s hs hAll
          · have hce : c = c' := hcoh (A.base e) false c c'
                (by simpa using hAll (A.ends e false))
                (by simpa [A.aux_base_true_positive e] using hs)
            exact (he (by simpa [hce] using hs)).elim
        · have hAllM (e : A.Positive) : p (A.middle e) = .inr c := by
            by_contra h
            exact mid ⟨e,h⟩
          have hExcept (v : A.Vertex) : v ≠ A.terminal → p v = .inr c := by
            rcases v with _ | (r | e)
            · simp [terminal]
            · exact fun _ => hAll r
            · exact fun _ => hAllM e
          have hpart : FactorNetwork.partSum p (.inr c) d = ∑ v, d v := by
            apply Finset.sum_congr rfl
            intro v _
            by_cases hv : v = A.terminal
            · simp [hv, hdZ]
            · simp [hExcept v hv]
          have hsecond : G.toSecond p c = 0 := by
            unfold FactorNetwork.toSecond
            have he (e : A.Edge 0) (b : Bool) : p (G.ends e b) = .inr c :=
              hExcept _ (A.auxEnds_ne_terminal e b)
            simp [he]
          have hm := Int.even_iff.mp hevD
          rw [hpart, hsecond, add_zero, hm] at hodd
          contradiction
    · exact A.profile_subdivision S T hST d hb c hc
        (fun r h => horig ⟨r,h⟩) hzc)
  obtain ⟨f,g,l,hf,_,_,hn⟩ := A.restores_from_factor 0 d j hj hb
  have hg : g = Empty.elim := funext (fun a => a.elim)
  have hl : l = Empty.elim := funext (fun a => a.elim)
  exact ⟨f,hf,by simpa [hg,hl] using hn⟩

end Flow8.Remaining.Data

namespace Flow8

open Finset
open scoped BigOperators

private theorem sum_modEq {I : Type*} (k : ℤ) (S : Finset I) {f g : I → ℤ}
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD k]) :
    (∑ i ∈ S, f i) ≡ (∑ i ∈ S, g i) [ZMOD k] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi IH =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (IH (fun j hj => h j (Finset.mem_insert_of_mem hj)))

namespace Remaining.Data
variable {R E : Type*} [Fintype R] [Fintype E] [DecidableEq R]
variable (A : Data R E Empty Empty)

theorem noPorts_start_even
    (hpar : Even (Nat.card {e : E // A.positive e = false ∧ Odd (positiveRepresentative (A.seed e))})) :
    Even (∑ e, (A.network 0).start e) := by
  classical
  have hdec :
      (∑ e : A.Edge 0, (A.network 0).start e) =
        ∑ e : E, (lowerRepresentative (A.seed e) +
          if A.positive e = true then lowerRepresentative (A.seed e).rev else 0) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero, network, auxResidue]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype (p := fun e : E => A.positive e = true) _ (fun e => by simp) _
  let P (e : E) := A.positive e = false ∧ Odd (positiveRepresentative (A.seed e))
  let g (e : E) : ℤ := if P e then 1 else 0
  have hg : (∑ e, g e) = (Nat.card {e : E // P e} : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp [g]
  have hmod : (∑ e : A.Edge 0, (A.network 0).start e) ≡ (∑ e, g e) [ZMOD 2] := by
    rw [hdec]
    apply sum_modEq 2 Finset.univ
    intro e _
    dsimp [g,P]
    cases hp : A.positive e <;>
      generalize A.seed e = r <;> fin_cases r <;> decide
  rw [Int.even_iff, hmod, hg]
  exact Int.even_iff.mp (by exact_mod_cast hpar)

end Remaining.Data

namespace SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

private def mainPositive (e : E) : Bool := !(G.outward e false == G.outward e true)

private theorem mainPositive_eq_false (e : E) : G.mainPositive e = false ↔ G.negative e := by
  cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
    simp [mainPositive, negative, h0, h1]

private theorem sign_normalized (e : E) (z : ℤ) :
    G.sign e true * (G.sign e false * z) = (if G.mainPositive e then -z else z) := by
  cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
    simp [mainPositive, sign, h0, h1]

private theorem norm_nonzero (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (e : E) :
    1 ≤ (G.sign e false * x e) % 6 ∧ (G.sign e false * x e) % 6 ≤ 5 := by
  obtain ⟨h0,h1⟩ := hx e
  rcases G.sign_eq e false with hs | hs <;> simp only [hs, one_mul, neg_one_mul] <;> omega

private def normalizeResidue (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (e : E) : Fin 5 :=
  ⟨((G.sign e false * x e) % 6 - 1).toNat, by
    obtain ⟨hL,hU⟩ := G.norm_nonzero x hx e
    omega⟩

private theorem normalizeResidue_val (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (e : E) :
    Remaining.Data.positiveRepresentative (G.normalizeResidue x hx e) = (G.sign e false * x e) % 6 := by
  change (((G.sign e false * x e) % 6 - 1).toNat : ℤ) + 1 = _
  obtain ⟨hL,hU⟩ := G.norm_nonzero x hx e
  omega

private def noPortData (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) :
    Remaining.Data V E Empty Empty where
  ends := G.vertex
  positive := G.mainPositive
  heavyAt := Empty.elim
  lightAt := Empty.elim
  fixedPort := none
  seed := G.normalizeResidue x hx
  lightSeed := Empty.elim

private theorem noPortData_net (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (f : E → ℤ) (v : V) :
    (G.noPortData x hx).remainderNet v f Empty.elim Empty.elim =
      G.net (fun e => G.sign e false * f e) v := by
  simp only [Remaining.Data.remainderNet, Remaining.Data.fixedAt, noPortData,
    Fintype.sum_empty, zero_add, add_zero, net, contrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [G.sign_normalized, ← mul_assoc, G.sign_mul_self, one_mul] <;> rfl

private theorem noPortData_seedConserved (x : E → ℤ)
    (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (hmod : ∀ v, 6 ∣ G.net x v) :
    (G.noPortData x hx).SeedConserved := by
  intro v
  let f (e : E) := Remaining.Data.positiveRepresentative ((G.noPortData x hx).seed e)
  have he : ∀ e, G.sign e false * f e ≡ x e [ZMOD 6] := by
    intro e
    have hs : f e ≡ G.sign e false * x e [ZMOD 6] := by
      change Remaining.Data.positiveRepresentative (G.normalizeResidue x hx e) % 6 =
        (G.sign e false * x e) % 6
      rw [G.normalizeResidue_val, Int.emod_emod]
    simpa only [← mul_assoc, G.sign_mul_self, one_mul] using hs.mul_left (G.sign e false)
  have hm : G.net (fun e => G.sign e false * f e) v ≡ G.net x v [ZMOD 6] := by
    apply sum_modEq 6 Finset.univ
    intro e _
    unfold contrib
    exact Int.ModEq.add
      (by split <;> first | exact (he e).mul_left (G.sign e false) | rfl)
      (by split <;> first | exact (he e).mul_left (G.sign e true) | rfl)
  let gl (l : Empty) : ℤ := Remaining.Data.positiveRepresentative
    (Remaining.Data.lightResidue ((G.noPortData x hx).lightSeed l))
  change (G.noPortData x hx).remainderNet v f (fun _ => 0) gl % 6 = 0
  have hE (g : Empty → ℤ) : g = Empty.elim := funext (fun a => a.elim)
  rw [hE (fun _ => 0), hE gl, G.noPortData_net x hx f]
  rw [hm, Int.emod_eq_zero_of_dvd (hmod v)]

private theorem noPortData_largeCut (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (hconn : G.ThreeEdgeConnected) : (G.noPortData x hx).IsLargeCut := by
  classical
  intro P hsome hproper
  let S : Finset V := univ.filter P
  have hS (v : V) : v ∈ S ↔ P v := by simp [S]
  have hn : S.Nonempty := ⟨hsome.choose,(hS _).mpr hsome.choose_spec⟩
  have hproper' : S ≠ univ := by
    intro heq
    have h := hproper.choose_spec
    exact h ((hS _).mp (heq ▸ mem_univ _))
  have hcut := hconn.2 S hn hproper'
  have hEq : (G.noPortData x hx).internalCutSize P = (G.boundary S).card := by
    unfold Remaining.Data.internalCutSize boundary
    apply congrArg Finset.card
    ext e
    erw [Finset.mem_filter,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,hS]
    change (∃ b : Bool, ¬ P (G.vertex e b) ∧ P (G.vertex e (!b))) ↔
      (P (G.vertex e false) ≠ P (G.vertex e true))
    by_cases h0 : P (G.vertex e false) <;> by_cases h1 : P (G.vertex e true) <;> simp [h0,h1]
  rw [hEq]
  omega

private theorem noPortData_parity (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (h : Even (Nat.card {e : E // G.negative e ∧ Odd (x e)})) :
    Even (∑ e, ((G.noPortData x hx).network 0).start e) := by
  apply (G.noPortData x hx).noPorts_start_even
  have hodd (e : E) : Odd (Remaining.Data.positiveRepresentative ((G.noPortData x hx).seed e)) ↔
      Odd (x e) := by
    change Odd (Remaining.Data.positiveRepresentative (G.normalizeResidue x hx e)) ↔ _
    rw [G.normalizeResidue_val, Int.odd_iff, Int.odd_iff]
    rcases G.sign_eq e false with hs | hs <;>
      simp only [hs, one_mul, neg_one_mul] <;> omega
  have heq : (fun e => (G.noPortData x hx).positive e = false ∧
      Odd (Remaining.Data.positiveRepresentative ((G.noPortData x hx).seed e))) =
      (fun e => G.negative e ∧ Odd (x e)) := by
    funext e
    exact propext (and_congr (G.mainPositive_eq_false e) (hodd e))
  exact heq.symm ▸ h

/-- The 3-edge-connected case needs only the balanced mod-six seed theorem:
the same factor lift replaces the separate appeal to DeVos–Nurse–Šámal. -/
theorem hasFlow_of_balancedModSix_threeConnected (hconn : G.ThreeEdgeConnected)
    (hseed : G.HasBalancedModSix) : G.HasFlow 8 := by
  obtain ⟨x,hx,hmod,hpar⟩ := hseed
  obtain ⟨f,hf,hn⟩ := (G.noPortData x hx).noPorts_extension rfl
    (G.noPortData_largeCut x hx hconn) (G.noPortData_seedConserved x hx hmod)
    (G.noPortData_parity x hx hpar)
  refine ⟨(fun e => G.sign e false * f e), fun v => ?_, fun e => ?_⟩
  · exact (G.noPortData_net x hx f v).symm.trans (hn v)
  · rcases G.sign_eq e false with hs | hs <;> simpa [hs, InRange] using hf e

end SignedGraph

theorem threeConnectedEight_of_deVos (h : DeVosBalancedSix.{u}) : ThreeConnectedEight.{u} := by
  intro V E _ _ _ G hconn haq
  exact G.hasFlow_of_balancedModSix_threeConnected hconn (h _ _ G haq)

end Flow8

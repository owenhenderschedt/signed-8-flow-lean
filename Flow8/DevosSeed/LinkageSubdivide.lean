import Flow8.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Pigeonhole

namespace Flow8.DevosSeed.Linkage

open Flow8

/-- The five parts of the K₂,₃ quotient. -/
abbrev Box := Bool ⊕ Fin 3

/-- An unordered link joining left part i and right part j. -/
def BoxLink (i : Bool) (j : Fin 3) (a b : Box) : Prop :=
  (a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)

theorem boxLink_symm (i : Bool) (j : Fin 3) (a b : Box) :
    BoxLink i j a b ↔ BoxLink i j b a := by
  unfold BoxLink
  tauto

theorem boxLink_ne {i : Bool} {j : Fin 3} {a b : Box} (h : BoxLink i j a b) : a ≠ b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Partition data for the obstruction in Watkins–Mesner, stated on an
incidence multigraph so the six edge counts retain actual multiplicities. -/
structure K23Partition {V E : Type*} (G : SignedGraph V E) (t : Fin 3 → V) where
  box : V → Box
  terminal : ∀ j, box (t j) = .inr j
  noOther : ∀ e : E, box (G.vertex e false) ≠ box (G.vertex e true) →
    ∃ i j, BoxLink i j (box (G.vertex e false)) (box (G.vertex e true))
  unique : ∀ (i : Bool) (j : Fin 3),
    Nat.card {e : E // BoxLink i j (box (G.vertex e false)) (box (G.vertex e true))} = 1

variable {V E : Type*} (G : SignedGraph V E)

/-- Subdivide each concrete edge into two incidences, without identifying
parallel edges. Its vertices carry the original vertex or the edge ID. -/
def subdivided : SignedGraph (V ⊕ E) (E × Bool) where
  vertex e b := if b then .inr e.1 else .inl (G.vertex e.1 e.2)
  outward _ b := b

@[simp] theorem subdivided_vertex_false (a : E × Bool) :
    (subdivided G).vertex a false = .inl (G.vertex a.1 a.2) := rfl

@[simp] theorem subdivided_vertex_true (a : E × Bool) :
    (subdivided G).vertex a true = .inr a.1 := rfl

/-- Subdivision of a loopless multigraph produces a simple graph at the
level of unordered edge endpoints, even when G has parallel edges. -/
theorem subdivided_injective_endpoints (hloop : ∀ e, G.vertex e false ≠ G.vertex e true) :
    Function.Injective (fun e : E × Bool =>
      s((subdivided G).vertex e false, (subdivided G).vertex e true)) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ he
  change s(Sum.inl (G.vertex e b), Sum.inr e) =
    s((Sum.inl (G.vertex f c) : V ⊕ E), Sum.inr f) at he
  rcases Sym2.eq_iff.mp he with ⟨h, hf⟩ | ⟨h, _⟩
  · have hf' := Sum.inr.inj hf
    subst f
    have hv : G.vertex e b = G.vertex e c := Sum.inl.inj h
    have hbc : b = c := by
      cases b <;> cases c <;> first | rfl | exact (hloop e hv).elim | exact (hloop e hv.symm).elim
    simp [hbc]
  · contradiction

private theorem link_replace_endpoint {a b m : Box} (hm : m = a ∨ m = b)
    (i : Bool) (j : Fin 3) :
    (BoxLink i j a m ∨ BoxLink i j b m) ↔ BoxLink i j a b := by
  rcases hm with hm | hm
  · subst m
    have hh : ¬ BoxLink i j a a := fun h => boxLink_ne h rfl
    rw [or_iff_right hh, boxLink_symm]
  · subst m
    have hh : ¬ BoxLink i j b b := fun h => boxLink_ne h rfl
    rw [or_iff_left hh]

/-- When each subdivision vertex stays with an adjacent original vertex,
forgetting subdivision vertices transfers the entire obstruction and
preserves its exact crossing edge counts. -/
def K23Partition.ofSubdivided {t : Fin 3 → V}
    (Q : K23Partition (subdivided G) (Sum.inl ∘ t))
    (hAnchor : ∀ e, Q.box (.inr e) = Q.box (.inl (G.vertex e false)) ∨
      Q.box (.inr e) = Q.box (.inl (G.vertex e true))) :
    K23Partition G t where
  box v := Q.box (.inl v)
  terminal := Q.terminal
  noOther := by
    intro e he
    have hA := hAnchor e
    have hF : ∀ i j,
        (BoxLink i j (Q.box (.inl (G.vertex e false))) (Q.box (.inr e)) ∨
          BoxLink i j (Q.box (.inl (G.vertex e true))) (Q.box (.inr e))) ↔
        BoxLink i j (Q.box (.inl (G.vertex e false))) (Q.box (.inl (G.vertex e true))) :=
      fun i j => link_replace_endpoint hA i j
    rcases hA with hm | hm
    · have hne : Q.box (.inl (G.vertex e true)) ≠ Q.box (.inr e) :=
        fun h => he (hm.symm.trans h.symm)
      obtain ⟨i,j,h⟩ := Q.noOther (e,true) hne
      exact ⟨i,j,(hF i j).mp (.inr h)⟩
    · have hne : Q.box (.inl (G.vertex e false)) ≠ Q.box (.inr e) :=
        fun h => he (h.trans hm)
      obtain ⟨i,j,h⟩ := Q.noOther (e,false) hne
      exact ⟨i,j,(hF i j).mp (.inl h)⟩
  unique := by
    intro i j
    let U := {u : E × Bool // BoxLink i j
      (Q.box ((subdivided G).vertex u false)) (Q.box ((subdivided G).vertex u true))}
    let W := {e : E // BoxLink i j
      (Q.box (.inl (G.vertex e false))) (Q.box (.inl (G.vertex e true)))}
    let g : U → W := fun u => ⟨u.val.1,
      (link_replace_endpoint (hAnchor u.val.1) i j).mp
        (by obtain ⟨⟨e, b⟩, hb⟩ := u; cases b; exact .inl hb; exact .inr hb)⟩
    have hint (u v : U) (h : g u = g v) : u = v := by
      obtain ⟨⟨e,b⟩,hb⟩ := u
      obtain ⟨⟨f,c⟩,hc⟩ := v
      have hef : e = f := congrArg (fun w : W => w.val) h
      subst f
      have hbc : b = c := by
        by_contra hne
        cases b <;> cases c <;> try exact hne rfl
        · simp only [subdivided_vertex_false, subdivided_vertex_true] at hb hc
          rcases hAnchor e with hf | ht
          · exact boxLink_ne hb hf.symm
          · exact boxLink_ne hc ht.symm
        · simp only [subdivided_vertex_false, subdivided_vertex_true] at hb hc
          rcases hAnchor e with hf | ht
          · exact boxLink_ne hc hf.symm
          · exact boxLink_ne hb ht.symm
      exact Subtype.ext (Prod.ext rfl hbc)
    have hsurj (w : W) : ∃ u, g u = w := by
      obtain ⟨e,he⟩ := w
      rcases (link_replace_endpoint (hAnchor e) i j).mpr he with hb | hb
      · exact ⟨⟨(e,false), hb⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(e,true), hb⟩, Subtype.ext rfl⟩
    change Nat.card W = 1
    rw [← Nat.card_congr (Equiv.ofBijective g ⟨hint,hsurj⟩)]
    exact Q.unique i j

private theorem boxLink_right_eq {i : Bool} {j k : Fin 3} {a b : Box}
    (h₁ : BoxLink i j a b) (h₂ : BoxLink i k a b) : j = k := by
  unfold BoxLink at h₁ h₂
  rcases h₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases h₂ with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact Sum.inr.inj (hb.symm.trans hb')
  · have h : (Sum.inl i : Box) = Sum.inr k := ha.symm.trans ha'
    contradiction
  · have h : (Sum.inr j : Box) = Sum.inl i := ha.symm.trans ha'
    contradiction
  · exact Sum.inr.inj (ha.symm.trans ha')

private theorem exists_another_in_subdivided_part [Fintype E] {t : Fin 3 → V}
    (Q : K23Partition (subdivided G) (Sum.inl ∘ t)) (e : E) :
    ∃ v : V ⊕ E, Q.box v = Q.box (.inr e) ∧ v ≠ .inr e := by
  classical
  cases hbox : Q.box (.inr e) with
  | inr j => exact ⟨.inl (t j), Q.terminal j, by simp⟩
  | inl i =>
    by_contra hno
    have hsingleton (v : V ⊕ E) (h : Q.box v = .inl i) : v = .inr e := by
      by_contra hv
      exact hno ⟨v,h,hv⟩
    let U (j : Fin 3) := {u : E × Bool // BoxLink i j
        (Q.box ((subdivided G).vertex u false)) (Q.box ((subdivided G).vertex u true))}
    have hU (j : Fin 3) : Nonempty (U j) := by
      have h : Nat.card (U j) = 1 := Q.unique i j
      exact (Nat.card_pos_iff.mp (by omega)).1
    let u (j : Fin 3) : U j := Classical.choice (hU j)
    have he (j : Fin 3) : (u j).val.1 = e := by
      have h := (u j).property
      change BoxLink i j (Q.box (.inl (G.vertex (u j).val.1 (u j).val.2)))
        (Q.box (.inr (u j).val.1)) at h
      rcases h with ⟨h₁,_⟩ | ⟨_,h₂⟩
      · have hz := hsingleton _ h₁
        contradiction
      · exact Sum.inr.inj (hsingleton _ h₂)
    let f (j : Fin 3) := (u j).val.2
    have hf : Function.Injective f := by
      intro j k hjk
      have hv : (u j).val = (u k).val := Prod.ext ((he j).trans (he k).symm) hjk
      exact boxLink_right_eq (u j).property (hv.symm ▸ (u k).property)
    have hh := Fintype.card_le_of_injective f hf
    simp at hh

/-- In a connected five-part partition of a subdivision, a midpoint
cannot be isolated from both ends in its part. -/
theorem subdivided_partition_anchor_of_connected [Fintype E] {t : Fin 3 → V}
    (Q : K23Partition (subdivided G) (Sum.inl ∘ t))
    (hConn : ∀ b : Box, ((subdivided G).underlying.induce {v | Q.box v = b}).Preconnected) :
    ∀ e, Q.box (.inr e) = Q.box (.inl (G.vertex e false)) ∨
      Q.box (.inr e) = Q.box (.inl (G.vertex e true)) := by
  intro e
  obtain ⟨v, hv, hne⟩ := exists_another_in_subdivided_part G Q e
  let a : {w : V ⊕ E // Q.box w = Q.box (.inr e)} := ⟨.inr e, rfl⟩
  let b : {w : V ⊕ E // Q.box w = Q.box (.inr e)} := ⟨v, hv⟩
  have hab : a ≠ b := fun h => hne (congrArg (fun w => w.val) h).symm
  obtain ⟨p⟩ := hConn _ a b
  have hstep := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hab)
  have ha : (subdivided G).underlying.Adj (.inr e) p.snd.val := hstep
  obtain ⟨_, ⟨f,d⟩, h, he, hp⟩ := ha
  cases h
  · change Sum.inl (G.vertex f d) = Sum.inr e at he
    contradiction
  · change Sum.inr f = Sum.inr e at he
    have hfe := Sum.inr.inj he
    subst f
    change Sum.inl (G.vertex e d) = p.snd.val at hp
    have hsame : Q.box (.inl (G.vertex e d)) = Q.box (.inr e) :=
      (congrArg Q.box hp).trans p.snd.property
    cases d
    · exact Or.inl hsame.symm
    · exact Or.inr hsame.symm

/-- Transfer the simple-subdivision five-part obstruction back to the
original graph given connectedness of the five induced parts. -/
def K23Partition.suppressSubdivided [Fintype E] {t : Fin 3 → V}
    (Q : K23Partition (subdivided G) (Sum.inl ∘ t))
    (hConn : ∀ b : Box, ((subdivided G).underlying.induce {v | Q.box v = b}).Preconnected) :
    K23Partition G t :=
  K23Partition.ofSubdivided G Q (subdivided_partition_anchor_of_connected G Q hConn)

end Flow8.DevosSeed.Linkage

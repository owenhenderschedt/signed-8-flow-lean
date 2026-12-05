import Flow8.Basic
import Flow8.Pairing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Flow8

/-- A finite set of even cardinality admits a fixed-point-free pairing. -/
lemma even_exists_pairing (α : Type*) [Fintype α] (h : Even (Fintype.card α)) :
    ∃ p : α → α, (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) := by
  obtain ⟨k, hk⟩ := h
  let m : α ≃ (Fin k × Bool) := Fintype.equivOfCardEq (by simpa [Fintype.card_prod, Nat.mul_two] using hk)
  refine ⟨fun a => m.symm ((m a).1, !(m a).2), ?_, ?_⟩
  · intro a
    simp
  · intro a h
    have hp := congrArg (fun a : α => (m a).2) h
    simp at hp

namespace SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- Even incidence count in a subgraph specified by its selected edges. -/
def EvenSupport (S : Finset E) : Prop := by
  classical
  exact ∀ v, Even ((Finset.univ.filter (fun a : E × Bool => a.1 ∈ S ∧ G.vertex a.1 a.2 = v)).card)

/-- Orient an even support in a positive bidirection to obtain a unit circulation. -/
theorem euler_circulation (S : Finset E) (heven : G.EvenSupport S)
    (hpos : ∀ e ∈ S, G.outward e false ≠ G.outward e true) :
    ∃ x : E → ℤ, G.IsFlow x ∧
      (∀ e ∈ S, x e = 1 ∨ x e = -1) ∧ (∀ e ∉ S, x e = 0) := by
  classical
  let D := {a : E × Bool // a.1 ∈ S}
  let vert : D → V := fun a => G.vertex a.val.1 a.val.2
  let Fib := fun v : V => {a : D // vert a = v}
  have hcard (v : V) : Even (Fintype.card (Fib v)) := by
    let T := Finset.univ.filter (fun a : E × Bool => a.1 ∈ S ∧ G.vertex a.1 a.2 = v)
    let m : Fib v ≃ T :=
      { toFun := fun a => ⟨a.val.val, by simpa [T, vert] using And.intro a.val.property a.property⟩
        invFun := fun a =>
          let hx : a.val.1 ∈ S ∧ G.vertex a.val.1 a.val.2 = v := (Finset.mem_filter.mp a.property).2
          ⟨⟨a.val, hx.1⟩, hx.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr m, Fintype.card_coe]
    refine Eq.mp (congrArg (fun z : Finset (E × Bool) => Even z.card) ?_) (heven v)
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  choose pt hint hfix using fun v => even_exists_pairing (Fib v) (hcard v)
  let f : D → D := fun a => ⟨(a.val.1, !a.val.2), a.property⟩
  let g : D → D := fun a => (pt (vert a) ⟨a, rfl⟩).val
  have hgv (a : D) : vert (g a) = vert a := (pt (vert a) ⟨a, rfl⟩).property
  have hsub {a : D} : (⟨g a, hgv a⟩ : Fib (vert a)) = pt (vert a) ⟨a, rfl⟩ := rfl
  have hgin (a : D) : g (g a) = a := by
    have ht (v w : V) (h : w = v) (x : D) (hx : vert x = w) :
        (pt w ⟨x, hx⟩).val = (pt v ⟨x, hx.trans h⟩).val := by
      cases h
      rfl
    change (pt (vert (g a)) ⟨g a, rfl⟩).val = a
    rw [ht (vert a) (vert (g a)) (hgv a) (g a) rfl, hsub]
    exact congrArg Subtype.val (hint (vert a) ⟨a, rfl⟩)
  have hgne (a : D) : g a ≠ a := by
    intro hh
    apply hfix (vert a) ⟨a, rfl⟩
    exact Subtype.ext hh
  have hfin (a : D) : f (f a) = a := by
    apply Subtype.ext
    simp [f]
  have hfne (a : D) : f a ≠ a := by
    intro h
    have hh := congrArg (fun a : D => a.val.2) h
    simp [f] at hh
  obtain ⟨b, hbf, hbg⟩ := exists_flip_pairings f g hfin hgin hfne hgne
  let val (e : E) : ℤ := if h : e ∈ S then
    (if b ⟨(e, false), h⟩ = G.outward e false then 1 else -1) else 0
  let c (a : D) : ℤ := if b a then 1 else -1
  have hcontrib (e : E) (h : e ∈ S) (i : Bool) : G.contrib val e i = c ⟨(e, i), h⟩ := by
    have hp := hpos e h
    have hh := hbf ⟨(e, false), h⟩
    change b ⟨(e, true), h⟩ = !(b ⟨(e, false), h⟩) at hh
    cases he : b ⟨(e, false), h⟩ <;> cases h0 : G.outward e false <;>
      cases h1 : G.outward e true <;> cases i <;>
      simp_all [val, c, contrib, sign]
  have hcs (v : V) : (∑ a : Fib v, c a.val) = 0 := by
    let m : Fib v ≃ Fib v := ⟨pt v, pt v, hint v, hint v⟩
    have hsum : (∑ a : Fib v, c (m a).val) = ∑ a : Fib v, c a.val :=
      Equiv.sum_comp m (fun a : Fib v => c a.val)
    have hc (a : Fib v) : c (m a).val = -c a.val := by
      have h := hbg a.val
      have hv : (m a).val = g a.val := by
        rcases a with ⟨a, rfl⟩
        rfl
      rw [hv]
      cases hba : b a.val <;> simp_all [c]
    simp_rw [hc, Finset.sum_neg_distrib] at hsum
    omega
  refine ⟨val, ?_, ?_, ?_⟩
  · intro v
    rw [← hcs v]
    -- Sum first over all edge ends, then restrict to the fibre at `v`.
    let T : Finset (E × Bool) := Finset.univ.filter
      (fun a => a.1 ∈ S ∧ G.vertex a.1 a.2 = v)
    have hrestrict : (∑ a : Fib v, c a.val) = ∑ a ∈ T, G.contrib val a.1 a.2 := by
      apply Finset.sum_bij (fun a _ => a.val.val)
      · intro a _
        simpa [T, vert] using And.intro a.val.property a.property
      · intro a _ b _ h
        exact Subtype.ext (Subtype.ext h)
      · intro a ha
        have hh : a.1 ∈ S ∧ G.vertex a.1 a.2 = v := by simpa [T] using ha
        exact ⟨⟨⟨a, hh.1⟩, hh.2⟩, Finset.mem_univ _, rfl⟩
      · intro a _
        exact (hcontrib a.val.val.1 a.val.property a.val.val.2).symm
    rw [hrestrict, Finset.sum_filter, Fintype.sum_prod_type]
    unfold net
    apply Finset.sum_congr rfl
    intro e _
    simp only [Fintype.sum_bool]
    by_cases hS : e ∈ S <;> simp [hS, val, contrib] <;> ac_rfl
  · intro e h
    simp only [val, dif_pos h]
    split <;> simp
  · intro e h
    simp [val, h]

end SignedGraph
end Flow8

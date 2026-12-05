import Flow8.CutPieceParitySeed
import Flow8.CutPieceLift
import Mathlib.Data.Fintype.Sum

open scoped BigOperators

namespace Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

/-- An edge is positive exactly when its two incidence signs differ. -/
abbrev PositiveEdge := {e : E // G.outward e false ≠ G.outward e true}

/-- Distinguish original and subdivision vertices, and distinguish the
first segment of each edge from the second segment of a positive edge. -/
abbrev SubdivisionVertex := V ⊕ G.PositiveEdge
abbrev SubdivisionEdge := E ⊕ G.PositiveEdge

def subdivisionEnds : G.SubdivisionEdge → Bool → G.SubdivisionVertex
  | .inl e, false => .inl (G.vertex e false)
  | .inl e, true => if h : G.outward e false ≠ G.outward e true then
      .inr ⟨e,h⟩ else .inl (G.vertex e true)
  | .inr p, false => .inr p
  | .inr p, true => .inl (G.vertex p true)

def subdivisionNetwork (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5) :
    FactorNetwork G.SubdivisionVertex G.SubdivisionEdge where
  ends := G.subdivisionEnds
  mult e := representativeCapacity (r e)
  start e := lowerRepresentative (r e)
  fixed v := v.elim fixed (fun _ => 0)

/-- Values on the negative subdivided edges are the original signed
incidence contributions. -/
def splitValues (x : E → ℤ) : G.SubdivisionEdge → ℤ
  | .inl e => G.sign e false * x e
  | .inr p => G.sign p true * x p

def unsplitValues (z : G.SubdivisionEdge → ℤ) (e : E) : ℤ :=
  G.sign e false * z (.inl e)

section Finite

variable [Fintype E] [DecidableEq E] [DecidableEq V]

theorem split_net_original (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5)
    (z : G.SubdivisionEdge → ℤ) (v : V) :
    (G.subdivisionNetwork fixed r).net (.inl v) z =
      fixed v + (∑ e : E,
        ((if G.vertex e false = v then z (.inl e) else 0) +
        (if G.vertex e true = v then
          if h : G.outward e false ≠ G.outward e true then z (.inr ⟨e,h⟩) else z (.inl e)
        else 0))) := by
  classical
  let posVal (e : E) : ℤ := if h : G.outward e false ≠ G.outward e true then
       if G.vertex e true = v then z (.inr ⟨e,h⟩) else 0 else 0
  have hp : (∑ pe : G.PositiveEdge, if G.vertex pe true = v then z (.inr pe) else 0)
      = ∑ e : E, posVal e := by
    have hp' : (∑ e ∈ Finset.univ.filter (fun e => G.outward e false ≠ G.outward e true),
        posVal e) = ∑ pe : G.PositiveEdge, if G.vertex pe true = v then z (.inr pe) else 0 := by
      calc
        _ = ∑ pe : G.PositiveEdge, posVal pe := Finset.sum_subtype _ (by simp) _
        _ = _ := Finset.sum_congr rfl (fun pe _ => by simp [posVal, pe.property])
    rw [← hp', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : G.outward e false ≠ G.outward e true <;> simp [he,posVal]
  unfold FactorNetwork.net FactorNetwork.incidenceSum subdivisionNetwork
  simp only [Sum.elim_inl, Fintype.sum_sum_type, Fintype.sum_bool]
  have hz (pe : G.PositiveEdge) :
      ((if G.subdivisionEnds (.inr pe) true = .inl v then z (.inr pe) else 0) +
       (if G.subdivisionEnds (.inr pe) false = .inl v then z (.inr pe) else 0)) =
        if G.vertex pe true = v then z (.inr pe) else 0 := by
    simp [subdivisionEnds]
  simp_rw [hz]
  rw [hp, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [subdivisionEnds, Sum.inl.injEq]
  by_cases he : G.outward e false ≠ G.outward e true <;>
    by_cases hv : G.vertex e true = v <;> simp [he,hv,posVal, add_comm]

theorem split_net_middle (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5)
    (z : G.SubdivisionEdge → ℤ) (pe : G.PositiveEdge) :
    (G.subdivisionNetwork fixed r).net (.inr pe) z = z (.inl pe) + z (.inr pe) := by
  classical
  have hm (e : E) : G.subdivisionEnds (.inl e) true = .inr pe ↔ e = pe.val := by
    by_cases h : G.outward e false ≠ G.outward e true
    · simp [subdivisionEnds, h, Subtype.ext_iff]
    · refine ⟨fun he => by simp [subdivisionEnds, h] at he, ?_⟩
      intro he
      subst e
      exact (h pe.property).elim
  simp only [FactorNetwork.net, FactorNetwork.incidenceSum, subdivisionNetwork,
    Fintype.sum_sum_type, Fintype.sum_bool, hm]
  simp [subdivisionEnds]

theorem split_subdivision_net (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5) (x : E → ℤ)
    (v : V) :
    (G.subdivisionNetwork fixed r).net (.inl v) (G.splitValues x) = fixed v + G.net x v := by
  rw [G.split_net_original]
  unfold net contrib
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hpos : G.outward e false ≠ G.outward e true
  · simp [hpos,splitValues]
  · have hs : G.sign e true = G.sign e false := by
      simp [sign, not_not.mp hpos]
    simp [hpos,hs,splitValues]

theorem split_subdivision_net_middle (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5)
    (x : E → ℤ) (pe : G.PositiveEdge) :
    (G.subdivisionNetwork fixed r).net (.inr pe) (G.splitValues x) = 0 := by
  rw [G.split_net_middle]
  have hp := pe.property
  cases h₀ : G.outward pe false <;> cases h₁ : G.outward pe true <;>
    simp_all [splitValues, sign]

theorem restore_subdivision_net (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5)
    (z : G.SubdivisionEdge → ℤ) (hmid : ∀ p : G.PositiveEdge,
      (G.subdivisionNetwork fixed r).net (.inr p) z = 0) (v : V) :
    fixed v + G.net (G.unsplitValues z) v =
      (G.subdivisionNetwork fixed r).net (.inl v) z := by
  rw [G.split_net_original]
  unfold net contrib unsplitValues
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have h0 : G.sign e false * (G.sign e false * z (.inl e)) = z (.inl e) := by
    rw [← mul_assoc, G.sign_mul_self, one_mul]
  by_cases hpos : G.outward e false ≠ G.outward e true
  · let pe : G.PositiveEdge := ⟨e,hpos⟩
    have he : G.sign e true = -G.sign e false := by
      cases h₀ : G.outward e false <;> cases h₁ : G.outward e true
      · exact (hpos (h₀.trans h₁.symm)).elim
      · simp [sign, h₀, h₁]
      · simp [sign, h₀, h₁]
      · exact (hpos (h₀.trans h₁.symm)).elim
    have hs : z (.inr pe) = -z (.inl e) := by
      have h := hmid pe
      rw [G.split_net_middle] at h
      change z (.inl e) + z (.inr pe) = 0 at h
      omega
    dsimp [pe] at hs
    simp [he, hpos, h0, hs]
  · have he : G.sign e true = G.sign e false := by
      simp [sign, not_not.mp hpos]
    simp [he, hpos, h0]

end Finite

end Flow8.SignedGraph

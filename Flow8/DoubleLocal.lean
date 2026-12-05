import Flow8.DoubleExtension
import Flow8.ShoreGeometry

open scoped BigOperators

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E) (S : Finset V)

theorem cutPiece_leftShore_connected (hconn : G.underlying.Connected)
    (hp : G.CutPiece S) : (G.leftShoreGraph S).underlying.Connected := by
  rw [G.underlying_leftShoreGraph S]
  exact hp.connected G hconn

/-- The boundary of a double cut-piece consists exactly of the two
specified ports, even when they are parallel in the ambient graph. -/
theorem double_port_univ [DecidableEq E] (hsize : (G.boundary S).card = 2)
    (p q : G.Ports S) (hne : p ≠ q) :
    (Finset.univ : Finset (G.Ports S)) = {p,q} := by
  classical
  have hcard : Fintype.card (G.Ports S) = 2 := by simp [Ports,hsize]
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simpa [Finset.card_insert_of_notMem, hne] using hcard.le

/-- Index the two ports explicitly in their given order. -/
noncomputable def double_port_equiv (hsize : (G.boundary S).card = 2)
    (p q : G.Ports S) (hne : p ≠ q) : Bool ≃ G.Ports S := by
  classical
  let f : Bool → G.Ports S := fun b => if b then q else p
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [f, Ne.symm hne]
  · intro x
    have h : x ∈ (Finset.univ : Finset (G.Ports S)) := Finset.mem_univ _
    rw [G.double_port_univ S hsize p q hne, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem double_port_equiv_false (hsize : (G.boundary S).card = 2)
    (p q : G.Ports S) (hne : p ≠ q) : G.double_port_equiv S hsize p q hne false = p := rfl

theorem double_port_equiv_true (hsize : (G.boundary S).card = 2)
    (p q : G.Ports S) (hne : p ≠ q) : G.double_port_equiv S hsize p q hne true = q := rfl


/-- The mixed heavy/light extension of a double cut-piece, using exact
original edge values in the fixed bidirection. -/
theorem cutPiece_double_mixed (hmod : DeVosBalancedSix.{u})
    (hconn : G.underlying.Connected) (hcubic : G.Cubic)
    (hp : G.CutPiece S) (hsize : (G.boundary S).card = 2)
    (hunbalanced : ¬ ∃ s, G.SwitchesPositive S s)
    (light heavy : G.Ports S) (hne : light ≠ heavy)
    (l h : ℤ) (hlight : Light l) (hheavy : Heavy h) :
    ∃ x : E → ℤ, G.LocalFlow (↑S : Set V) 8 x ∧ x light.val = l ∧ x heavy.val = h := by
  classical
  let B := G.leftShoreGraph S
  have hverts : G.portAt light ≠ G.portAt heavy :=
    fun he => hne (G.cutPiece_portAt_injective hconn hcubic hp hsize he)
  let L := G.shorePortSign light * l
  let H := G.shorePortSign heavy * h
  have hL : Light L := by
    rcases G.sign_eq light.val (G.leftEnd S light.val) with hh | hh <;>
      simpa [L, shorePortSign, hh,Light] using hlight
  have hH : Heavy H := by
    rcases G.sign_eq heavy.val (G.leftEnd S heavy.val) with hh | hh <;>
      simpa [H, shorePortSign, hh,Heavy] using hheavy
  have hc : B.underlying.Connected := G.cutPiece_leftShore_connected S hconn hp
  have hu : ¬ ∃ s, B.SwitchesPositive Finset.univ s :=
    G.leftShoreGraph_unbalanced_iff.mpr hunbalanced
  have hcut2 := G.cutPiece_internal_boundary_ge_two hconn hp hsize
  have hcut3 (Y : Finset (LeftShore S)) (hn : Y.Nonempty) (ht : Y ≠ Finset.univ)
      (hl : G.portAt light ∉ Y) (hh : G.portAt heavy ∉ Y) :
      3 ≤ (B.boundary Y).card := by
    apply G.cutPiece_internal_boundary_ge_three_off_ports hconn hp Y hn ht
    intro p
    have hm : p ∈ (Finset.univ : Finset (G.Ports S)) := Finset.mem_univ _
    rw [G.double_port_univ S hsize light heavy hne, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with he | he
    · simpa [he] using hl
    · simpa [he] using hh
  obtain ⟨z,hz,hzr⟩ :=
    B.double_mixed_extension hmod (G.portAt light) (G.portAt heavy) hverts L H hL hH
      hc hu hcut2 hcut3
  let vals (p : G.Ports S) : ℤ := if p = light then l else h
  have hrL : InRange 8 l := by
    rcases hlight with hl | hl <;> simp [InRange, hl]
  have hrH : InRange 8 h := by
    unfold Heavy at hheavy
    simp [InRange,hheavy]
  have hvals (p : G.Ports S) : InRange 8 (vals p) := by
    by_cases hp : p=light <;> simp [vals,hp,hrL,hrH]
  have hnet (v : LeftShore S) :
      B.net z v + (∑ p : G.Ports S, if G.portAt p = v then
        G.shorePortSign p * vals p else 0) = 0 := by
    rw [G.double_port_univ S hsize light heavy hne, Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton]
    simpa [fixedPair,L,H,vals,hne.symm] using hz v
  obtain ⟨x,hx,hports⟩ := G.localFlow_of_shore_solution hsize 8 z vals hzr hvals hnet
  exact ⟨x,hx,by simpa [vals] using hports light,
    by simpa [vals,hne.symm] using hports heavy⟩

end Flow8.SignedGraph

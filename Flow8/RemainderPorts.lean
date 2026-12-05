import Flow8.ForestAssembly
import Flow8.TwoShoreNormalize

namespace Flow8.SignedGraph

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)

theorem remainder_not_double (i : G.RemainderPart (P := P)) :
    ¬ G.IsDoublePart (P := P) i.val := by
  obtain ⟨i, hi⟩ := i
  cases i
  · exact hi.elim
  · simp [IsDoublePart]

/-- At a remainder all crossing ports are terminals, hence its terminal
ports are exactly the edges of its original boundary. -/
noncomputable def remainderPortEquivBoundary (i : G.RemainderPart (P := P)) :
    G.RemainderPort hP i ≃ G.Ports (G.part P i.val) :=
  let localEquiv : G.RemainderPort hP i ≃ G.LocalPort hP i.val := {
    toFun := fun a => ⟨a.val.val, a.property⟩
    invFun := fun a => ⟨⟨a.val, (G.quotientPieceMate_fixed_iff hP a.val).mpr
      (a.property.symm ▸ G.remainder_not_double i)⟩, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  localEquiv.trans (G.portEquivBoundary hP i.val)

@[simp] theorem remainderPortEquivBoundary_val (i : G.RemainderPart (P := P))
    (a : G.RemainderPort hP i) :
    (G.remainderPortEquivBoundary hP i a).val = a.val.val.val.1 := rfl

/-- The original inside end of the terminal port, as a local vertex. -/
noncomputable def remainderPortAt (i : G.RemainderPart (P := P))
    (a : G.RemainderPort hP i) : LeftShore (G.part P i.val) :=
  ⟨G.atVertex a.val.val.val, (G.partLabel_eq_iff hP).mp a.property⟩

theorem remainderShore_connected (hPart : G.IsCutPieceFamily P) (hc : G.underlying.Connected)
    (i : G.RemainderPart (P := P)) :
    (G.leftShoreGraph (G.part P i.val)).underlying.Connected := by
  rw [G.underlying_leftShoreGraph]
  exact G.part_connected hPart hc i.val

theorem remainderShore_boundary_ge_three
    (hmax : G.MaximalCutPieceFamily P) (hn : P.Nonempty) (hc : G.underlying.Connected)
    (i : G.RemainderPart (P := P)) (S : Finset V) (hSn : S.Nonempty)
    (hS : S ⊆ G.part P i.val) : 3 ≤ (G.boundary S).card := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | inl c => exact hi.elim
  | inr c => exact G.remaining_component_boundary_ge_three hmax hn hc c hSn hS

end Flow8.SignedGraph

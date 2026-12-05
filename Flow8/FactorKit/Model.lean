import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Prod

namespace Flow8.MFFactor

open Finset Classical

structure MultiGraph (V E : Type*) where
  ends : E → Bool → V

namespace MultiGraph

variable {V E : Type*} (G : MultiGraph V E)

/-- Darts retain their edge identifier, so parallel edges and the two ends of a loop are distinct. -/
structure Dart (G : MultiGraph V E) where
  id : E
  bit : Bool
deriving DecidableEq

instance [Fintype E] : Fintype G.Dart :=
  Fintype.ofEquiv (E × Bool) ⟨fun d => ⟨d.1,d.2⟩, fun d => ⟨d.id,d.bit⟩,
    fun d => by cases d; rfl, fun d => by cases d; rfl⟩

abbrev dart (e : E) (b : Bool) : G.Dart := ⟨e,b⟩

variable {G}

namespace Dart

def fst (d : G.Dart) := G.ends d.id d.bit
def snd (d : G.Dart) := G.ends d.id (!d.bit)
def edge (d : G.Dart) : E := d.id
def symm (d : G.Dart) : G.Dart := G.dart d.id (!d.bit)

@[simp] theorem symm_symm (d : G.Dart) : d.symm.symm = d := by
  cases d
  simp [symm]

theorem symm_ne (d : G.Dart) : d.symm ≠ d := by
  intro h
  have h' := congrArg Dart.bit h
  cases d.bit <;> simp [symm] at h'

@[simp] theorem edge_symm (d : G.Dart) : d.symm.edge = d.edge := rfl
@[simp] theorem fst_symm (d : G.Dart) : d.symm.fst = d.snd := rfl
@[simp] theorem snd_symm (d : G.Dart) : d.symm.snd = d.fst := by simp [snd, fst, symm]

end Dart

theorem dart_edge_eq_iff (d d' : G.Dart) :
    d.edge = d'.edge ↔ d = d' ∨ d = d'.symm := by
  rcases d with ⟨e,b⟩
  rcases d' with ⟨e',b'⟩
  cases b <;> cases b' <;> simp [Dart.edge, Dart.symm]

variable (G)

/-- Ordinary graph used just to compute vertex connected components.
Continuity of reachability is unchanged if loops and duplicate edges are forgotten. -/
def simple : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ d : G.Dart, d.fst = v ∧ d.snd = w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim fun d hd =>
    ⟨d.symm, hd.2, by simpa using hd.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem simple_adj {u v : V} :
    G.simple.Adj u v ↔ u ≠ v ∧ ∃ d : G.Dart, d.fst = u ∧ d.snd = v := Iff.rfl

theorem dart_reachable (d : G.Dart) : G.simple.Reachable d.fst d.snd := by
  by_cases h : d.fst = d.snd
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, d, rfl, rfl⟩

variable [Fintype E]

noncomputable def degree (v : V) : ℕ := #{d : G.Dart | d.fst = v}

@[simp] theorem dart_fst_fiber_card_eq_degree (v : V) :
    #{d : G.Dart | d.fst = v} = G.degree v := rfl

theorem degree_pos_iff_exists_dart (v : V) :
    0 < G.degree v ↔ ∃ d : G.Dart, d.fst = v := by
  rw [degree, Finset.card_pos]
  simp [Finset.Nonempty]

end MultiGraph

end Flow8.MFFactor

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
Adapted to edge-indexed multigraphs for Flow8.
Upstream: jtraverso/tutte-f-factor, dc3bbce463c80c499d3e9fa072d13f9145d907d0.
-/

import Flow8.FactorKit.Model
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push

/-!
# A copy of `q(S, T)` used by the auxiliary files of the f-factor theorem

`FFactor.oddCnt` is definitionally the same expression as `FFactor.oddCount`.
-/


open Finset SimpleGraph

namespace Flow8.MFFactor

variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]

open Classical in
/-- Auxiliary copy of `q(S, T)`. -/
noncomputable def oddCnt (G : MultiGraph V E) (f : V → ℕ) (S T : Finset V) : ℕ :=
  Nat.card {c : (G.simple.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent //
    Odd (∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
        (G.simple.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c),
      (f w + #{d : G.Dart | d.fst ∈ T ∧ d.snd = w}))}

end Flow8.MFFactor

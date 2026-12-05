import Flow8.Admissibility
import Flow8.BalanceCuts

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

def charge (v : V) (x : ℤ) : V → ℤ := fun u => if u = v then x else 0

def polarity (p : V × Bool) : V → ℤ := charge p.1 (if p.2 then 1 else -1)

/-- Net charges that can be produced using a given set of allowed edges. -/
def Realizes (allowed : Set E) (q : V → ℤ) : Prop :=
  ∃ f : E → ℤ, (∀ e ∉ allowed, f e = 0) ∧ ∀ v, G.net f v = q v

lemma realizes_addmul (allowed : Set E) {p q : V → ℤ} (a : ℤ)
    (hp : G.Realizes allowed p) (hq : G.Realizes allowed q) :
    G.Realizes allowed (fun v => p v + a * q v) := by
  obtain ⟨f, hf, hfp⟩ := hp
  obtain ⟨g, hg, hgq⟩ := hq
  exact ⟨fun e => f e + a * g e, fun e he => by simp [hf e he, hg e he],
    fun v => by rw [G.net_add_smul, hfp, hgq]⟩

lemma realizes_zero (allowed : Set E) : G.Realizes allowed (fun _ => 0) :=
  ⟨fun _ => 0, fun _ _ => rfl, fun v => by simp [net, contrib]⟩

lemma net_single [DecidableEq E] (e : E) (x : ℤ) (v : V) :
    G.net (fun f => if f = e then x else 0) v =
      charge (G.vertex e false) (G.sign e false * x) v +
      charge (G.vertex e true) (G.sign e true * x) v := by
  unfold net
  rw [Finset.sum_eq_single e]
  · simp [contrib, charge, eq_comm]
  · intro f _ h
    simp [contrib, h]
  · simp

/-- The signed double cover indexed by the chosen allowed edges. Traversing
one lifted edge sends a unit of the corresponding signed charge. -/
def signedCover (allowed : Set E) : SimpleGraph (V × Bool) where
  Adj p q := p ≠ q ∧ ∃ e ∈ allowed, ∃ h : Bool,
      G.vertex e h = p.1 ∧ G.vertex e (!h) = q.1 ∧
      (if p.2 then (1 : ℤ) else -1) * G.sign e h =
        -((if q.2 then 1 else -1) * G.sign e (!h))
  symm := ⟨by
    rintro p q ⟨hn, e, he, h, hp, hq, hh⟩
    refine ⟨hn.symm, e, he, !h, hq, by simpa using hp, ?_⟩
    rw [Bool.not_not]
    omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The underlying graph after selecting a set of concrete edges. -/
def underlyingOn (allowed : Set E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ allowed, ∃ h : Bool,
    G.vertex e h = u ∧ G.vertex e (!h) = v
  symm := ⟨by
    rintro u v ⟨h, e, he, i, h₀, h₁⟩
    exact ⟨h.symm, e, he, !i, h₁, by simpa using h₀⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma lifted_edge (allowed : Set E) {u v : V} (h : (G.underlyingOn allowed).Adj u v)
    (i : Bool) : ∃ j : Bool, (G.signedCover allowed).Adj (u, i) (v, j) := by
  obtain ⟨hn, e, he, b, h₀, h₁⟩ := h
  let j := !(i ^^ (G.outward e b ^^ (G.outward e (!b))))
  refine ⟨j, ?_⟩
  refine ⟨fun h => hn (congrArg Prod.fst h), e, he, b, h₀, h₁, ?_⟩
  cases i <;> cases hx : G.outward e b <;> cases hy : G.outward e (!b) <;>
    simp [j, sign, hx, hy]

lemma lifted_reachable (allowed : Set E) {u v : V} (h : (G.underlyingOn allowed).Reachable u v)
    (i : Bool) : ∃ j : Bool, (G.signedCover allowed).Reachable (u,i) (v,j) := by
  obtain ⟨w⟩ := h
  induction w generalizing i with
  | nil => exact ⟨i, .refl _⟩
  | cons h w ih =>
    obtain ⟨j, hj⟩ := G.lifted_edge allowed h i
    obtain ⟨k, hk⟩ := ih j
    exact ⟨k, hj.reachable.trans hk⟩

lemma lifted_mirror (allowed : Set E) {u v : V} {i j : Bool}
    (h : (G.signedCover allowed).Reachable (u,i) (v,j)) :
    (G.signedCover allowed).Reachable (u,!i) (v,!j) := by
  let mirror : G.signedCover allowed →g G.signedCover allowed :=
    { toFun := fun p => (p.1, !p.2)
      map_rel' := by
        rintro ⟨u, i⟩ ⟨v, j⟩ ⟨hne, e, he, b, h₀, h₁, h⟩
        refine ⟨fun heq => ?_, e, he, b, h₀, h₁, ?_⟩
        · apply hne
          apply Prod.ext
          · have hh := congrArg (fun p : V × Bool => p.1) heq
            exact hh
          · have hh := congrArg (fun p : V × Bool => !p.2) heq
            simpa using hh
        · cases i <;> cases j <;> simp_all <;> omega }
  exact h.map mirror

/-- Once one vertex in a component is connected to its opposite lift, all
    vertices in that component are connected to their opposite lifts. -/
lemma unbalanced_component (allowed : Set E) {u v : V}
    (h : (G.underlyingOn allowed).Reachable u v)
    (hv : (G.signedCover allowed).Reachable (v,true) (v,false)) :
    (G.signedCover allowed).Reachable (u,true) (u,false) := by
  obtain ⟨b, hb⟩ := G.lifted_reachable allowed h true
  have hm := G.lifted_mirror allowed hb
  cases b
  · exact hb.trans (hv.symm.trans hm.symm)
  · exact hb.trans (hv.trans hm.symm)

lemma unbalanced_of_negative_loop (allowed : Set E) (v : V) (e : E) (he : e ∈ allowed)
    (hl₀ : G.vertex e false = v) (hl₁ : G.vertex e true = v) (hn : G.negative e) :
    (G.signedCover allowed).Reachable (v,true) (v,false) := by
  apply SimpleGraph.Adj.reachable
  refine ⟨by simp, e, he, false, hl₀, hl₁, ?_⟩
  unfold negative at hn
  simp [sign, hn]
  split <;> decide

lemma lifted_concrete_edge (allowed : Set E) (e : E) (he : e ∈ allowed)
    (h : Bool) (i : Bool) :
    ∃ j : Bool, (G.signedCover allowed).Reachable (G.vertex e h,i) (G.vertex e (!h),j) ∧
      (if i then (1 : ℤ) else -1) * G.sign e h =
        -((if j then 1 else -1) * G.sign e (!h)) := by
  let j := !(i ^^ (G.outward e h ^^ (G.outward e (!h))))
  have hp : (if i then (1 : ℤ) else -1) * G.sign e h =
      -((if j then 1 else -1) * G.sign e (!h)) := by
    cases i <;> cases hx : G.outward e h <;> cases hy : G.outward e (!h) <;>
      simp [j, sign, hx, hy]
  refine ⟨j, ?_, hp⟩
  by_cases hEq : (G.vertex e h, i) = (G.vertex e (!h), j)
  · rw [hEq]
  · exact (show (G.signedCover allowed).Adj _ _ from ⟨hEq, e, he, h, rfl, rfl, hp⟩).reachable

/-- If a finite connected signed graph cannot be switched positive, the
    two lifts of each vertex are connected in its signed double cover. -/
theorem unbalanced_cover_of_not_switchesPositive [Fintype V]
    (hconn : G.underlying.Connected)
    (hn : ¬ ∃ s, G.SwitchesPositive Finset.univ s) (r : V) :
    (G.signedCover Set.univ).Reachable (r,true) (r,false) := by
  classical
  let reach (v : V) (b : Bool) := (G.signedCover Set.univ).Reachable (r,true) (v,b)
  by_contra hr
  have hu : G.underlyingOn Set.univ = G.underlying := by
    ext u v
    simp [underlyingOn, underlying, Adj]
  have hconn' : (G.underlyingOn Set.univ).Connected := hu ▸ hconn
  have hreach (v : V) : ∃ b, reach v b :=
    G.lifted_reachable _ (hconn'.preconnected _ _) true
  have huniq (v : V) : ¬ (reach v true ∧ reach v false) := by
    rintro ⟨h₀, h₁⟩
    exact hr (h₁.trans (G.lifted_mirror Set.univ h₀).symm)
  let bit (v : V) : Bool := decide (reach v true)
  have hb (v : V) : reach v (bit v) := by
    by_cases ht : reach v true
    · simpa [bit, ht] using ht
    · obtain ⟨b,hb⟩ := hreach v
      cases b
      · simpa [bit, ht] using hb
      · exact (ht hb).elim
  have hbool (v : V) (i : Bool) (hi : reach v i) : i = bit v := by
    cases hi' : bit v <;> cases i <;> try rfl
    · exact (huniq v ⟨hi, hi' ▸ hb v⟩).elim
    · exact (huniq v ⟨hi' ▸ hb v, hi⟩).elim
  apply hn
  refine ⟨fun v => if bit v then 1 else -1, fun v _ => ?_, ?_⟩
  · cases bit v <;> simp
  · intro e _ _
    obtain ⟨j, hj, hs⟩ := G.lifted_concrete_edge Set.univ e (by simp) false (bit (G.vertex e false))
    have he : j = bit (G.vertex e true) := hbool _ _ ((hb _).trans hj)
    dsimp only
    simp only [Bool.not_false] at hs
    rw [← he]
    omega

lemma realizes_cover_adj (allowed : Set E) {p q : V × Bool}
    (h : (G.signedCover allowed).Adj p q) :
    G.Realizes allowed (fun v => polarity p v - polarity q v) := by
  classical
  obtain ⟨_, e, he, i, hi₁, hi₂, hs⟩ := h
  let c := (if p.2 then (1 : ℤ) else -1) * G.sign e i
  refine ⟨fun f => if f = e then c else 0, ?_, ?_⟩
  · intro f hf
    have hne : f ≠ e := fun eq => hf (eq ▸ he)
    simp [hne]
  · intro v
    rw [G.net_single]
    unfold polarity
    rcases G.sign_eq e false with h₀ | h₀ <;> rcases G.sign_eq e true with h₁ | h₁ <;>
      cases i <;> cases hp : p.2 <;> cases hq : q.2 <;>
      simp_all [c, charge, sub_eq_add_neg, add_comm] <;>
      split <;> simp_all <;> ac_rfl

lemma realizes_cover_walk (allowed : Set E) {p q : V × Bool}
    (w : (G.signedCover allowed).Walk p q) :
    G.Realizes allowed (fun v => polarity p v - polarity q v) := by
  induction w with
  | nil => simpa using G.realizes_zero allowed
  | cons h w ih =>
    have hc := G.realizes_cover_adj allowed h
    convert G.realizes_addmul allowed 1 hc ih using 1
    funext v
    omega

/-- An unbalanced closed walk based at `v` gives an integer assignment with
    net charge 2 at `v` and zero elsewhere. -/
lemma realizes_two_of_cover_reachable (allowed : Set E) (v : V)
    (hr : (G.signedCover allowed).Reachable (v, true) (v, false)) :
    G.Realizes allowed (charge v 2) := by
  obtain ⟨w⟩ := hr
  convert G.realizes_cover_walk allowed w using 1
  funext u
  by_cases h : u = v <;> simp [charge, polarity, h]

/-- Edge deletion suffices if every vertex in the deletion lies in a component
with an unbalanced closed walk. This is the incidence-matrix argument used in
Bouchet's sufficient criterion, without a rank or rationality assumption. -/
theorem admissible_of_unbalanced_deletions
    (h : ∀ e v, (G.signedCover {d | d ≠ e}).Reachable (v, true) (v, false)) :
    G.FlowAdmissible := by
  classical
  apply G.admissible_of_edge_witnesses
  intro e
  let A : Set E := {d | d ≠ e}
  let s₀ := G.sign e false
  let s₁ := G.sign e true
  obtain ⟨f, hf₀, hf⟩ := G.realizes_two_of_cover_reachable A (G.vertex e false) (h e _)
  obtain ⟨g, hg₀, hg⟩ := G.realizes_two_of_cover_reachable A (G.vertex e true) (h e _)
  let x : E → ℤ := fun d => ((if d = e then 2 else 0) + (-s₀) * f d) + (-s₁) * g d
  refine ⟨x, ?_, ?_⟩
  · intro v
    dsimp only [x]
    rw [G.net_add_smul, G.net_add_smul, G.net_single, hf, hg]
    dsimp only [s₀, s₁]
    unfold charge
    split <;> split <;> simp [neg_mul]
  · have he : e ∉ A := by simp [A]
    simp [x, hf₀ e he, hg₀ e he]

end Flow8.SignedGraph

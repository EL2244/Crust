import KeysThatCompose.Derivations.Rails
import KeysThatCompose.Walk.Staircase

/-!
# The lines of a derivation are the stairs of a walk (Section 7.3)

In round 0 Alice opens with a random holding of the first line, whose value is her bit. In round `j + 1` the parties
play the round that leads from line `j` to line `j + 1`. After a real request Bob holds the new line with Alice's bit as
its value. He prepares what he holds and shuffles it, and the result is a request for the next round, real or dummy as
that bit dictates.
-/

noncomputable section
namespace KeysThatCompose.Derivations.Derivation
open Complexity

variable {V W M G X Slot : Type} [Fintype V] [Finite W] [Finite M] [Finite Slot] [AddCommGroup M] [Module F2 M]
  [Group G] [MulAction G X] (D : Derivation V W M G X Slot) (x : X) (m : ℕ)

/-- What Bob holds after round `j`. A reply has room for an opening and for rails, and the part not in use is blank. -/
def receive (j : ℕ) (k : Shuffle V G) (reply : Holding V X × (Rail W M → Holding Slot X)) : Holding V X :=
  if j = 0 then reply.1 else (D.round (j - 1)).receive x (D.line j) k reply.2

def staircase : Staircase Unit (Shuffle V G) (Shuffle V G × (Rail W M → Shuffle Slot G)) (Holding V X)
    (Holding V X × (Rail W M → Holding Slot X)) where
  plan := .pure ()
  real _ j := shuffles (D.premise (j - 1)).scheme (D.premise (j - 1)).masks 1
  dummy j := shuffles (D.premise (j - 1)).scheme (D.premise (j - 1)).masks 0
  ask j k := shuffle k ((D.premise (j - 1)).sides x)
  choices j a :=
    (shuffles (D.line 0).scheme (D.line 0).masks a).prod ((D.round (j - 1)).choices (D.premise (j - 1)).scheme a)
  reply j coins request :=
    if j = 0 then (shuffle coins.1 ((D.line 0).sides x), fun _ _ _ => x)
    else (fun _ _ => x, (D.round (j - 1)).reply coins.2 request)
  relay j k reply fresh := shuffle fresh (D.prepare j (D.receive x j k reply))
  read k reply := D.read (D.receive x m k reply)

variable {D x m}

/-! ## Relays are perfect -/

omit [Finite W] [Finite M] [Finite Slot] in
theorem Valid.exists_sharing_premise (h : D.Valid x m) {j : ℕ} (hj : j < m) :
    (∃ c, (1, c) ∈ (D.line j).scheme) → ∃ c, (1, c) ∈ (D.premise j).scheme := fun ⟨c, hc⟩ =>
  ((h.prepare j hj).held (held := fun i b => (D.line j).sides x i (c i + b))
    ⟨c, hc, fun i _ => (h.masks j hj.le i).masked_self _⟩).imp fun _ => And.left

omit [Finite W] [Finite M] [Finite Slot] in
theorem Valid.exists_sharing (h : D.Valid x m) (first : ∃ c, (1, c) ∈ (D.line 0).scheme) :
    ∀ j ≤ m, ∃ c, (1, c) ∈ (D.line j).scheme
  | 0, _ => first
  | j + 1, hj => by
    obtain ⟨c, hc⟩ := h.exists_sharing_premise hj (h.exists_sharing first j (by omega))
    obtain ⟨t, ht⟩ := (h.round j hj).exists_division ((D.round j).value · c)
    exact ((h.round j hj).sound c hc t ht).imp fun _ => And.left

/-- After a real request in round `j`, Bob holds line `j` with Alice's bit as its value. -/
theorem Valid.heldBy_receive (h : D.Valid x m) (first : ∃ c, (1, c) ∈ (D.line 0).scheme) {j : ℕ} (hj : j ≤ m)
    {a : F2} {k coins} (hk : k ∈ ((D.staircase x m).real () j).support)
    (hcoins : coins ∈ ((D.staircase x m).choices j a).support) :
    (D.line j).HeldBy x (D.receive x j k ((D.staircase x m).reply j coins ((D.staircase x m).ask j k))) a := by
  obtain ⟨opening, rails⟩ := Law.mem_support_prod.1 hcoins
  cases j with
  | zero =>
    obtain ⟨c, hc⟩ := first
    obtain ⟨mem, masks⟩ := (mem_support_shuffles ⟨a • c, by simpa using Submodule.smul_mem _ a hc⟩).1 opening
    exact ⟨_, mem, fun i j => ⟨_, masks i j, rfl⟩⟩
  | succ j =>
    have real := h.exists_sharing_premise hj (h.exists_sharing first j (by omega))
    exact (h.round j hj).hold (h.masks _ hj) real hk rails

theorem Valid.isExact (h : D.Valid x m) (reveals : D.Reveals x m) : (D.staircase x m).IsExact m where
  relay _ _ j hj a _ hk _ hcoins := by
    obtain ⟨masks, prepared⟩ := h.prepare j hj
    refine ((prepared (h.heldBy_receive reveals.first hj.le hk hcoins)).relay masks).trans ?_
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rfl
  read _ _ a _ hk _ hcoins := reveals.read _ a (h.heldBy_receive reveals.first le_rfl hk hcoins)

/-! ## At the top, only the opening depends on Alice's bit -/

variable (D x m) in
/-- A transcript in which Alice opens with the given points, and Bob sends only dummies after that. -/
def afterOpening (opening : Holding V X) :
    Law (Fin (m + 1) → Holding V X × Holding V X × (Rail W M → Holding Slot X)) :=
  ((D.staircase x m).stop m 0 0).bind fun transcript => ((D.premise 0).holding x 1).map fun request =>
    Function.update transcript ⟨0, m.succ_pos⟩ (request, opening, fun _ _ _ => x)

theorem Valid.stop_zero (h : D.Valid x m) (a : F2) :
    (D.staircase x m).stop m 0 a = ((D.line 0).holding x a).bind (D.afterOpening x m) := by
  let St := D.staircase x m
  let rounds (a : F2) (i : Fin (m + 1)) :=
    (if i.val ≤ 0 then St.real () i else St.dummy i).bind fun k => St.exchange i a (St.ask i k)
  have stop (a : F2) : (D.staircase x m).stop m 0 a = Law.pi (rounds a) := rfl
  have later : rounds a = Function.update (rounds 0) ⟨0, m.succ_pos⟩ (((D.line 0).holding x a).bind fun opening =>
      ((D.premise 0).holding x 1).map fun request => (request, opening, fun _ _ _ => x)) := by
    funext ⟨i, hi⟩
    cases i with
    | zero =>
      rw [Function.update_self]
      refine Law.ext' fun φ => ?_
      simpa [rounds, St, staircase, Staircase.exchange, Law.ex_prod, Line.holding, shuffled] using Law.ex_comm ..
    | succ j =>
      rw [Function.update_of_ne (by simp)]
      refine Law.bind_congr_support (shuffles (D.premise j).scheme (D.premise j).masks 0) fun k hk =>
        Law.ext' fun φ => ?_
      have hidden := (h.round j (by omega)).hide hk a
      simpa [St, staircase, Staircase.exchange, Law.ex_prod] using
        congrArg (·.ex fun r => φ (shuffle k ((D.premise j).sides x), fun _ _ => x, r)) hidden
  rw [stop, later, Law.pi_update]
  refine Eq.trans (Law.bind_congr _ fun transcript => ?_) (Law.bind_comm (Law.pi (rounds 0)) ((D.line 0).holding x a) _)
  rw [Law.bind_map]
  rfl

end KeysThatCompose.Derivations.Derivation

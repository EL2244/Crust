import VariableDensity.Reduction.Stacks.Step

/-!
# The true paths (Section 4.5)

The true paths follow the right guesses. At each time there is one for each choice of the names. Its control state is that
of the program as it opens a lock. Its string on a stack is found by applying the maps `Φ` of the times on that stack,
from the bottom.

If the locks are correct, then the paths that leave one time are exactly those that arrive at the next. The locks are
needed at the end of a phase, where the assembled string has to be the one that `Φ` of the time `t₀` would have given.
-/

noncomputable section
namespace VariableDensity.Stacks
open Complexity Cryptography Finset Function

variable {Guess Copy Counter : Type} {n m w l : ℕ}

/-! ## The string on a stack -/

/-- The key index of a stack for the path with the names `ν`, if that of the empty stack is `α`. -/
def keyIndex (κ : Keys (Time n m) Guess w l) (r : Fin (n + 1) → Guess) (ν : Fin (n + 1) → Name w l) (α : Str l)
    (stack : List (Time n m)) : Str l :=
  stack.foldr (fun t α => carry (κ (t, r t.block, α)) α (ν t.block)) α

variable {κ : Keys (Time n m) Guess w l} {r : Fin (n + 1) → Guess}

section
variable {ν : Fin (n + 1) → Name w l} {α : Str l} {t : Time n m} {stack lower : List (Time n m)}

@[simp] theorem keyIndex_nil : keyIndex κ r ν α [] = α := rfl

@[simp] theorem keyIndex_cons : keyIndex κ r ν α (t :: stack) =
    carry (κ (t, r t.block, keyIndex κ r ν α stack)) (keyIndex κ r ν α stack) (ν t.block) := rfl

theorem keyIndex_append : keyIndex κ r ν α (stack ++ lower) = keyIndex κ r ν (keyIndex κ r ν α lower) stack :=
  List.foldr_append ..

/-- The path that contributes all the pads keeps the string at the bottom. -/
theorem keyIndex_none : keyIndex κ r (fun _ => none) α stack = α := List.foldr_fixed' (fun _ => rfl) stack

theorem keyIndex_update {B : Fin (n + 1)} (absent : ∀ t ∈ stack, t.block ≠ B) (q : Name w l) :
    keyIndex κ r (update ν B q) α stack = keyIndex κ r ν α stack :=
  List.foldr_ext _ _ α fun t mem _ => by rw [update_of_ne (absent t mem)]

end

/-! ## The paths -/

/-- A true path is given by its names: one for the key in transit of each block, and one for the key that is being
unlocked. -/
abbrev Names (n w l : ℕ) : Type := (Fin (n + 1) → Name w l) × Name w l

/-- At the end of a phase, the unlocked key becomes the key in transit of its block, and so the two names change places. -/
def rename (t : Time n m) : Names n w l → Names n w l
  | (ν, p) => if t.EndsPhase then (update ν t.block p, ν t.block) else (ν, p)

theorem rename_involutive (t : Time n m) : Involutive (rename t : Names n w l → Names n w l) := fun (ν, p) => by
  by_cases ends : t.EndsPhase
  · simp only [rename, ite_eq_left ends, update_idem, update_eq_self, update_self]
  · simp only [rename, ite_eq_right ends]

variable [Zero Counter]

/-- The locks of the right guesses are correct, and `memory B p ρ` is what the reader remembers after `ρ` rounds on the
lock of the block `B` and the name `p`. -/
structure Opening (M : Reader Copy Counter (Str l) (m + 1)) (κ : Keys (Time n m) Guess w l) (locks : Locks Guess Copy n w l)
    (r : Fin (n + 1) → Guess) where
  memory : Fin (n + 1) → Name w l → ℕ → Counter × Str l
  memory_zero : ∀ B p, memory B p 0 = (0, 0)
  memory_succ : ∀ B p (ρ : Fin (m + 1)), memory B p (ρ + 1) = M.step ρ (vote r (locks (B, r B, p) (M.copy ρ))) (memory B p ρ)
  memory_last : ∀ B p, memory B p (m + 1) = (0, carry (κ (.locked B, r B, 0)) 0 p)

/-- A sweep visits every block once, so the bits that it reads add up to a vote. -/
theorem vote_eq_sum (ballot : Ballot (Fin (n + 1)) Guess) (φ : Fin (n + 1)) :
    vote r ballot = ((Fin.last n :: before (.last n)).map fun j => ballot (φ + j) (r (φ + j))).sum := by
  rw [last_cons_before, List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
  exact (Equiv.sum_comp (Equiv.addLeft φ) fun B => ballot B (r B)).symm

namespace Opening
variable [Zero Guess] {M : Reader Copy Counter (Str l) (m + 1)} {locks : Locks Guess Copy n w l} (O : Opening M κ locks r)

/-- The control state at the time `t` of the paths that assemble string number `p`. -/
def control (p : Name w l) : Time n m → Control Guess Counter w l
  | ⟨φ, ρ, .left, i⟩ =>
    { name := p
      guess := if i = 0 then 0 else r φ
      sum := ((before i).map fun j => locks (φ, r φ, p) (M.copy ρ) (φ + j) (r (φ + j))).sum
      counter := (O.memory φ p ρ).1 }
  | ⟨φ, ρ, .right, _⟩ => { name := p, guess := 0, sum := 0, counter := (O.memory φ p (ρ + 1)).1 }

/-- The strings at the bottom of the stack of `t` and of the other stack. The string that is being assembled lies under
the right stack. -/
def bottoms (p : Name w l) : Time n m → Str l × Str l
  | ⟨φ, ρ, .left, _⟩ => ((O.memory φ p ρ).2, 0)
  | ⟨φ, ρ, .right, _⟩ => (0, (O.memory φ p (ρ + 1)).2)

/-- The node at which a true path meets the others at the time `t`. -/
def node (t : Time n m) : Names n w l → Node (Time n m) (State Guess Counter n w l) l
  | (ν, p) =>
    { time := t
      state := ⟨O.control p t, update ν t.block none, keyIndex κ r ν (O.bottoms p t).2 t.opposite⟩
      index := keyIndex κ r ν (O.bottoms p t).1 t.below }

/-- A true path as it arrives at the time `t`, which is still on its stack. -/
def path (t : Time n m) : Names n w l → Node (Time n m) (State Guess Counter n w l) l × Name w l
  | (ν, p) => arrive t (O.control p t) ν
    (keyIndex κ r ν (O.bottoms p t).1 (t :: t.below)) (keyIndex κ r ν (O.bottoms p t).2 t.opposite)

/-- Paths that differ only in their name for the key of `t` meet at the same node. -/
theorem node_update (t : Time n m) (ν : Fin (n + 1) → Name w l) (p q : Name w l) :
    O.node t (update ν t.block q, p) = O.node t (ν, p) := by
  simp only [node, update_idem, keyIndex_update fun _ mem => Time.block_ne (t := t) (.inl mem),
    keyIndex_update fun _ mem => Time.block_ne (t := t) (.inr mem)]

/-- Throughout a sweep to the left, a true path reads the lock of the right guess. -/
theorem opens_control (p : Name w l) (φ : Fin (n + 1)) (ρ : Fin (m + 1)) (i : Fin (n + 1)) :
    (O.control p ⟨φ, ρ, .left, i⟩).opens ⟨φ, ρ, .left, i⟩ (r (φ + i)) = r φ := by
  by_cases first : i = 0 <;> simp [Control.opens, control, first]

omit [Zero Guess] in
/-- The assembled string is what a path would hold if `t₀` had been put on the right stack before the last sweep of the
phase. -/
theorem keyIndex_unlocked {t : Time n m} (ends : t.EndsPhase) (ν : Fin (n + 1) → Name w l) (p q : Name w l) :
    keyIndex κ r (update ν t.block p) (O.bottoms q t.next).1 (t.next :: t.next.below) =
      keyIndex κ r ν (O.bottoms p t).2 t.opposite := by
  rw [Time.rotation ends, keyIndex_append, keyIndex_update fun _ mem => Time.block_ne (t := t) (.inr mem), keyIndex_cons,
    Time.block_locked]
  obtain ⟨φ, ρ, sweep, i⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ : ρ = .last m ∧ sweep = .right ∧ i = 0 := ends
  simp [bottoms, Time.next, Time.block, O.memory_zero, O.memory_last]

attribute [local simp] step execute node path rename control bottoms Time.EndsPhase Time.next Time.below Time.opposite in
/-- **The path that leaves a true node is a true path of the next time.** -/
theorem step_node (t : Time n m) (π : Names n w l) :
    step M κ (read M (O.node t π) (r t.block) locks) (O.node t π) (r t.block) (π.1 t.block) =
      O.path t.next (rename t π) := by
  obtain ⟨ν, p⟩ := π
  cases t using Time.kinds with
  | leftwards φ ρ i =>
    simp only [step, execute, read, node, Time.block, opens_control]
    simp [Time.revisit, Time.block]
  | turn φ ρ =>
    -- The sum is complete, and the reader takes it as its next vote.
    simp only [step, execute, read, node, Time.block, opens_control]
    simp [Time.revisit, Time.block, O.memory_succ, vote_eq_sum _ φ]
  | rightwards φ ρ i => simp [Time.block_revisit]
  | endOfRound φ ρ => simp [Time.revisit, Time.block]
  | endOfPhase φ =>
    have ends : Time.EndsPhase (⟨φ, .last m, .right, 0⟩ : Time n m) := ⟨rfl, rfl, rfl⟩
    rw [rename, ite_eq_left ends, path, O.keyIndex_unlocked ends]
    simp [O.memory_zero, O.memory_last]

/-! ## The secret -/

open Classical in
/-- The secret consists of the nodes of the true paths. Those of the time `t` form the paper's vector `u_t`. -/
def secret : Finset (Node (Time n m) (State Guess Counter n w l) l) :=
  univ.image fun x : Time n m × Names n w l => O.node x.1 x.2

theorem mem_secret {v : Node (Time n m) (State Guess Counter n w l) l} : v ∈ O.secret ↔ ∃ t ν p, O.node t (ν, p) = v := by
  simp only [secret, mem_image, mem_univ, true_and, Prod.exists]

/-- A true path is determined by its node and its name for the key of that node's block. -/
theorem sum_secret {A : Type} [AddCommMonoid A] (f : Node (Time n m) (State Guess Counter n w l) l → Name w l → A) :
    ∑ v ∈ O.secret, ∑ q, f v q = ∑ t, ∑ π : Names n w l, f (O.node t π) (π.1 t.block) := by
  let meet (x : Time n m × Names n w l) := (O.node x.1 x.2, x.2.1 x.1.block)
  have recover : LeftInverse (fun (v, q) => (v.time, update v.state.names v.time.block q, v.state.control.name)) meet := by
    rintro ⟨⟨φ, ρ, _ | _, i⟩, ν, p⟩ <;> simp [meet, node, control]
  rw [← sum_product', ← Fintype.sum_prod_type']
  refine (sum_nbij meet (fun x _ => mem_product.2 ⟨O.mem_secret.2 ⟨_, _, _, rfl⟩, mem_univ _⟩) recover.injective.injOn
    (fun (v, q) mem => ?_) fun _ _ => rfl).symm
  obtain ⟨t, ν, p, rfl⟩ := (O.mem_secret (v := v)).1 (mem_product.1 mem).1
  exact ⟨(t, update ν t.block q, p), mem_univ _, by simp only [meet, node_update, update_self]⟩

/-- The weight `u` of the secret depends neither on the keys nor on the samples. -/
theorem card_secret : #O.secret = Fintype.card (Time n m) * (w * l + 1) ^ (n + 1) := by
  refine Nat.eq_of_mul_eq_mul_right (w * l).succ_pos ?_
  simpa only [sum_const, card_univ, smul_eq_mul, mul_one, mul_assoc, Fintype.card_prod, Fintype.card_pi_const,
    Fintype.card_option, Fintype.card_fin] using O.sum_secret (A := ℕ) fun _ _ => 1

end Opening
end VariableDensity.Stacks

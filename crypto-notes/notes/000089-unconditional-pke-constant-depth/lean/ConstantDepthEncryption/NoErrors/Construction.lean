import ConstantDepthEncryption.NoErrors.Dealer
import ConstantDepthEncryption.Scheme

/-!
# The scheme without errors (Construction 8.1)

Bob encrypts his bit `m` times, and Alice takes the AND of the results. At each guess, one `dealer` makes the sharings for all the
executions, and caps the number of those that misfire. All draws are rounded so that unbiased coins can make them.
-/

noncomputable section

namespace ConstantDepthEncryption

open Cryptography

variable {F : Type} [Field F]

section
variable [Fintype F]

/-- Alice draws the mask of each node from `m` coins. -/
def drawKeyTree (m : ℕ) : (L : List (Level F)) → Law (KeyTree L)
  | [] => .pure ()
  | l :: L => (rounded m (unif l.Mask)).prod ((drawKeyTree m L).iid l.points)

/-- Bob's sharings for `m` executions, from an independent dealer at each guess. -/
def prepareAll (m : ℕ) : (L : List (Level F)) → Law (Fin m → Sharings L)
  | [] => .pure fun _ => ()
  | l :: L => (((dealer l.length l.α l.points m).prod ((prepareAll m L).iid l.points)).iid l.Mask).map
      fun X ρ h => ((X h).1 ρ, fun x => (X h).2 x ρ)

/-- **Construction 8.1**, with the distributions that its circuits really sample. -/
def errorFreeScheme (L : List (Level F)) (m : ℕ) : Encryption (Path L → Bool) (KeyTree L) Bool (Fin m → Path L → Bool) where
  gen := (drawKeyTree m L).map fun T => (publicKey L 1 T, T)
  enc pk b := (prepareAll m L).map fun X ρ => ciphertext L pk b (X ρ)
  dec := (basicScheme L m).dec

end

/-- The sum of `α` over the inner nodes of the key tree. Up to a constant, this is how often one of Alice's guesses misfires. -/
def misfireRate : List (Level F) → ℝ
  | [] => 0
  | l :: L => l.α + Nat.card l.points * misfireRate L

/-- The number of guesses in the guess tree. -/
def guesses : List (Level F) → ℕ
  | [] => 0
  | l :: L => Nat.card l.Mask * (1 + Nat.card l.points * guesses L)

/-- The tree is small enough for circuits of size polynomial in `m`, and its sharings have a statistical error of about
`exp (-β)`. -/
structure Fits (L : List (Level F)) (m : ℕ) (β : ℝ) : Prop where
  dealers : ∀ l ∈ L, DealerFits l.length l.α (Nat.card l.points) m β
  field : Nat.card F ≤ m
  /-- The admissible polynomials of a level fit in a lookup table. -/
  polynomials : ∀ l ∈ L, Nat.card F ^ l.length ≤ m
  paths : Nat.card (Path L) ≤ m
  /-- So do two bits for each level, and two more. -/
  height : 4 ^ (L.length + 1) ≤ m

theorem DealerFits.lt_points {δ Q m : ℕ} {α β : ℝ} (fits : DealerFits δ α Q m β) : δ < Q := by
  have one : (1 : ℝ) ≤ δ := by exact_mod_cast fits.δ_pos
  have : (δ : ℝ) ≤ Q * (1 / 256) :=
    calc (δ : ℝ) ≤ δ ^ 2 := le_self_pow₀ one two_ne_zero
      _ ≤ β * δ ^ 2 := le_mul_of_one_le_left (by positivity) fits.β_large
      _ ≤ Q * α := fits.many_points
      _ ≤ Q * (1 / 256) := mul_le_mul_of_nonneg_left fits.α_small Q.cast_nonneg
  exact_mod_cast (by linarith : (δ : ℝ) < Q)

namespace Fits

variable [Fintype F] {l : Level F} {L : List (Level F)} {m : ℕ} {β : ℝ}

omit [Fintype F] in
theorem root (fits : Fits (l :: L) m β) : DealerFits l.length l.α (Nat.card l.points) m β := fits.dealers l List.mem_cons_self

omit [Fintype F] in
theorem height_le (fits : Fits L m β) : 2 * L.length + 3 ≤ m := by
  have := Nat.lt_two_pow_self (n := 2 * (L.length + 1))
  have := fits.height
  simp only [pow_mul, Nat.reducePow] at *
  omega

theorem masks (fits : Fits (l :: L) m β) : Nat.card l.Mask ≤ m :=
  l.card_mask_le.trans (by simpa using fits.polynomials l List.mem_cons_self)

theorem tail (fits : Fits (l :: L) m β) : Fits L m β where
  dealers := (List.forall_mem_cons.1 fits.dealers).2
  field := fits.field
  polynomials := (List.forall_mem_cons.1 fits.polynomials).2
  paths := le_trans (by
    rw [Nat.card_prod, Nat.card_prod, ← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.card_pos (Nat.zero_lt_of_lt fits.root.lt_points))) fits.paths
  height := le_trans (Nat.pow_le_pow_right (by omega) (by simp)) fits.height

/-- There are fewer guesses than paths. -/
theorem guesses_lt (fits : Fits L m β) : guesses L < m := by
  refine lt_of_lt_of_le ?_ fits.paths
  induction L with
  | nil => simp [guesses]
  | cons l L ih =>
    have two : 1 < Nat.card l.points := Nat.lt_of_le_of_lt l.length_pos fits.root.lt_points
    have := Nat.mul_le_mul_left (Nat.card l.points) (ih fits.tail)
    rw [guesses, Nat.card_prod, Nat.card_prod]
    exact Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_succ] at this; omega) Nat.card_pos

end Fits

end ConstantDepthEncryption

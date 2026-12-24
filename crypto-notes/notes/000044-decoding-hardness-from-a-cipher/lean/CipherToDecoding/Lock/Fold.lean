import CipherToDecoding.Cipher.Chains
import Shared.Complexity.Bits.Basic

/-!
# Folding a block

The lock of Section 12 publishes the last matrix only in *folded* form, so that the key reveals the sums `u p + u (-p)`
of the block `u` before the last step, and nothing else about it. By the chain formula, the folded ciphertext at `p` can
then be computed if the chains of `p` and `-p` stop at once. If the chain of `p` goes on, the hidden bit `u (p + 2)`
enters.

This file shows that this bit can be flipped without changing anything that is published, and that such flips, for many
pairs at once, amount to a change of the last matrix.
-/

namespace CipherToDecoding.Lock
open Complexity Function Matrix

variable {n : ℕ}

/-- The map `Σ` of the paper. -/
def fold (u : Block n) : Block n := fun p => u p + u (-p)

def foldMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) F2 := .of fun p => Pi.single p 1 + Pi.single (-p) 1

theorem foldMatrix_mulVec [NeZero n] (u : Block n) : foldMatrix n *ᵥ u = fold u := funext fun p => by
  change (Pi.single p 1 + Pi.single (-p) 1) ⬝ᵥ u = _
  simp [add_dotProduct, fold]

/-- Equation (12.1). -/
theorem fold_chi (u : Block n) (p : ZMod n) :
    fold (chi u) p = fold u p + (chi u (p + 1) + 1) * u (p + 2) + (chi u (-p + 1) + 1) * u (-p + 2) := by
  have two : (2 : F2) = 0 := rfl
  rw [fold, fold]
  linear_combination -chi_chain u p - chi_chain u (-p) -
    ((chi u (p + 1) + 1) * u (p + 2) + (chi u (-p + 1) + 1) * u (-p + 2)) * two

/-! ## Positions that can share a pair -/

/-- A residue modulo 7 and a sign. -/
abbrev Class : Type := Fin 7 × Bool

/-- The class `c` serves the positions with its sign whose absolute value has its residue, except those near `0` and
`n / 2`, which are too close to their mirror images. -/
def Serves (c : Class) (p : ZMod n) : Prop :=
  ∃ i : ℤ, (i : ZMod n) = p ∧ 4 ≤ i.natAbs ∧ 2 * i.natAbs + 7 ≤ n ∧ i.natAbs % 7 = c.1 ∧ (0 < i ↔ c.2)

/-- A list of the positions that no class serves. -/
def leftover (n : ℕ) (j : Class) : ZMod n := ((if j.2 then j.1 - 3 else n / 2 + j.1 - 3 : ℤ) : ZMod n)

theorem serves_or_leftover [NeZero n] (p : ZMod n) : (∃ c, Serves c p) ∨ ∃ j, leftover n j = p := by
  obtain ⟨i, rfl, lower, upper⟩ : ∃ i : ℤ, (i : ZMod n) = p ∧ n / 2 + 3 < i + n ∧ i ≤ n / 2 + 3 := by
    have := ZMod.val_lt (((n / 2 + 3 : ℤ) : ZMod n) - p)
    refine ⟨n / 2 + 3 - (((n / 2 + 3 : ℤ) : ZMod n) - p).val, ?_, by omega, by omega⟩
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_cancel]
  by_cases near : i.natAbs < 4
  · exact .inr ⟨(⟨(i + 3).toNat, by omega⟩, true), congrArg Int.cast (by rw [ite_eq_left rfl]; dsimp only; omega)⟩
  by_cases far : n < 2 * i.natAbs + 7
  · exact .inr ⟨(⟨(i + 3 - n / 2).toNat, by omega⟩, false),
      congrArg Int.cast (by rw [ite_eq_right Bool.false_ne_true]; dsimp only; omega)⟩
  exact .inl ⟨(⟨i.natAbs % 7, by omega⟩, decide (0 < i)), i, rfl, by omega, by omega, rfl, by simp⟩

/-- The positions of one class and their mirror images are at distance at least 7 from each other. -/
theorem Serves.spaced {c : Class} {p q : ZMod n} (hp : Serves c p) (hq : Serves c q) {j : ℤ} (near : j.natAbs ≤ 6) :
    (p + j = q → j = 0) ∧ -p + j ≠ q := by
  obtain ⟨a, rfl, _, _, _, sa⟩ := hp
  obtain ⟨b, rfl, _, _, _, sb⟩ := hq
  have sign : 0 < a ↔ 0 < b := sa.trans sb.symm
  have cast {x : ℤ} (h : (x : ZMod n) = b) (close : (b - x).natAbs < n) : b - x = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h) close
  clear sa sb
  constructor
  · intro h
    have := cast (x := a + j) (by push_cast; exact h) (by omega)
    omega
  · intro h
    have := cast (x := -a + j) (by push_cast; exact h) (by omega)
    omega

/-! ## Flipping the hidden bits -/

/-- At all the positions `p` of one class whose chain goes on, we can add any bits `δ p` to the folded ciphertext. The
folded block stays the same, and so do the ciphertext bits that tell whether the chains of `p` and `-p` go on. -/
theorem exists_flip (c : Class) (δ : ZMod n → F2) : ∃ τ : Block n → Block n, Involutive τ ∧ (∀ u, fold (τ u) = fold u) ∧
    ∀ u p, Serves c p → chi (τ u) (p + 1) = chi u (p + 1) ∧ chi (τ u) (-p + 1) = chi u (-p + 1) ∧
      fold (chi (τ u)) p = fold (chi u) p + (chi u (p + 1) + 1) * δ p := by
  classical
  -- `f u p` says whether to flip `u (p + 2)`; then `u (p + 1)` is corrected, and everything is mirrored
  obtain ⟨f, hf⟩ : ∃ f : Block n → Block n, ∀ u p, f u p = if Serves c p then (chi u (p + 1) + 1) * δ p else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Block n → Block n, ∀ u, τ u = u + fold fun x => f u (x - 2) + f u (x - 1) * u (x + 2) :=
    ⟨_, fun _ => rfl⟩
  have vanish (u) {q : ZMod n} (side : Serves c q ∨ Serves c (-q)) (j : ℤ) (x : ZMod n) (hj : j ≠ 0 ∧ j.natAbs ≤ 6)
      (hx : x = q + j) : f u x = 0 := by
    rw [hf, ite_eq_right fun served => ?_]
    rcases side with h | h
    exacts [hj.1 ((h.spaced served hj.2).1 hx.symm), (h.spaced served hj.2).2 (by rw [neg_neg, hx])]
  have near (u) {q} (side : Serves c q ∨ Serves c (-q)) :
      τ u (q + 1) = u (q + 1) + f u q * u (q + 3) ∧ τ u (q + 2) = u (q + 2) + f u q ∧ τ u (q + 3) = u (q + 3) := by
    have here := vanish u side
    have mirror := vanish u (q := -q) (by rwa [neg_neg, or_comm])
    simp only [hτ, fold, Pi.add_apply]
    rw [here (-1) (q + 1 - 2), here 1 (q + 2 - 1), here 1 (q + 3 - 2), here 2 (q + 3 - 1), mirror (-3) (-(q + 1) - 2),
      mirror (-2) (-(q + 1) - 1), mirror (-4) (-(q + 2) - 2), mirror (-3) (-(q + 2) - 1), mirror (-5) (-(q + 3) - 2),
      mirror (-4) (-(q + 3) - 1), show q + 1 + 2 = q + 3 by ring]
    · simp
    all_goals first | omega | (push_cast; ring)
  have tag (u) {q} (side : Serves c q ∨ Serves c (-q)) : chi (τ u) (q + 1) = chi u (q + 1) := by
    simp only [chi, show q + 1 + 1 = q + 2 by ring, show q + 1 + 2 = q + 3 by ring, near u side]
    linear_combination f u q * u (q + 3) * CharTwo.two_eq_zero (R := F2)
  have folded (u) : fold (τ u) = fold u := funext fun p => by
    rw [hτ]
    generalize (fun x => f u (x - 2) + f u (x - 1) * u (x + 2)) = v
    simp only [fold, Pi.add_apply, neg_neg]
    linear_combination (v p + v (-p)) * CharTwo.two_eq_zero (R := F2)
  refine ⟨τ, fun u => ?_, folded, fun u p served => ?_⟩
  · have same (p) : f (τ u) p = f u p ∧ f u p * τ u (p + 3) = f u p * u (p + 3) := by
      by_cases served : Serves c p
      · exact ⟨by rw [hf, hf, tag u (.inl served)], by rw [(near u (.inl served)).2.2]⟩
      · simp [hf, served]
    have shifted (x : ZMod n) : f u (x - 1) * τ u (x + 2) = f u (x - 1) * u (x + 2) := by
      simpa only [show x - 1 + 3 = x + 2 by ring] using (same (x - 1)).2
    rw [hτ (τ u)]
    simp only [(same _).1, shifted]
    rw [hτ, add_add_cancel_right]
  · have mirror : Serves c (-p) ∨ Serves c (- -p) := .inr (by rwa [neg_neg])
    have unserved : ¬Serves c (-p) := fun h => (served.spaced h (j := 0) (by decide)).2 (by simp)
    refine ⟨tag u (.inl served), tag u mirror, ?_⟩
    rw [fold_chi, fold_chi u, folded, tag u (.inl served), tag u mirror, (near u (.inl served)).2.1,
      (near u mirror).2.1, hf, hf, ite_eq_left served, ite_eq_right unserved]
    linear_combination δ p * F2.mul_self (chi u (p + 1) + 1)

/-- Let the involution `T` change the columns of `L * G` only in ways that `F` does not see. If the columns of
`F * L * G` are independent, then the same change is made by an involution on the invertible matrices `L` that keeps
`F * L`. -/
theorem exists_matrix_involution {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (F : Matrix ι ι F2) (G : Matrix ι A F2) {T : Matrix ι A F2 → Matrix ι A F2} (twice : Involutive T)
    (unseen : ∀ X, F * T X = F * X) :
    ∃ Φ : GL ι F2 → GL ι F2, Involutive Φ ∧ ∀ L, F * (Φ L).val = F * L.val ∧
      ((∃ Λ : Matrix A ι F2, Λ * (F * L.val * G) = 1) → (Φ L).val * G = T (L.val * G)) := by
  -- `Λ B` is a left inverse of `B * G`, or zero if there is none
  have inverse (B : Matrix ι ι F2) :
      ∃ Λ : Matrix A ι F2, Λ * (B * G) = 1 ∨ Λ = 0 ∧ ¬∃ Λ : Matrix A ι F2, Λ * (B * G) = 1 := by
    by_cases h : ∃ Λ : Matrix A ι F2, Λ * (B * G) = 1
    exacts [h.imp fun _ => .inl, ⟨0, .inr ⟨rfl, h⟩⟩]
  choose Λ inverse using inverse
  obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι F2 → Matrix ι ι F2,
      ∀ L : Matrix ι ι F2, N L = (T (L * G) + L * G) * Λ (F * L) * F :=
    ⟨_, fun _ => rfl⟩
  have killed (L : Matrix ι ι F2) : F * N L = 0 := by
    rw [hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_add, unseen, LinearBits.add_self, Matrix.zero_mul,
      Matrix.zero_mul]
  have square (L : Matrix ι ι F2) : (1 + N L) * (1 + N L) = 1 := by
    have : N L * N L = 0 := (congrArg (· * N L) (hN L)).trans (by rw [Matrix.mul_assoc, killed, Matrix.mul_zero])
    rw [mul_add, mul_one, add_mul, one_mul, this, add_zero, LinearBits.add_add_cancel_right]
  have kept (L : Matrix ι ι F2) : F * ((1 + N L) * L) = F * L := by rw [← mul_assoc, mul_add, killed, mul_one, add_zero]
  have acts (L : Matrix ι ι F2) (left : Λ (F * L) * (F * L * G) = 1) : (1 + N L) * L * G = T (L * G) := by
    rw [Matrix.mul_assoc] at left
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, hN, Matrix.mul_assoc, Matrix.mul_assoc, left, Matrix.mul_one,
      add_comm, LinearBits.add_add_cancel_right]
  have again (L : Matrix ι ι F2) : N ((1 + N L) * L) = N L := by
    rw [hN ((1 + N L) * L), kept]
    rcases inverse (F * L) with left | ⟨zero, -⟩
    · rw [acts L left, twice (L * G), add_comm, hN]
    · rw [hN L, zero, Matrix.mul_zero, Matrix.mul_zero]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : GL ι F2 → GL ι F2, ∀ L, (Φ L).val = (1 + N L.val) * L.val :=
    ⟨fun L => Units.mk (1 + N L.val) (1 + N L.val) (square _) (square _) * L, fun _ => Units.val_mul _ _⟩
  refine ⟨Φ, fun L => Units.ext ?_, fun L => ?_⟩
  · rw [hΦ, hΦ, again, ← mul_assoc, square, one_mul]
  · rw [hΦ]
    exact ⟨kept L.val, fun h => acts L.val ((inverse _).resolve_right fun none => none.2 h)⟩

end CipherToDecoding.Lock

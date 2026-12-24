import NumberPartitioning.Implementation.OneCopy

/-!
# The scheme from rounded steps

An implementation has four steps: it draws the prime, and for one copy it makes a key, encrypts, and computes the score. The
scheme repeats the last three `R` times. If each step is accurate to `2 ^ (-5m)` and `R ≤ 2 ^ m`, then the whole is accurate
to `2 ^ (-3m)`.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

/-- The four steps of an implementation. Each of the last three is given the prime as its first argument. -/
structure Steps (P : Parameters) : Type where
  prime : Law (Str P.m)
  key : Str P.m → Law ((P.Index → P.WrittenPair) × Str P.m)
  encrypt : Str P.m × (P.Index → P.WrittenPair) × F2 → Law P.WrittenPair
  /-- One plus the score, with `5 m` binary digits after the point. -/
  score : Str P.m × Str P.m × P.WrittenPair → Str (5 * P.m + 2)

namespace Steps
variable {P : Parameters} (T : Steps P)

/-- The scheme that is put together from the four steps. -/
def scheme : P.Scheme where
  gen := T.prime.bind fun q =>
    ((T.key q).iid (Fin P.R)).map fun keys => ((q, fun r => (keys r).1), (q, fun r => (keys r).2))
  enc pk β := Law.pi fun r => T.encrypt (pk.1, pk.2 r, β)
  dec sk c := if P.R * 2 ^ (5 * P.m) < ∑ r, num (T.score (sk.1, sk.2 r, c r)) then some 0 else some 1

/-- Each step is within `2 ^ (-5m)` of the exact one. -/
structure AreAccurate : Prop where
  prime : Close (1 / 2 ^ (5 * P.m)) T.prime (law fun q : Modulus P.m => bin P.m q)
  key : ∀ q : Modulus P.m, Close (1 / 2 ^ (5 * P.m)) (T.key (bin P.m q)) (P.writtenKeyGen q)
  encrypt : ∀ q key β, Close (1 / 2 ^ (5 * P.m)) (T.encrypt (q, key, β)) (P.writtenEncrypt (num q) key β)
  score : ∀ q s c, |num (T.score (q, s, c)) / 2 ^ (5 * P.m) - (1 + P.score (num s) (P.read (num q) c))| ≤ 1 / 2 ^ (5 * P.m)

/-- The errors of `R + 1` steps add up to at most `2 ^ (-3m)`. -/
theorem errors_add_up (few : P.R ≤ 2 ^ P.m) : 1 / 2 ^ (5 * P.m) + P.R * (1 / 2 ^ (5 * P.m)) ≤ (1 : ℝ) / 8 ^ P.m := by
  have steps : (P.R + 1 : ℝ) ≤ 4 ^ P.m := by
    exact_mod_cast Nat.succ_le_of_lt (few.trans_lt (Nat.pow_lt_pow_left (by decide : 2 < 4) (NeZero.ne P.m)))
  have precision : (2 : ℝ) ^ (5 * P.m) = 4 ^ P.m * 8 ^ P.m := by rw [pow_mul, ← mul_pow]; norm_num
  calc _ = (P.R + 1 : ℝ) / (4 ^ P.m * 8 ^ P.m) := by rw [← precision]; ring
    _ ≤ 4 ^ P.m / (4 ^ P.m * 8 ^ P.m) := div_le_div_of_nonneg_right steps (by positivity)
    _ = 1 / 8 ^ P.m := by rw [← div_div, div_self (by positivity)]

namespace AreAccurate
variable {T} (h : T.AreAccurate)
include h

theorem close_gen : Close (1 / 2 ^ (5 * P.m) + P.R * (1 / 2 ^ (5 * P.m))) T.scheme.gen P.scheme.gen := by
  refine (h.prime.bind_left _).trans ?_
  rw [law_bind, P.gen_eq]
  refine Close.bind _ fun q => ?_
  have copies := ((h.key q).iid (Fin P.R)).map fun keys =>
    ((bin P.m q, fun r => (keys r).1), (bin P.m q, fun r => (keys r).2))
  simp only [Parameters.writtenKeyGen, Law.iid, Law.pi_map, Fintype.card_fin] at copies
  exact copies

theorem close_enc (pk : P.PublicKey) (β : F2) : Close (P.R * (1 / 2 ^ (5 * P.m))) (T.scheme.enc pk β) (P.scheme.enc pk β) :=
  (Close.pi fun r => h.encrypt pk.1 (pk.2 r) β).mono (by simp)

theorem close_totalScore (sk : P.SecretKey) (c : P.Ciphertext) :
    |(∑ r, num (T.score (sk.1, sk.2 r, c r)) : ℕ) / 2 ^ (5 * P.m) - (P.R + P.totalScore sk c)| ≤
      P.R * (1 / 2 ^ (5 * P.m)) := by
  have total := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun (r : Fin P.R) _ => h.score sk.1 (sk.2 r) (c r))
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sum, Finset.sum_div, Parameters.totalScore] using total

/-- Accurate steps give a rounding of the scheme. -/
theorem isRounding (few : P.R ≤ 2 ^ P.m) : P.IsRounding T.scheme := by
  have small : P.R * (1 / 2 ^ (5 * P.m)) ≤ (1 : ℝ) / 8 ^ P.m :=
    (le_add_of_nonneg_left (by positivity)).trans (errors_add_up few)
  refine ⟨h.close_gen.mono (errors_add_up few), fun pk β => (h.close_enc pk β).mono small, fun sk c clear => ?_⟩
  obtain ⟨above, below⟩ := abs_le.1 ((h.close_totalScore sk c).trans small)
  have same : P.R * 2 ^ (5 * P.m) < ∑ r, num (T.score (sk.1, sk.2 r, c r)) ↔ 0 < P.totalScore sk c := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← lt_div_iff₀ (by positivity)]
    rcases lt_abs.1 clear with sign | sign <;> constructor <;> intro _ <;> linarith
  exact (if_congr same rfl rfl).trans (apply_ite some _ _ _).symm

end AreAccurate
end Steps
end NumberPartitioning

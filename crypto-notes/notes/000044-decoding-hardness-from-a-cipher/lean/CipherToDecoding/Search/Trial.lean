import CipherToDecoding.Search.Site
import CipherToDecoding.Search.Redraw

/-!
# The test of a guess

A *trial* undoes the last step of some known pairs under a guess `κ` of the final key, mixes the bits, redoes the last
step, and examines the predictor on the result, with the rows of the last matrix mixed in the same way. If the guess is
right, these are true pairs for the mixed matrix.

The sign of the predictor's correlation is unknown, so the *statistic* for a depth `d` multiplies two trials: one on all
test pairs and one on the test pairs of depth `d`. For the true guess it is about the square of the correlation, at
every depth (`TrueGuess`). For a wrong guess it has a random sign at each depth (`WrongGuess`). The paper analyses the
sampling algorithm itself. Here the statistics are exact means, and a circuit estimates them afterwards.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Function Matrix

/-- Square matrices that act on blocks. -/
abbrev Square (E : Cipher) : Type := Matrix (ZMod E.n) (ZMod E.n) F2

/-- How the errors of two trials add up in their product. -/
theorem abs_mul_sub_mul_le {a a' b b' π : ℝ} (ha : |a| ≤ 1) (hb : |b'| ≤ π) :
    |a * b - a' * b'| ≤ π * |a - a'| + |b - b'| := by
  rw [show a * b - a' * b' = b' * (a - a') + a * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (mul_le_of_le_one_left (abs_nonneg _) ha)

variable {E : Cipher} {q : ℕ}

namespace Site
variable (σ : Site E)

/-- What mixing adds to the block `u`. The last round key is not mixed, and has to be taken off first. It is guessed as
`c` on the hashed positions, and a random bit `b` stands for its effect at the far positions. -/
def shift (c : Block E.n) (X : Square E) (b : F2) (u : Block E.n) : Block E.n :=
  σ.mix X *ᵥ (u + c) + Pi.single σ.j b

/-- The ciphertext that a trial shows in place of `C`. -/
def convert (c κ : Block E.n) (X : Square E) (b : F2) (C : Block E.n) : Block E.n :=
  chi (undo κ C + σ.shift c X b (undo κ C)) + κ

/-- The key is known so far above `j` that the hashed positions are almost never misread. -/
theorem pr_misread_near_j {k κ : Block E.n} (known : AgreeOn κ k σ.j (-1) (29 * σ.ℓ)) {S : Finset (ZMod E.n)}
    (hS : S ⊆ σ.scrambled) :
    ((unif _).pr fun u => ¬AgreeOn (reread k κ u) u σ.j (-1) (14 * σ.ℓ + 2)) ≤
      2 * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card)) := by
  have := σ.three_le
  have := σ.fits
  refine (pr_not_agreeOn (ℓ := 7 * σ.ℓ) (known.mono le_rfl (by omega)) (by omega)).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (σ.tiny_le hS) zero_le_two

end Site

/-- Everything but the last matrix is fixed: the map `G` from the plaintext to the input of the last matrix, the final
key `k`, the last round key `k'`, and the predictor, which is shown a last matrix. -/
structure Target (E : Cipher) (q : ℕ) where
  G : Block E.n → Block E.n
  bijective : Bijective G
  (k k' : Block E.n)
  predictor : Square E → Predictor (Block E.n) q

namespace Target
variable (T : Target E q) (σ : Site E) (c κ : Block E.n) (L : GL (ZMod E.n) F2)

/-- The block before the last step. -/
def rounds (P : Block E.n) : Block E.n := L.val *ᵥ T.G P + T.k'

/-- The correlation of the predictor with the bit `u j`, on true pairs for the last matrix `L`. The bit `b` is added to
the last round key at `j`. -/
def ideal (j : ZMod E.n) (L : GL (ZMod E.n) F2) (b : F2) (selected : Block E.n → Prop := fun _ => True) : ℝ :=
  (T.predictor L).correlation (fun β => flipped (T.rounds L) T.k j (b + β)) selected

/-- The correlation in a trial, on the test pairs that are read with the pattern `v` on `S`. -/
def trial (X : Square E) (b : F2) (S : Finset (ZMod E.n)) (v : Block E.n) : ℝ :=
  (T.predictor (σ.mixer X * L).val).correlation (fun β P => σ.convert c κ X (b + β) (chi (T.rounds L P) + T.k))
    fun P => Shows S v (reread T.k κ (T.rounds L P))

/-- The statistic of the guess `κ` at the depth `d`. -/
def statistic (d : ℕ) : ℝ :=
  (unif (Square E × F2)).ex fun θ => T.trial σ c κ L θ.1 θ.2 ∅ 0 * T.trial σ c κ L θ.1 θ.2 σ.scrambled (σ.pattern d)

theorem rounds_bijective : Bijective (T.rounds L) := Finite.injective_iff_bijective.1 fun _ _ h =>
  T.bijective.1 (mulVec_injective_of_isUnit L.isUnit (add_right_cancel h))

theorem rounds_mixer (X : Square E) (P : Block E.n) :
    T.rounds (σ.mixer X * L) P = T.rounds L P + σ.mix X *ᵥ (T.rounds L P + T.k') := by
  simp only [rounds, add_add_cancel_right, Units.val_mul, ← mulVec_mulVec]
  rw [show (σ.mixer X).val = 1 + σ.mix X from rfl, add_mulVec, one_mulVec, add_right_comm]

theorem pr_rounds (A : Block E.n → Prop) : ((unif _).pr fun P => A (T.rounds L P)) = (unif _).pr A :=
  pr_unif_comp (law_bijective (T.rounds_bijective L)) A

theorem pr_selected (S : Finset (ZMod E.n)) (v : Block E.n) :
    ((unif _).pr fun P => Shows S v (reread T.k κ (T.rounds L P))) = 1 / 2 ^ S.card :=
  (pr_unif_comp (law_bijective ((reread_bijective T.k κ).comp (T.rounds_bijective L))) (Shows S v)).trans (pr_shows S v)

/-- A trial is bounded by the share of the test pairs that it selects. -/
theorem abs_trial_le (X : Square E) (b : F2) (S : Finset (ZMod E.n)) (v : Block E.n) :
    |T.trial σ c κ L X b S v| ≤ 1 / 2 ^ S.card :=
  (Predictor.abs_correlation_le _ _ _).trans_eq (T.pr_selected κ L S v)

end Target

end CipherToDecoding.Search

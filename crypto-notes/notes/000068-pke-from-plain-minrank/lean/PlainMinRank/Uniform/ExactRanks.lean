import PlainMinRank.Uniform.Garble
import PlainMinRank.Uniform.Absorb

/-!
# Making the factors `L` and `X` uniform (Step 1 of Proposition 18.3)

After multiplication by uniform matrices on both sides, nothing is left of `L` and `X` but their ranks. (These matrices are
oblong, so that they have full rank almost always. The paper uses invertible ones.) The ranks are known when an input sample is
drawn. They are raised to fixed values by public noise terms whose ranks are powers of two, with the binary digits of the
difference as the secret.
-/

namespace PlainMinRank.Uniform
open Complexity Matrix Noise Tests

variable {𝒟 : Tests} {ε : ℝ} {p p' m m' b K k a w n : ℕ}

theorem withLeft_random_mul (L : Mat p' a) :
    ((unif (Mat p p')).bind fun G => (withLeft (G * L) : Law (Fin b → Mat p m))) = left L.rank := by
  obtain ⟨B, B', Q, Q', eq, hB, hQ⟩ := exists_factorization L
  rw [left, ← law_mul_of_left_inverse hB, law_bind]
  exact Law.bind_congr _ fun G => by rw [← withLeft_mul (G * B) hQ, Matrix.mul_assoc, eq]

theorem withRight_mul_random (X : Mat w m') :
    ((unif (Mat m m')).bind fun G => (withRight (X * Gᵀ) : Law (Fin b → Mat p m))) = right X.rank := by
  simp only [right_eq, ← rank_transpose X, ← withLeft_random_mul, withRight_eq, transpose_mul, transpose_transpose, Law.bind_map]

/-- Multiplication by uniform matrices turns fixed factors into uniform ones of the same ranks. -/
theorem hidesCode_ranks {Ω : Type} {μ : Law Ω} {L : Ω → Mat p' a} {X : Ω → Mat w m'}
    (h : 𝒟.HidesCode ε K (μ.bind fun ω => plus (withLeft (L ω)) (withRight (X ω)) : Law (Fin b → Mat p' m')))
    (rows : 2 ^ p / 2 ^ p' ≤ ε) (columns : 2 ^ m / 2 ^ m' ≤ ε) :
    𝒟.HidesCode (ε + ε + ε) K (μ.bind fun ω => twoSided (L ω).rank (X ω).rank : Law (Fin b → Mat p m)) := by
  have hε := Near.nonneg h
  have full_rank (G : Mat p p') (H : Mat m m') (G' H') (hG : G * G' = (1 : Mat p p)) (hH : H * H' = (1 : Mat m m)) :
      𝒟.HidesCode ε K (μ.bind fun ω => plus (withLeft (G * L ω)) (withRight (X ω * Hᵀ)) : Law (Fin b → Mat p m)) := by
    have hH' : (H' : Mat m' m)ᵀ * Hᵀ = 1 := by rw [← transpose_mul, hH, transpose_one]
    have cancel {n} (E : Mat p n) : G * ((G' : Mat p' p) * E) = E := by rw [← Matrix.mul_assoc, hG, Matrix.one_mul]
    convert h.image (.mk' (fun E j => G * E j * Hᵀ) fun _ _ => funext fun j => by simp [Matrix.mul_add, Matrix.add_mul])
      fun E => ⟨fun j => G' * (E j * H'ᵀ), funext fun j => by simp [cancel, Matrix.mul_assoc, hH']⟩ using 1
    have hR := law_of_onto (fun (R : Fin b → Mat a m') j => R j * Hᵀ) fun R =>
      ⟨fun j => R j * H'ᵀ, by simp [Matrix.mul_assoc, hH']⟩
    have hY := law_of_onto (fun (Y : Fin b → Mat p' w) j => G * Y j) fun Y => ⟨fun j => G' * Y j, by simp [cancel]⟩
    simp only [plus, withLeft, withRight, ← law_comp hR, ← law_comp hY]
    same_law ω R Y
    exact funext fun j => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have mixed := near_bind_mostly (add_nonneg hε hε) (pr_no_right_inverse.trans (by simpa using rows)) fun G ⟨G', hG⟩ =>
    near_bind_mostly hε (pr_no_right_inverse.trans (by simpa using columns)) fun H ⟨H', hH⟩ => full_rank G H G' H' hG hH
  refine mixed.congr ?_ (by simp only [Law.bind_const])
  simp only [twoSided, ← withLeft_random_mul, ← withRight_mul_random, noisyCodeword, plus]
  same_law

/-- Any amount of noise below `2 ^ n` is a combination of `n` public noise terms. -/
theorem exists_digits {V : Type} [AddCommGroup V] [Module F2 V] (N : ℕ → Law V) (zero : N 0 = .pure 0)
    (add : ∀ x y, N (x + y) = plus (N x) (N y)) (n : ℕ) :
    ∃ Z : Law (Fin n → V), ∀ x < 2 ^ n, ∃ ψ, N x = Z.map fun z => codeword z ψ := by
  induction n with
  | zero => exact ⟨.pure 0, fun x hx => ⟨0, by simp [show x = 0 by omega, zero, codeword]⟩⟩
  | succ n ih =>
    obtain ⟨Z, ih⟩ := ih
    refine ⟨(N (2 ^ n)).bind fun top => Z.map (Fin.cons (α := fun _ => V) top), fun x hx => ?_⟩
    rcases lt_or_ge x (2 ^ n) with small | large
    · obtain ⟨ψ, h⟩ := ih x small
      exact ⟨Fin.cons 0 ψ, by simp [h, codeword, Fin.sum_univ_succ]⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le large
      obtain ⟨ψ, h⟩ := ih y (by omega)
      exact ⟨Fin.cons 1 ψ, by simp [add, plus, h, codeword, Fin.sum_univ_succ]⟩

/-- An input distribution whose noise is exactly a uniform compression family. -/
theorem Unif.exact_ranks (h : Unif 𝒟 ε .ryUniform p' m' b K a w) (rows : 2 ^ p / 2 ^ p' ≤ ε) (columns : 2 ^ m / 2 ^ m' ≤ ε)
    (ha : a < 2 ^ n) (hw : w < 2 ^ n) (short : n + n ≤ k) : Input 𝒟 (3 * ε) .uniform p m b K k a w := by
  obtain ⟨_, ⟨Ω, μ, f, fixed, rfl⟩, hides⟩ := h
  choose L X hf using fixed
  obtain rfl := funext hf
  obtain ⟨Z₁, h₁⟩ := exists_digits (fun x => (twoSided x 0 : Law (Fin b → Mat p m))) twoSided_zero (twoSided_add · 0 · 0) n
  obtain ⟨Z₂, h₂⟩ := exists_digits (fun x => (twoSided 0 x : Law (Fin b → Mat p m))) twoSided_zero (twoSided_add 0 · 0 ·) n
  choose ψ₁ h₁ using fun ω => h₁ (a - (L ω).rank) (by omega)
  choose ψ₂ h₂ using fun ω => h₂ (w - (X ω).rank) (by omega)
  have total (ω) : (twoSided a w : Law (Fin b → Mat p m)) = plus (twoSided (L ω).rank (X ω).rank)
      (plus (Z₁.map fun z => codeword z (ψ₁ ω)) (Z₂.map fun z => codeword z (ψ₂ ω))) := by
    rw [← h₁, ← h₂, ← twoSided_add, ← twoSided_add, add_zero, zero_add, Nat.add_sub_cancel' (L ω).rank_le_width,
      Nat.add_sub_cancel' (X ω).rank_le_height]
  have input := input_of_addition (μ := μ.bind fun ω => (twoSided (L ω).rank (X ω).rank).map fun E : Fin b → Mat p m => (ω, E))
    (E := Prod.snd) (μ' := Z₁.prod Z₂) (k := k) (hidesCode_ranks hides rows columns) (fun z => Sum.elim z.1 z.2) (fun _ _ => 0)
    (fun ω _ => Sum.elim (ψ₁ ω.1) (ψ₂ ω.1)) (by simpa using short) fun _ => .of_eq le_rfl rfl
  refine .of input (by linarith) (Fintype.card_fin K).le (Kind.holds_twoSided _ a w)
    (.of_eq (by linarith [Near.nonneg hides]) (((μ.bind_const _).symm.trans (μ.bind_congr total)).trans ?_))
  unfold plus
  same_law ω E z₁ z₂
  simp [codeword_sumElim]

/-- **Step 1 of Proposition 18.3.** It gives up a factor `q` in the numbers of rows and columns. -/
theorem Hidden.exact_ranks {l : Filter Scale} [Regime l] (h : Hidden l .ryUniform (p + 1) (m + 1) b K a w)
    (fits : 1 ≤ p ∧ 1 ≤ m ∧ 3 ≤ k) : HasInputs l .uniform p m b K k a w := by
  refine Regime.absorb 1 ?_
  filter_upwards [h, Regime.large (l := l) 16, Regime.large (l := l) (a + w + 1), Regime.pos l, rarely l]
    with s h hq large hε rare
  have spare (x y : ℕ) (h : x < y) : 2 * s.q ^ x ≤ s.q ^ y := by have := sixteen_mul_pow_le hq h; omega
  have digits (x : ℕ) (h : x < s.q) : s.q ^ x < 2 ^ s.q ^ 2 := by
    rw [sq, pow_mul]
    exact (Nat.pow_lt_pow_right (by omega) h).trans_le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  refine (h.exact_ranks (rare _ _ (by omega) (spare _ _ (by omega))) (rare _ _ (by omega) (spare _ _ (by omega)))
    (digits a (by omega)) (digits w (by omega)) (by have := spare 2 k (by omega); omega)).mono ?_ le_rfl le_rfl
  linarith only [sixteen_mul_le hq hε, hε]

end PlainMinRank.Uniform

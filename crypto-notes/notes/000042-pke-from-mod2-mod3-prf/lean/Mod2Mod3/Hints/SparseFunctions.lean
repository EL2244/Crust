import BlockCiphers.LargeSBoxes.CircularSecurity.Stretch
import Mod2Mod3.Hints.Amplification
import Mod2Mod3.Hints.Generator
import Mod2Mod3.Labels.MildlyHard
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits

/-! # Circular security from any sparse function

This file joins the steps at one length. The last two, the hard-core bit and the lengthening of the labels, are proved in
the projects for Three XORs and for block ciphers. -/

namespace Mod2Mod3
open Complexity Cryptography BlockCiphers.Standard Function

/-- Hard instances in the form in which Three XORs states them. -/
theorem HardInstances.lock {N T S : ℕ} {J : Type} [Finite J] (h : HardInstances N J T S (3 / 4)) : AnyPredicate.Lock N J T S := by
  obtain ⟨Ω, Param, _, _, _, _, ρ, hidden, g, short, small, hard⟩ := h
  let bits : Pke.Bits Param := ⟨Idx Param, bit⟩
  have : SameBits Param := ⟨rfl⟩
  exact ⟨Ω, Param, ‹_›, ‹_›, bits, ‹_›, ρ, hidden, g, short, hasCirc_iff.2 small,
    fun A size => (pr_unif_eq_pr _).trans_le (hard A (hasCirc_iff.1 size))⟩

/-- Let F have at most τ² terms and size 2^τ, and let circuits of size 2^O(L) predict it with error at least 2^-τ. Then
circuits of size 2^L do not solve the hint problem with 2^y hidden bits, for every y from O(τ) to L. -/
theorem hintIsHard_of_sparse : ∃ c, ∀ {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] {n τ y L : ℕ}
    {F : (ι → F2) → Str n → F3} {key : Ω → ι → F2}, (∀ k, Sparse (τ ^ 2) (F k)) → 0 < τ → Fintype.card ι ≤ 2 ^ τ →
    n ≤ 2 ^ τ → HasCirc (uncurry F) (2 ^ τ) → c * τ ≤ y → y ≤ L → 7 * L ≤ 2 ^ τ →
    MildlyUnpredictable (fun ω => F (key ω)) uniformInputs (2 ^ (c * L)) (1 / (2 ^ τ : ℕ)) →
    Generic.HintIsHard y L := by
  obtain ⟨c₁, generator⟩ := exists_generator
  obtain ⟨c₂, mildlyHard⟩ := mildly_hard_instances
  obtain ⟨c₃, hardCoreBit⟩ := AnyPredicate.xorLockSt
  -- The labels have at most 2^(k₁ τ) bits. The sizes of the instances grow to 2^(k₂ τ), 2^(7 k₂ τ) and 2^(k₃ τ).
  obtain ⟨k₁, hk₁⟩ : ∃ k, k = c₁ + 1 := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, k = k₁ * c₂ + k₁ + 1 := ⟨_, rfl⟩
  obtain ⟨k₃, hk₃⟩ : ∃ k, k = c₃ * (k₂ * 7) + c₃ + k₂ := ⟨_, rfl⟩
  refine ⟨7 * c₁ + 52 * k₃ + 30, fun {ι Ω _ _ _ n τ y L F key} sparse τ_pos short_key short size y_ge y_le L_le hard => ?_⟩
  have pow {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  have inv {i j : ℕ} (le : i ≤ j) : 1 / ((2 ^ j : ℕ) : ℝ) ≤ 1 / (2 ^ i : ℕ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 (pow le))
  have t₁ : k₁ * τ = τ * c₁ + τ := by rw [hk₁]; ring
  have t₂ : k₂ * τ = k₁ * τ * c₂ + k₁ * τ + τ := by rw [hk₂]; ring
  have t₃ : k₃ * τ = c₃ * (k₂ * τ * 7) + c₃ * τ + k₂ * τ := by rw [hk₃]; ring
  have := Nat.le_mul_of_pos_right c₃ τ_pos
  rw [show (7 * c₁ + 52 * k₃ + 30) * τ = 7 * (τ * c₁) + 52 * (k₃ * τ) + 30 * τ by ring] at y_ge
  rw [show (7 * c₁ + 52 * k₃ + 30) * L = c₁ * (7 * L) + 52 * (k₃ * L) + 30 * L by ring] at hard
  -- A generator with seeds of m bits.
  obtain ⟨m, m_le, stretch⟩ := generator (y := y) (Λ := 7 * L) (pow τ_pos) short_key short size (by omega) L_le
    ((pow_mul ..).ge.trans (pow (by omega))) (hard.mono (pow (by omega)) le_rfl)
  rw [← pow_mul] at m_le stretch
  -- The answers of the chosen-input attack, encrypted under themselves with labels of 2m bits, are sometimes hard to find.
  obtain ⟨N, N_le, mild⟩ := mildlyHard (T := 2 ^ (k₁ * τ)) (Z := 2 ^ (29 * L)) (Fin m ⊕ Fin m) (fun ω => sparse (key ω))
    τ_pos (pow (by omega)) (short.trans (pow (by omega)))
    (by have := pow (show τ * c₁ + 1 ≤ k₁ * τ by omega); simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (hard.mono (by
      have := pow (show k₁ * τ * c₂ ≤ 29 * L by omega)
      have := pow (show 29 * L + 1 ≤ c₁ * (7 * L) + 52 * (k₃ * L) + 30 * L by omega)
      rw [← pow_mul]
      omega) (inv (by omega)))
  have fits : (2 ^ (k₁ * τ)) ^ c₂ ≤ 2 ^ (k₂ * τ) := (pow_mul ..).ge.trans (pow (by omega))
  -- For many copies they are usually hard to find.
  obtain ⟨N', N'_le, amplified⟩ := HardInstances.amplify (T := 2 ^ (k₂ * τ)) (S := 2 ^ (28 * L + k₃ * τ))
    (pow (i := 1) (by omega)) (N_le.trans fits) (mild.mono fits
      ((Nat.mul_le_mul (pow_mul ..).ge (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))).trans
        ((pow_add ..).ge.trans (pow (by omega))))
      (by have := inv (show k₁ * τ + 1 ≤ k₂ * τ by omega); rw [pow_succ', Nat.cast_mul] at this; exact sub_le_sub_left this 1))
  rw [← pow_mul] at N'_le amplified
  -- So one hidden bit of a larger instance is very hard to guess.
  obtain ⟨r, v, g, i, r_le, v_le, g_size, unsolved⟩ := hardCoreBit N' m _ (k₂ * τ * 7) (L + 3 * y) _ N'_le
    (m_le.trans (pow (by omega))) (le_trans (by omega) (L_le.trans (pow (by omega)))) le_rfl
    (show _ ≤ 28 * L + k₃ * τ by omega) amplified.lock
  have larger := pow (show c₃ * (k₂ * τ * 7) + c₃ ≤ k₃ * τ by omega)
  -- The generator makes the labels as long as the secret.
  obtain ⟨W, _, _, _, Seed, _, _, seed, G, W_le, G_size, pseudorandom⟩ := stretch
  rw [← pow_add] at W_le G_size
  have advantage : (1 : ℝ) / 2 ^ (7 * L) ≤ 1 / 2 ^ (L + 2 * y) := by simpa using inv (show L + 2 * y ≤ 7 * L by omega)
  exact BlockCiphers.LargeSBoxes.longStringsStep m (τ * c₁) (k₃ * τ) y L (m_le.trans (pow (by omega))) (by omega)
    ⟨W, ‹_›, ‹_›, ‹_›, Seed, ‹_›, ‹_›, seed, G, W_le, G_size,
      pseudorandom.mono (pow (show L + 6 * y ≤ 7 * L by omega)) advantage⟩
    ⟨r, v, g, i, r_le.trans larger, v_le.trans larger, g_size.mono larger, unsolved⟩

end Mod2Mod3

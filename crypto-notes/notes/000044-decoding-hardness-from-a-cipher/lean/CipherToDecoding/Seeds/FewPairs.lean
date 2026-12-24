import CipherToDecoding.Cipher.Family
import CipherToDecoding.Search.Costs
import CipherToDecoding.Seeds.Generator
import Shared.Cryptography.OneWay.ManyBits

/-!
# The seed of Theorem 7.5

If key recovery from `n / 4` pairs costs `2 ^ n ^ β`, then a key of a little more than `s ^ (1 / β)` bits is safe at the
scale `s`. It has a hard core, the hard core gives a generator, and the generator makes the key a seed.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter Shared Search

/-! ## The parameters of the Goldreich-Levin theorem -/

theorem Search.glSize_le {n L : ℕ} (short : n ≤ L) (large : 16 ≤ L) : glSize n L (L ^ 2) ≤ L ^ 17 := by
  have power {a b : ℕ} (h : a ≤ b) : L ^ a ≤ L ^ b := Nat.pow_le_pow_right (by omega) h
  have three : 3 ≤ L ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) L)
  calc _ ≤ L * ((L * (L ^ 2) ^ 2 + L ^ 5) * (L + L) + (L * (L ^ 2) ^ 2 + L ^ 5) ^ 3) := by
        unfold glSize
        gcongr <;> omega
    _ ≤ L ^ 17 := by
        linarith [power (show 7 ≤ 16 by omega), Nat.mul_le_mul_right (L ^ 16) large, Nat.zero_le (L ^ 16)]

theorem Search.glError_le {n L : ℕ} (short : n ≤ L) (large : 16 ≤ L) :
    glError n (L ^ 2) (L ^ 2 * (1 / L ^ 17)) ≤ 2 / L ^ 2 := by
  have pos : 0 < L := by omega
  have power {a b : ℕ} (h : a ≤ b) : L ^ a ≤ L ^ b := Nat.pow_le_pow_right pos h
  have guesses : 2 * (n * (L ^ 2) ^ 2 + 1) ≤ L ^ 13 := by
    linarith [Nat.mul_le_mul_right (L ^ 4) short, Nat.mul_le_mul_right (L ^ 5) large, power (show 6 ≤ 13 by omega),
      Nat.one_le_pow 5 L pos]
  have : (0 : ℝ) < L := by exact_mod_cast pos
  calc _ ≤ (1 / L ^ 2 + L ^ 13 * (L ^ 2 * (1 / L ^ 17)) : ℝ) := by
        rw [glError, Nat.cast_pow]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast guesses) (by positivity))
    _ = _ := by field_simp; norm_num

/-- A string of at most `2 ^ ℓ` bits that costs `2 ^ (17 ℓ)` to find has `2 ℓ` hard-core bits. -/
theorem Search.parities_pseudorandom {Y ι : Type} [Bits Y] [Fintype ι] [DecidableEq ι] {μ : Law (Y × (ι → F2))} {ℓ : ℕ}
    (hard : Unpredictable μ (2 ^ (17 * ℓ)) (1 / (2 ^ (17 * ℓ) : ℕ))) (large : 4 ≤ ℓ) (short : Fintype.card ι ≤ 2 ^ ℓ) :
    PseudorandomGiven (μ.bind fun p => law fun A : Matrix (Fin (2 * ℓ)) ι F2 => ((p.1, A), A.mulVec p.2))
      (2 ^ ℓ) (1 / 2 ^ ℓ) := by
  have linear : 4 * ℓ ≤ 2 ^ ℓ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le large
    have := @Nat.lt_two_pow_self d
    rw [pow_add]
    omega
  rw [pow_mul'] at hard
  refine ((hard.mono (glSize_le short (by omega)) le_rfl).mulVec (by positivity) (2 * ℓ)).mono le_rfl ?_
  have error := glError_le short (by omega)
  have linear : (4 * ℓ : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast linear
  rw [pow_mul']
  push_cast at error ⊢
  calc _ ≤ (2 * ℓ * (2 / (2 ^ ℓ) ^ 2) : ℝ) := mul_le_mul_of_nonneg_left error (by positivity)
    _ = 4 * ℓ / 2 ^ ℓ * (1 / 2 ^ ℓ) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 linear)

/-! ## The seed -/

variable {y β : ℝ} (E : Family y) (𝓛 : ∀ i, (E.member i).Ensemble)

/-- If key recovery from few pairs costs `2 ^ n ^ β`, then on a hard core the key has `2 n ^ β₁` hard-core bits, for any
`β₁ < β`. -/
theorem Family.eventually_hardCore (h : KeyRecoveryHard E.member (· / 4) (subexp β) fun i => (𝓛 i).matrices) {β₁ : ℝ}
    (pos : 0 < β₁) (lt : β₁ < β) :
    ∃ C, ∀ᶠ i in atTop, Nonempty ((E.member i).HardCore ⌈((E.member i).n : ℝ) ^ β₁⌉₊ C) := by
  obtain ⟨δ, hδ, hard⟩ := h
  obtain ⟨c, bounded⟩ := E.exists_bounded
  have quarter : 0 < δ / 4 := by positivity
  obtain ⟨C, hC⟩ := exists_nat_one_div_lt quarter
  have large : ∀ᶠ n : ℕ in atTop, 4 ≤ ⌈(n : ℝ) ^ β₁⌉₊ := by growth
  have short := eventually_poly_le_two_pow .id pos
  have check := eventually_poly_le_two_pow (polyBounded_checkSize c) pos
  have size := eventually_poly_le_subexp (f := fun S => S * (C + 1) * (2 * S + S)) (by fun_prop) 17 pos lt
  have at_n {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) := E.tendsto_n.eventually h
  refine ⟨C + 1, ?_⟩
  filter_upwards [hard, at_n large, at_n short, at_n check, at_n size, at_n (eventually_ambiguity_lt quarter),
    at_n (eventually_ambiguity_lt one_half_pos)] with i hard large short check size unique half
  generalize ⌈((E.member i).n : ℝ) ^ β₁⌉₊ = ℓ at large short check size
  have check := check.trans (Nat.pow_le_pow_right two_pos (show ℓ ≤ 17 * ℓ by omega))
  obtain ⟨μ, secure, entropy⟩ := exists_hard_core (𝓛 i) (bounded i) hard C.succ_pos (Nat.two_pow_pos (17 * ℓ))
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_left check _)).trans size)
    (by push_cast; linarith [div_eq_mul_one_div (2 : ℝ) (C + 1)]) half.le
  exact ⟨μ, parities_pseudorandom secure large (by rwa [ZMod.card]), entropy⟩

/-- **(Seed)** holds for every `ξ` between `1 / β` and 2, if key recovery from `n / 4` pairs costs `2 ^ n ^ β`. -/
theorem Family.seed_of_few_pairs {ξ : ℝ} (h : KeyRecoveryHard E.member (· / 4) (subexp β) fun i => (𝓛 i).matrices)
    (pos : 0 < β) (one : β < 1) (lower : 1 / β < ξ) (upper : ξ < 2) (I : ℕ → Type) [∀ s, Fintype (I s)]
    [∀ s, Nonempty (I s)] (pad : PolyBounded fun s => Fintype.card (I s)) : Nonempty (Seed ξ I) := by
  -- the block length is about `s ^ a`, and the generator stretches by `n ^ β₁ = ω(s)` bits
  obtain ⟨a, βa, aξ⟩ := exists_between lower
  have ha : 0 < a := (one_div_pos.2 pos).trans βa
  obtain ⟨β₁, aβ, lt⟩ := exists_between ((one_div_lt pos ha).1 βa)
  have hβ : 0 < β₁ := (one_div_pos.2 ha).trans aβ
  have product : 1 < a * β₁ := (div_lt_iff₀' ha).1 aβ
  -- choose a cipher `F s` of this block length that has a hard core
  obtain ⟨c, bounded⟩ := E.exists_bounded
  obtain ⟨C, cores⟩ := E.eventually_hardCore 𝓛 h hβ lt
  obtain ⟨first, good⟩ := eventually_atTop.1 (cores.and (E.tendsto_n.eventually (eventually_ge_atTop 4)))
  obtain ⟨i, large, near⟩ := E.exists_index ha
  obtain ⟨F, member, near⟩ : ∃ F : ℕ → Cipher, (∀ s, ∃ i ≥ first, F s = E.member i) ∧
      ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ a ≤ (F s).n ∧ (F s).n ≤ 3 * (s : ℝ) ^ a :=
    ⟨fun s => E.member (max (i s) first), fun s => ⟨_, le_max_right _ _, rfl⟩, by
      filter_upwards [near, large.eventually (eventually_ge_atTop first)] with s near large
      rwa [max_eq_left large]⟩
  have good (s) : Nonempty ((F s).HardCore ⌈((F s).n : ℝ) ^ β₁⌉₊ C) ∧ 4 ≤ (F s).n ∧ (F s).Bounded c :=
    let ⟨i, hi, e⟩ := member s
    e ▸ ⟨(good i hi).1, (good i hi).2, bounded i⟩
  have one_le (s) : (1 : ℝ) ≤ (F s).n := by exact_mod_cast NeZero.pos (F s).n
  have stretch (s) : 0 < ⌈((F s).n : ℝ) ^ β₁⌉₊ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith [one_le s]) _)
  have le (s) : ⌈((F s).n : ℝ) ^ β₁⌉₊ ≤ (F s).n :=
    Nat.ceil_le.2 (by simpa using Real.rpow_le_rpow_of_exponent_le (one_le s) (lt.trans one).le)
  have long (k : ℕ) : ∀ᶠ s in atTop, k * s ≤ ⌈((F s).n : ℝ) ^ β₁⌉₊ := by
    filter_upwards [near, show ∀ᶠ s : ℕ in atTop, (k * s : ℕ) ≤ (s : ℝ) ^ (a * β₁) by growth] with s near big
    rw [Real.rpow_mul (Nat.cast_nonneg s)] at big
    exact Nat.cast_le.1 (big.trans ((Real.rpow_le_rpow (by positivity) near.1 hβ.le).trans (Nat.le_ceil _)))
  have length : ∀ᶠ s : ℕ in atTop, (F s).n ≤ (s : ℝ) ^ ξ := by
    filter_upwards [near, show ∀ᶠ s : ℕ in atTop, 3 * (s : ℝ) ^ a ≤ (s : ℝ) ^ ξ by growth] with s near big
    exact near.2.trans big
  have poly : PolyBounded fun s => (F s).n := polyBounded_iff_eventually.2 ⟨2, by
    filter_upwards [length, show ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ ξ ≤ (s ^ 2 : ℕ) by growth] with s length big
    exact Nat.cast_le.1 (length.trans big)⟩
  obtain ⟨G⟩ := generator_of_hardCore (fun s => (good s).1.some) le long (fun s => (good s).2.2) poly stretch
    fun s => (good s).2.1
  -- the stretch exceeds `s`, so the number of steps is at most `s ^ (ξ - 1)`
  refine G.seed poly stretch le length ⟨ξ - 1, by linarith, ?_⟩ pad
  filter_upwards [length, long 1, eventually_gt_atTop 0] with s length long pos
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [Real.rpow_sub (by exact_mod_cast pos), Real.rpow_one, le_div_iff₀ (by exact_mod_cast pos)]
  refine le_trans ?_ length
  exact_mod_cast (Nat.mul_le_mul_left _ ((one_mul s).ge.trans long)).trans (Nat.div_mul_le_self _ _)

end CipherToDecoding

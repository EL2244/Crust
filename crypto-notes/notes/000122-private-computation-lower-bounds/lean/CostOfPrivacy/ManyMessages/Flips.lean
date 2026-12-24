import CostOfPrivacy.ManyMessages.Description

/-!
# Flipped messages cannot be much shorter than the values that they determine (Lemma 11.3)

Otherwise every centre of a description saves a bit. There is room for `2ˢ / s ^ (2 τ)` centres, up to a constant,
where `s = k n` is the total input length, and the store costs only `2ˢ / s ^ (3 τ)` bits.

Parts (a) and (b) of the paper's lemma are the two cases of `Worth`, and any number `τ` of flips is allowed. Our sets
of messages need not have a power of two as their size, so each length is rounded up at the cost of one bit.
-/

noncomputable section

namespace CostOfPrivacy.ManyMessages

open Finset Filter
open Real (logb)

variable {k n s τ : ℕ} {J : Finset (Fin k)} {ℓ : Fin k → ℕ} {ρ κ α : ℝ}

/-- If a centre costs less than its flips are worth, and there is room for more centres than the store has bits, then
the description compresses the function. -/
theorem fraction_with_lengths (worth : Worth ρ κ) {K saving : ℝ} (hK : Fintype.card (Flip n τ J) ≤ K)
    (cheap : centreBits n J ℓ + 2 ≤ κ * Fintype.card (Flip n τ J))
    (room : Fintype.card (Cell τ J ℓ) + 1 + saving ≤ α * 2 ^ (k * n) / K ^ 2) :
    fraction (fun f : Fn k n => ∃ π, HasCommonEncoding π f ρ α ∧ ∀ i ∈ J, Nat.card (π.Msg i) ≤ 2 ^ ℓ i) ≤
      2 ^ (-saving) := by
  have some_flip : 0 < Fintype.card (Flip n τ J) := Nat.pos_of_ne_zero fun none => by
    rw [none, Nat.cast_zero] at cheap
    linarith [Nat.cast_nonneg (α := ℝ) (centreBits n J ℓ)]
  have := Fintype.card_pos_iff.1 some_flip
  refine (fraction_mono fun f ⟨π, common, short⟩ => ?_).trans
    (worth.incompressible (isCode_description (n := n) (τ := τ) (J := J) (ℓ := ℓ)) decode saving)
  obtain ⟨v, U₀, large, encodes⟩ := common (Flip n τ J) mask
  obtain ⟨U, sub, far, many⟩ := exists_far_apart (mask : Flip n τ J → _) U₀
  obtain ⟨d, centres, size, right⟩ := exists_description short v U far fun x hx => encodes x (sub hx)
  have plenty : α * 2 ^ (k * n) / K ^ 2 ≤ #U := by
    rw [div_le_iff₀ (pow_pos ((Nat.cast_pos.2 some_flip).trans_le hK) 2)]
    calc _ ≤ (#U₀ : ℝ) := large
      _ ≤ #U * (Fintype.card (Flip n τ J) : ℝ) ^ 2 := by exact_mod_cast many
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2) (Nat.cast_nonneg _)
  refine ⟨d, right, ?_⟩
  rw [size, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg #U),
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 centres) (show (0 : ℝ) ≤ centreBits n J ℓ + 1 by positivity)]

theorem choose_card_le (J : Finset (Fin k)) : (#J).choose τ ≤ k ^ τ :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by simpa using card_le_univ J) τ)

theorem card_flip_le : Fintype.card (Flip n τ J) ≤ (k * n) ^ τ := by
  rw [card_flip, mul_pow]
  exact Nat.mul_le_mul_right _ (choose_card_le J)

/-- The store is far smaller than the truth table, since `τ` short messages are shorter than the input. -/
theorem card_cell_le (hτ : 0 < τ) (hs : 0 < s) (hk : k ≤ s) (short : ∀ i ∈ J, ℓ i ≤ s / τ - 4 * logb 2 s) :
    Fintype.card (Cell τ J ℓ) ≤ (2 ^ s / (s ^ τ) ^ 3 : ℝ) := by
  have s_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have τ_pos : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have each (T : J.powersetCard τ) : Fintype.card (∀ i : T.1, Str (ℓ i)) ≤ (2 ^ s / (s ^ τ) ^ 4 : ℝ) := by
    obtain ⟨sub, size⟩ := mem_powersetCard.1 T.2
    rw [Fintype.card_pi, prod_congr rfl fun (i : T.1) _ => card_str (ℓ i), prod_pow_eq_pow_sum, sum_coe_sort T.1 ℓ,
      Nat.cast_pow, Nat.cast_ofNat, ← Real.le_logb_iff_pow_le one_lt_two (by positivity), Nat.cast_sum,
      Real.logb_div (by positivity) (by positivity)]
    refine (sum_le_card_nsmul _ _ _ fun i hi => short i (sub hi)).trans_eq ?_
    simp only [size, nsmul_eq_mul, Real.logb_pow, Real.logb_two_two, Nat.cast_ofNat]
    field_simp
  have sets : ((#J).choose τ : ℝ) ≤ s ^ τ := by exact_mod_cast (choose_card_le J).trans (Nat.pow_le_pow_left hk τ)
  rw [Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun T _ => each T).trans ?_
  rw [card_univ, Fintype.card_coe, card_powersetCard, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right sets (by positivity)).trans_eq (by field_simp)

/-- The centres pay for the store, with enough to spare for naming `J` and the lengths. -/
theorem eventually_room (hτ : 0 < τ) (hα : 0 < α) :
    ∀ᶠ s : ℕ in atTop, 2 ^ s / (s ^ τ) ^ 3 + 1 + s ^ 2 ≤ α * 2 ^ s / (s ^ τ) ^ 2 := by
  have spare : ∀ᶠ s : ℕ in atTop, (1 + s ^ 2) * (s ^ τ) ^ 2 ≤ α / 2 * 2 ^ s := by growth
  have large : ∀ᶠ s : ℕ in atTop, 2 / α ≤ s := by growth
  filter_upwards [spare, large] with s spare large
  have hu : 2 / α ≤ s ^ τ := large.trans (by exact_mod_cast Nat.le_self_pow hτ.ne' s)
  generalize (s : ℝ) ^ τ = u at *
  have u_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  have store : 2 ^ s / u ^ 3 * u ^ 2 ≤ α / 2 * 2 ^ s :=
    calc _ = 2 ^ s / u := by field_simp
      _ ≤ 2 ^ s / (2 / α) := div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      _ = _ := by field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The parties whose messages are short enough for `τ` flips. -/
def shortParties (π : PSM k n) (τ : ℕ) : Finset (Fin k) := {i | π.length i ≤ k * n / τ - 5 * logb 2 (k * n)}

theorem mem_shortParties {π : PSM k n} {i : Fin k} :
    i ∈ shortParties π τ ↔ π.length i ≤ k * n / τ - 5 * logb 2 (k * n) := by
  simp only [shortParties, mem_filter, mem_univ, true_and]

theorem length_nonneg (π : PSM k n) (i : Fin k) : 0 ≤ π.length i := Real.logb_two_natCast_nonneg _

/-- The short messages can be written with whole numbers of bits, of which there are few to choose from. -/
theorem exists_rounded_lengths (π : PSM k n) (s : ℕ) :
    ∃ ℓ : Fin k → Fin (s + 1), ∀ i, π.length i ≤ s → Nat.card (π.Msg i) ≤ 2 ^ (ℓ i : ℕ) ∧ ℓ i ≤ π.length i + 1 := by
  refine ⟨fun i => ⟨min ⌈π.length i⌉₊ s, by omega⟩, fun i short => ?_⟩
  simp only [min_eq_left (Nat.ceil_le.2 short)]
  refine ⟨?_, (Nat.ceil_lt_add_one (length_nonneg π i)).le⟩
  have := Real.le_rpow_of_logb_le one_lt_two (Nat.le_ceil (π.length i))
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

/-- **Lemma 11.3.** The `(|J| choose τ) n ^ τ` values around a centre are worth less than the centre costs. -/
theorem flips (worth : Worth ρ κ) (hα : 0 < α) (hτ : 0 < τ) :
    AlmostAll fun k n f => ∀ π : PSM k n, HasCommonEncoding π f ρ α →
      κ * ((#(shortParties π τ)).choose τ * n ^ τ) < k * n + 2 + n * ∑ i ∈ shortParties π τ, (π.length i + 1) := by
  refine .of_le (bound := fun s => (2 * (s + 1)) ^ s * 2 ^ (-(s ^ 2) : ℝ)) (by growth) ?_
  filter_upwards [eventually_room hτ hα, eventually_ge_atTop 2] with s room large k n hs
  have hk : k ≤ s := Nat.le_of_dvd (by omega) ⟨n, hs.symm⟩
  have log_ge : 1 ≤ logb 2 s := Real.one_le_logb one_lt_two (by exact_mod_cast large)
  -- Each choice of the set `J` and the lengths accounts for few functions.
  let Violation (J : Finset (Fin k)) (ℓ : Fin k → ℕ) :=
    (∀ i ∈ J, ℓ i ≤ s / τ - 4 * logb 2 s) ∧ centreBits n J ℓ + 2 ≤ κ * Fintype.card (Flip n τ J)
  have each (h : Finset (Fin k) × (Fin k → Fin (s + 1))) : fraction (fun f : Fn k n => Violation h.1 (h.2 ·) ∧
      ∃ π, HasCommonEncoding π f ρ α ∧ ∀ i ∈ h.1, Nat.card (π.Msg i) ≤ 2 ^ (h.2 i : ℕ)) ≤ 2 ^ (-(s ^ 2) : ℝ) := by
    by_cases violation : Violation h.1 (h.2 ·)
    · refine (fraction_mono fun f hf => hf.2).trans (fraction_with_lengths (K := s ^ τ) worth ?_ violation.2 ?_)
      · exact_mod_cast card_flip_le.trans_eq (congrArg (· ^ τ) hs)
      · rw [hs]; linarith [card_cell_le hτ (by omega) hk violation.1]
    · exact (Law.pr_eq_zero _ fun f hf => violation hf.1).trans_le (by positivity)
  have choices : Fintype.card (Finset (Fin k) × (Fin k → Fin (s + 1))) ≤ (2 * (s + 1)) ^ s :=
    le_of_eq_of_le (by simp [mul_pow]) (Nat.pow_le_pow_right (by omega) hk)
  refine (fraction_mono fun f fails => ?_).trans <| (Law.pr_exists_le_card_mul_const _ each).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast choices) (by positivity)
  -- A protocol that breaks the inequality gives such a choice.
  simp only [not_forall, not_lt] at fails
  obtain ⟨π, common, cheap⟩ := fails
  obtain ⟨ℓ, hℓ⟩ := exists_rounded_lengths π s
  have short (i) (hi : i ∈ shortParties π τ) : π.length i ≤ s / τ - 5 * logb 2 s := by
    rwa [mem_shortParties, ← Nat.cast_mul, hs] at hi
  have rounded (i) (hi : i ∈ shortParties π τ) := hℓ i <| by
    linarith [short i hi, div_le_self (Nat.cast_nonneg (α := ℝ) s) (Nat.one_le_cast.2 hτ)]
  refine ⟨(shortParties π τ, ℓ), ⟨fun i hi => ?_, ?_⟩, π, common, fun i hi => (rounded i hi).1⟩
  · exact (rounded i hi).2.trans (by linarith [short i hi])
  · simp only [card_flip, centreBits]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (rounded i hi).2) (Nat.cast_nonneg n)]

/-- The two parts of Lemma 11.3, for protocols. -/
theorem flips_of_private {γ : ℝ} (pos : 0 < γ) (le : γ ≤ 1) (hτ : 0 < τ) : AlmostAll fun k n f => ∀ π : PSM k n,
    (π.WeaklyPrivate f → ((#(shortParties π τ)).choose τ * n ^ τ : ℝ) <
      k * n + 2 + n * ∑ i ∈ shortParties π τ, (π.length i + 1)) ∧
    ∀ δ ε, 0 ≤ ε → γ = 1 - 2 * δ - ε → π.Correct f δ → π.Private f ε →
      γ ^ 2 / 18 * ((#(shortParties π τ)).choose τ * n ^ τ) <
        k * n + 2 + n * ∑ i ∈ shortParties π τ, (π.length i + 1) := by
  refine ((flips worth_exact one_half_pos hτ).and (flips (worth_noisy pos le) (div_pos pos four_pos) hτ)).mono ?_
  exact .of_forall fun _ _ _ _ _ ⟨weak, noisy⟩ π =>
    ⟨fun h => (one_mul _).symm.trans_lt (weak π (hasCommonEncoding_of_weaklyPrivate h)),
      fun _ _ hε hγ correct privacy => noisy π (hasCommonEncoding_of_errors hγ pos hε correct privacy)⟩

end CostOfPrivacy.ManyMessages

import TriangleKeys.Protocol.Indices

/-!
# Ideal transcripts (Lemma 8.5)

Unless two indices have the same value or the parties have no index in common, they keep the same index, and its place in
Alice's list is uniform. So the protocol is close to one in which Bob just points to a random place.
-/

noncomputable section
namespace TriangleKeys
open Filter Function

variable {ℓ : ℕ} {Tables : Type} [Finite Tables] [Nonempty Tables] (sum : Tables → Str ℓ → 𝕂 ℓ)

/-- An *ideal transcript* and its key: the instance, Alice's indices, the place `π` and the string `r` are independent. -/
def idealSession : Law (Transcript Tables ℓ × F2) :=
  ((unif (Instance Tables ℓ)).prod ((distinctIndices ℓ).prod (unif (Place ℓ × Str ℓ)))).map fun (I, indices, π, r) =>
    (((I, fun π => value sum I (indices π)), some (π, r)), r ⬝ᵥ indices π)

/-- A bound on the probability that the parties have no index in common, or that two indices have the same value. -/
def slack (ℓ : ℕ) : ℝ := Real.exp (-ℓ ^ 2) + 4 ^ ℓ / 2 ^ ℓ ^ 2

/-- Thanks to `u`, the `L` values are independent and uniform. Two of them coincide with probability at most `L² / |𝕂|`. -/
theorem pr_values_coincide : ((unif (Instance Tables ℓ)).pr fun I => ¬Injective (value sum I)) ≤ 4 ^ ℓ / 2 ^ ℓ ^ 2 := by
  have := Fintype.ofFinite (𝕂 ℓ)
  have pairs : (Fintype.card (Str ℓ) : ℝ) ^ 2 = 4 ^ ℓ := by norm_num [sq, ← mul_pow]
  have field : (2 : ℝ) ^ ℓ ^ 2 ≤ Fintype.card (𝕂 ℓ) := by exact_mod_cast 𝕂.le_card.trans_eq Nat.card_eq_fintype_card
  rw [pr_unif_prod]
  refine Law.ex_le_const _ fun T => ((pr_unif_comp (law_add_right (sum T)) _).trans_le pr_not_injective).trans ?_
  rw [pairs]
  gcongr

theorem pr_values_coincide_le_slack : ((unif (Instance Tables ℓ)).pr fun I => ¬Injective (value sum I)) ≤ slack ℓ :=
  le_add_of_nonneg_of_le (Real.exp_pos _).le (pr_values_coincide sum)

/-- If all the values differ, Bob all but certainly points to a uniform place, and has Alice's index at that place. -/
theorem close_bob {I : Instance Tables ℓ} {alice : Place ℓ → Str ℓ} (values : Injective (value sum I))
    (distinct : Injective alice) :
    Close (Real.exp (-ℓ ^ 2)) ((merkle sum).bob (I, fun π => value sum I (alice π)))
      ((unif (Place ℓ × Str ℓ)).map fun (π, r) => (some (π, r), r ⬝ᵥ alice π)) := by
  rw [← unif_prod_unif, ← map_commonPlace distinct]
  simp only [merkle, Law.prod, Law.bind_map, Law.bind_bind, Law.map_bind, Law.map_map, firstMatch_comp values]
  refine (Close.of_bad _ fun bob meet => ?_).mono (pr_not_meet_le distinct)
  have meet : Meet bob alice := not_not.1 meet
  simp only [firstMatch_eq, commonPlace, ite_eq_left meet, meet.places, Law.bind_const]

/-- The same, jointly with all that Alice draws. -/
private theorem close_runs (large : 4 ≤ ℓ) {Z : Type}
    (view : Instance Tables ℓ → (Place ℓ → Str ℓ) → Option (Place ℓ × Str ℓ) × F2 → Z) :
    Close (slack ℓ)
      ((unif (Instance Tables ℓ)).bind fun I => (distinctIndices ℓ).bind fun alice =>
        ((merkle sum).bob (I, fun π => value sum I (alice π))).map (view I alice))
      ((unif (Instance Tables ℓ)).bind fun I => (distinctIndices ℓ).bind fun alice =>
        (unif (Place ℓ × Str ℓ)).map fun (π, r) => view I alice (some (π, r), r ⬝ᵥ alice π)) := by
  refine (Close.bind_of_bad _ (Real.exp_pos _).le fun I values => .bind_support _ fun alice drawn => ?_).mono
    (add_le_add le_rfl (pr_values_coincide sum))
  exact (close_bob sum (not_not.1 values) (injective_of_mem_distinctIndices large drawn)).map (view I alice)

/-- **Lemma 8.5:** the transcript and the key are close to ideal ones. -/
theorem close_idealSession (large : 4 ≤ ℓ) : Close (slack ℓ) (merkle sum).session (idealSession sum) := by
  have close := close_runs sum large fun I alice (answer, key) => (((I, fun π => value sum I (alice π)), answer), key)
  simp only [Protocol.session, idealSession, merkle, Law.prod, Law.bind_map, Law.bind_bind, Law.map_bind, Law.map_map]
    at close ⊢
  exact close

/-- **Lemma 8.5:** the parties agree, since they always do in an ideal run. -/
theorem error_le_slack (large : 4 ≤ ℓ) : (merkle sum).error ≤ slack ℓ := by
  have close := close_runs sum large fun _ alice (answer, key) => ((merkle sum).aliceBit (alice, answer), key)
  exact (close.pr_le fun bits => bits.1 ≠ bits.2).trans_eq (by simp [merkle])

/-! ## The slack is negligible -/

theorem slack_le_pow (c : ℕ) : ∀ᶠ ℓ in atTop, slack ℓ ≤ 1 / (2 ^ ℓ) ^ c := by
  filter_upwards [eventually_ge_atTop (c + 3)] with ℓ large
  have missed : Real.exp (-ℓ ^ 2) ≤ 1 / 2 ^ ℓ ^ 2 := by
    rw [Real.exp_neg, ← one_div, ← Nat.cast_pow, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have count : (1 + 4 ^ ℓ) * (2 ^ ℓ) ^ c ≤ 2 ^ ℓ ^ 2 := calc
    _ ≤ (2 ^ 3) ^ ℓ * (2 ^ ℓ) ^ c :=
      Nat.mul_le_mul_right _ (Nat.one_add_le_iff.2 (Nat.pow_lt_pow_left (by omega) (by omega)))
    _ = 2 ^ ((c + 3) * ℓ) := by rw [← pow_mul, ← pow_mul, ← pow_add, add_mul, add_comm, mul_comm]
    _ ≤ 2 ^ ℓ ^ 2 := Nat.pow_le_pow_right two_pos (sq ℓ ▸ Nat.mul_le_mul_right ℓ large)
  refine (add_le_add missed le_rfl).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast count

theorem slack_le : ∀ᶠ ℓ in atTop, slack ℓ ≤ 1 / 2 ^ ℓ := by simpa only [pow_one] using slack_le_pow 1

theorem Large.tendsto_bits {ℓ : ℕ → ℕ} (large : Large fun n => 2 ^ ℓ n) : Tendsto ℓ atTop atTop :=
  tendsto_atTop.2 fun k => (tendsto_atTop.1 large.tendsto (2 ^ k)).mono fun _ => (Nat.pow_le_pow_iff_right one_lt_two).1

theorem negligible_slack {ℓ : ℕ → ℕ} (large : Large fun n => 2 ^ ℓ n) : Negligible fun n => slack (ℓ n) := by
  have bits : Tendsto (fun L => Nat.clog 2 L) atTop atTop := by growth
  have small : Negligible fun L => slack (Nat.clog 2 L) := Cryptography.negligible_def.2 fun c => by
    filter_upwards [bits.eventually (slack_le_pow c), eventually_gt_atTop 0] with L le pos
    refine (abs_of_nonneg (by unfold slack; positivity)).trans_le (le.trans ?_)
    gcongr
    exact_mod_cast Nat.le_pow_clog one_lt_two L
  simpa only [Nat.clog_pow 2 _ one_lt_two] using large.negligible small

end TriangleKeys

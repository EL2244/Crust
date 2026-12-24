import DecodingToLWE.SmallErrors.MoreLists

/-! # Choosing the sizes

For the dimension `n` and a modulus up to n ^ (1/2 - ε), take z = n ^ (ε / 16) and k = n / z³. Bertrand's postulate provides the
prime `d`. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Filter Real
local prefix:max "#" => Fintype.card
variable {ε : ℝ} {n J : ℕ}

/-! ## "A few" -/

/-- The number `z`. The exponent is the paper's θ. -/
def few (ε : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (ε / 16)⌋₊

theorem tendsto_few (pos : 0 < ε) : Tendsto (few ε) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)

private theorem sixteenth : ((n : ℝ) ^ (ε / 16)) ^ 16 = (n : ℝ) ^ ε := by
  simp [← rpow_mul_natCast n.cast_nonneg]

theorem few_pow_le : (few ε n : ℝ) ^ 16 ≤ (n : ℝ) ^ ε := by
  grw [few, Nat.floor_le (by positivity), sixteenth]

theorem le_few_pow (large : 2 ^ 16 ≤ few ε n) : (n : ℝ) ^ ε ≤ (few ε n : ℝ) ^ 17 := by
  have next : (few ε n + 1) ^ 16 ≤ few ε n ^ 17 := calc
    _ ≤ (few ε n * 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ few ε n ^ 16 * few ε n := by grw [mul_pow, large]
  grw [← sixteenth, Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 16))]
  exact_mod_cast next

/-- A power of `n` is at most a power of `z`. -/
theorem exists_le_few_pow (pos : 0 < ε) : ∃ e : ℕ, ∀ᶠ n : ℕ in atTop, n ≤ few ε n ^ e := by
  obtain ⟨e, he⟩ := exists_nat_ge (1 / ε)
  rw [div_le_iff₀ pos, mul_comm] at he
  refine ⟨17 * e, ?_⟩
  filter_upwards [(tendsto_few pos).eventually_ge_atTop (2 ^ 16), eventually_ge_atTop 1] with n large one
  have power := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) he
  rw [rpow_one, rpow_mul_natCast n.cast_nonneg] at power
  rw [pow_mul]
  exact_mod_cast power.trans (pow_le_pow_left₀ (rpow_nonneg n.cast_nonneg _) (le_few_pow large) e)

/-- Each ε in an exponent is worth sixteen factors `z`. -/
theorem mul_few_pow_le {x : ℕ} (i : ℕ) (pos : 0 < n) (small : x ≤ (n : ℝ) ^ (1 - ε * i)) : x * (few ε n ^ 16) ^ i ≤ n := by
  rify
  calc _ ≤ (n : ℝ) ^ (1 - ε * i) * ((n : ℝ) ^ ε) ^ i := by gcongr; exact few_pow_le
    _ = n := by rw [← rpow_mul_natCast n.cast_nonneg, ← rpow_add (Nat.cast_pos.2 pos), sub_add_cancel, rpow_one]

/-! ## The sizes -/

/-- The dimension `n` is large enough for the modulus `2 ^ J`. -/
structure Admissible (ε : ℝ) (n J : ℕ) : Prop where
  large : 100 ≤ few ε n
  J_pos : J ≠ 0
  J_le : J ≤ few ε n
  below_sqrt : (2 ^ J) ^ 2 * (few ε n ^ 16) ^ 2 ≤ n

theorem eventually_admissible (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ J ≠ 0, 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → Admissible ε n J := by
  obtain ⟨e, root⟩ := exists_le_few_pow pos
  filter_upwards [root, (tendsto_few pos).eventually (Large.pow_le_two_pow 1 e), (tendsto_few pos).eventually_ge_atTop 100,
    eventually_gt_atTop 0] with n root exponential large n_pos J J_pos small
  have square := pow_le_pow_left₀ (by positivity) small 2
  rw [← rpow_mul_natCast n.cast_nonneg, show (1 / 2 - ε) * (2 : ℕ) = 1 - ε * (2 : ℕ) by push_cast; ring] at square
  have below := mul_few_pow_le (x := (2 ^ J) ^ 2) (ε := ε) 2 n_pos (mod_cast square)
  have modulus : 2 ^ J ≤ n := (Nat.le_self_pow two_ne_zero _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans below)
  exact ⟨large, J_pos, (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega), below⟩

/-- The sizes for this dimension and modulus. -/
def Admissible.sizes (h : Admissible ε n J) : Sizes :=
  have pos : 0 < few ε n := by have := h.large; omega
  have prime := Nat.exists_prime_lt_and_le_two_mul (2 ^ J * few ε n ^ 5) (by positivity)
  { z := few ε n, k := n / few ε n ^ 3, Q := 2 ^ J, J, d := prime.choose
    z_large := h.large, power := rfl, J_pos := h.J_pos, J_le := h.J_le
    prime := prime.choose_spec.1, le_d := prime.choose_spec.2.1.le, d_le := prime.choose_spec.2.2
    below_sqrt := (Nat.le_div_iff_mul_le (Nat.pow_pos pos)).2 (le_of_eq_of_le (by ring) h.below_sqrt) }

theorem Admissible.dimension (h : Admissible ε n J) : h.sizes.k * h.sizes.z ^ 3 ≤ n := Nat.div_mul_le_self _ _

theorem Sizes.below_of_dimension (s : Sizes) {K : ℕ} (dimension : s.k * s.z ^ 3 ≤ n) (le : 2 * n * s.z ^ 2 + n ≤ K) : s.Below K :=
  s.below <| by
    linarith [s.equations_le, Nat.mul_le_mul_right (s.z ^ 2) dimension, Nat.mul_le_mul_left s.k (s.absorb 1 0 3)]

/-! ## The conclusion -/

/-- There is nothing to distinguish modulo 1. -/
theorem hard_modulo_one (𝒜 : Attackers) {ι κ : Type} [Finite ι] [Fintype κ] (P : Cryptography.NoisyEquations (ZMod (2 ^ 0)) ι κ)
    (S : ℕ) : 𝒜.DecisionHard P S (1 / S) :=
  have : Subsingleton (Matrix ι κ (ZMod (2 ^ 0)) × (ι → ZMod (2 ^ 0))) :=
    inferInstanceAs (Subsingleton ((ι → κ → Fin 1) × (ι → Fin 1)))
  ((Attackers.Indist.refl P.sample).congr rfl (Subsingleton.elim _ _)).mono le_rfl (by positivity)

/-- The sizes, and so the errors, depend only on ε, `n` and the modulus. An attacker of size `n ^ c` has a size that is a power
of `z`. -/
theorem choose_sizes {𝒜 : Attackers} (h : Asymptotically (Sizes.LWEIsHard 𝒜)) : SmallErrorsAreHard 𝒜 := fun ε pos => by
  refine ⟨fun n J => if admissible : Admissible ε n J then admissible.sizes.errors else pure 0, fun c => ?_⟩
  obtain ⟨e, root⟩ := exists_le_few_pow pos
  filter_upwards [eventually_admissible pos, root, (tendsto_few pos).eventually (h (e * c + e + 4)),
    (tendsto_few pos).eventually_ge_atTop (2 ^ 16), eventually_gt_atTop 0] with n admissible root hard large n_pos J small
  obtain rfl | J_pos := eq_or_ne J 0
  · refine ⟨fun i => ?_, fun _ _ _ _ _ _ _ => hard_modulo_one ..⟩
    rw [dite_eq_right fun h => h.J_pos rfl, pr_pure]
    split
    next zero => rw [Nat.le_zero.1 zero, pow_zero]
    next => positivity
  replace admissible := admissible J J_pos small
  rw [dite_eq_left admissible]
  refine ⟨fun i => (Sizes.errors_tail _ i).trans (pow_le_pow_left₀ (by positivity) ?_ i), fun m w l hm heavy light hl => ?_⟩
  · rw [rpow_neg n.cast_nonneg]
    exact inv_anti₀ (rpow_pos_of_pos (Nat.cast_pos.2 n_pos) ε) (le_few_pow large)
  have two : 2 ≤ few ε n := by omega
  have level : n ^ c ≤ few ε n ^ (e * c + e + 4) := by poly
  have sizes : 2 * n * few ε n ^ 2 + n ≤ few ε n ^ (e * c + e + 4) := by poly
  have weight : 2 * few ε n ≤ w := le_trans (b := few ε n ^ 16) (by poly) (by exact_mod_cast few_pow_le.trans heavy)
  have rows : l ≤ n / few ε n ^ 3 := (Nat.le_div_iff_mul_le (by positivity)).2 <|
    (Nat.mul_le_mul_left l (by rw [pow_one]; poly)).trans (mul_few_pow_le (ε := ε) 1 n_pos (by rwa [Nat.cast_one, mul_one]))
  exact Attackers.Indist.mono
    (hard admissible.sizes rfl (Sizes.below_of_dimension _ admissible.dimension sizes) n m w l (by omega) (hm.trans level)
      admissible.dimension weight light rows)
    level (one_div_nat_le (Nat.pow_pos n_pos) level)

end DecodingToLWE.Lines

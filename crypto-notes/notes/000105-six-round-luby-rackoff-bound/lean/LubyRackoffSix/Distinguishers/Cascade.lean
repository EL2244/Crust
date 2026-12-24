import LubyRackoffSix.Distinguishers.SixRounds
import LubyRackoffSix.Distinguishers.Composition

/-!
# Proof of Corollary 5.4

When two ciphers are composed, the fractions by which they fall short on a transcript multiply. For six rounds that fraction
has an extra term `θ`, which counts the agreements in one half of the blocks at the cut, and the work is to show that this term is
harmless. From twelve rounds on, the bound holds for every transcript.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function Cryptography

/-! ## The mean of a product of two densities -/

section
variable {Ω : Type} {U : Law Ω} {φ₁ φ₂ θ₀ θ₁ : Ω → ℝ} {η η' : ℝ}

/-- The case in which both densities have an extra term. -/
private theorem ex_mul_ge_of_both (mean₁ : U.ex φ₁ = 1) (mean₂ : U.ex φ₂ = 1) (small : η ≤ 1)
    (nonneg : ∀ y, 0 ≤ φ₁ y ∧ 0 ≤ φ₂ y ∧ 0 ≤ θ₀ y ∧ 0 ≤ θ₁ y)
    (h₁ : ∀ y ∈ U.support, 1 - η - θ₀ y ≤ φ₁ y) (h₂ : ∀ y ∈ U.support, 1 - η - θ₁ y ≤ φ₂ y) :
    1 - η ^ 2 - (U.ex fun y => φ₂ y * θ₀ y) - (U.ex fun y => φ₁ y * θ₁ y) ≤ U.ex fun y => φ₁ y * φ₂ y := by
  have pointwise (y) (hy : y ∈ U.support) : (1 - η) * (φ₁ y + φ₂ y) - (1 - η) ^ 2 - φ₂ y * θ₀ y - φ₁ y * θ₁ y ≤ φ₁ y * φ₂ y := by
    obtain ⟨p₁, p₂, t₀, t₁⟩ := nonneg y
    obtain c₁ | c₁ := le_total (1 - η) (φ₁ y)
    · linarith [mul_nonneg (sub_nonneg.2 c₁) (sub_nonneg.2 (h₂ y hy)), mul_nonneg p₂ t₀, mul_nonneg (sub_nonneg.2 small) t₁]
    obtain c₂ | c₂ := le_total (1 - η) (φ₂ y)
    · linarith [mul_nonneg (sub_nonneg.2 c₂) (sub_nonneg.2 (h₁ y hy)), mul_nonneg p₁ t₁, mul_nonneg (sub_nonneg.2 small) t₀]
    · linarith [mul_nonneg (sub_nonneg.2 c₁) (sub_nonneg.2 c₂), mul_nonneg p₁ t₁, mul_nonneg p₂ t₀]
  have mean := U.ex_mono_support pointwise
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_add, Law.ex_const, mean₁, mean₂] at mean
  linarith

/-- The case in which only the second has one. -/
private theorem ex_mul_ge_of_second (mean₁ : U.ex φ₁ = 1) (mean₂ : U.ex φ₂ = 1)
    (h₁ : ∀ y ∈ U.support, 1 - η' ≤ φ₁ y) (h₂ : ∀ y ∈ U.support, 1 - η - θ₁ y ≤ φ₂ y) :
    1 - η * η' - η' * U.ex θ₁ - ((U.ex fun y => φ₁ y * θ₁ y) - U.ex θ₁) ≤ U.ex fun y => φ₁ y * φ₂ y := by
  have pointwise (y) (hy : y ∈ U.support) :
      (1 - η) * φ₁ y + (1 - η') * (φ₂ y + θ₁ y) - (1 - η) * (1 - η') - φ₁ y * θ₁ y ≤ φ₁ y * φ₂ y := by
    linarith [mul_nonneg (sub_nonneg.2 (h₁ y hy)) (sub_nonneg.2 (h₂ y hy))]
  have mean := U.ex_mono_support pointwise
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_add, Law.ex_const, mean₁, mean₂] at mean
  linarith

end

/-! ## The induction -/

variable {G H ι : Type} [Group G] [Group H] [Fintype G] [Fintype H] [Fintype ι] {μ : Law (G × H ≃ G × H)} {k : ℕ}
  {x y : ι → G × H}

/-- Inequality (7.2): no transcript of `q ≤ N/24` queries falls short by more than the fraction `(97ρ²)^k`. -/
def NearlyUniform (μ : Law (G × H ≃ G × H)) (k : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], 24 * Fintype.card ι ≤ halfSize G H → ∀ x z : ι → G × H, Injective x → Injective z →
    1 - (97 * (Fintype.card ι / halfSize G H : ℝ) ^ 2) ^ k ≤ relativeProb μ x z

private theorem load_le {q : ℕ} (few : 24 * q ≤ halfSize G H) : (q / halfSize G H : ℝ) ≤ 1 / 24 :=
  (div_le_div_iff₀ (Nat.cast_pos.2 halfSize_pos) (by norm_num)).2 (by exact_mod_cast (by omega : q * 24 ≤ 1 * halfSize G H))

/-- Theorem 5.2 when `T ≤ 2n`. -/
private theorem six_ge_of_le (few : 24 * Fintype.card ι ≤ halfSize G H) (hx : Injective x) (hy : Injective y) {n : ℕ}
    (h : alikePairs x y ≤ 2 * n) :
    1 - 96.5 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 - 4 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 * (n / halfSize G H) ≤
      relativeProb (Ψ₆ G H) x y := by
  refine le_trans (sub_le_sub_left ?_ _) (relativeProb_six_ge few hx hy)
  generalize (Fintype.card ι / halfSize G H : ℝ) = ρ
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) (by positivity)).trans_eq (by push_cast; ring)

private theorem div_le_sq {m q : ℝ} {N : ℕ} (h : m ≤ q ^ 2 / N) : m / N ≤ (q / N) ^ 2 :=
  (div_le_div_of_nonneg_right h N.cast_nonneg).trans_eq (by ring)

/-- **The case `k = 2`.** -/
theorem nearlyUniform_twelve : NearlyUniform (Ψ₆ G H ≫ Ψ₆ G H) 2 := by
  intro ι _ few x z hx hz
  have sparse := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (load_le few) 2
  have extra (n : ℕ) : 0 ≤ 4 * (Fintype.card ι / halfSize G H : ℝ) ^ 2 * (n / halfSize G H) :=
    mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) (by positivity)
  have product := ex_mul_ge_of_both (ex_relativeProb_from (Ψ₆ G H) hx) (ex_relativeProb_to (Ψ₆ G H) hz)
    (η := 96.5 * (Fintype.card ι / halfSize G H) ^ 2) (by linarith)
    (fun y => ⟨relativeProb_nonneg _ _ _, relativeProb_nonneg _ _ _, extra (agreements fun i => (y i).1),
      extra (agreements fun i => (y i).2)⟩)
    (fun y hy => six_ge_of_le few hx (injective_of_mem_distinctBlocks hx hy) (alikePairs_le_outputs x y))
    fun y hy => six_ge_of_le few (injective_of_mem_distinctBlocks hx hy) hz (alikePairs_le_inputs y z)
  rw [← relativeProb_andThen _ _ hx, ex_images_eq _ hx, ex_preimages_eq _ hz] at product
  simp only [Law.ex_const_mul, Law.ex_div_const] at product
  have after := div_le_sq (ex_agreements_after hx)
  have before := div_le_sq (ex_agreements_before hz)
  generalize (Fintype.card ι / halfSize G H : ℝ) = ρ at *
  linarith [mul_le_mul_of_nonneg_left after (sq_nonneg ρ), mul_le_mul_of_nonneg_left before (sq_nonneg ρ), sq_nonneg (ρ ^ 2)]

/-- Inequality (7.2) for two queries shows that two images agree in their second half hardly more often than uniform ones. -/
theorem NearlyUniform.pr_agree_le (h : NearlyUniform μ k) (few : 48 ≤ halfSize G H) {b b' : G × H} (ne : b ≠ b') :
    (μ.pr fun π => (π b).2 = (π b').2) ≤
      ((unif (G × H ≃ G × H)).pr fun π => (π b).2 = (π b').2) + (97 * (2 / halfSize G H : ℝ) ^ 2) ^ k := by
  have two : Injective fun c : Bool => if c then b else b' := Bool.injective_iff.2 ne.symm
  exact pr_images_le two (by positivity) (fun y hy => by simpa using h Bool few _ y two hy) fun y => (y true).2 = (y false).2

theorem NearlyUniform.ex_agreements_le (h : NearlyUniform μ (k + 1)) (few : 24 * Fintype.card ι ≤ halfSize G H)
    (hx : Injective x) :
    (μ.ex fun π => agreements fun i => (π (x i)).2) ≤ ((distinctBlocks (G × H) ι).ex fun y => agreements fun i => (y i).2) +
      2 * Fintype.card ι * (97 * (Fintype.card ι / halfSize G H : ℝ) ^ 2) ^ (k + 1) := by
  set η' := (97 * (Fintype.card ι / halfSize G H : ℝ) ^ 2) ^ (k + 1)
  have η'_nonneg : 0 ≤ η' := pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) _
  have share_nonneg : (0 : ℝ) ≤ 2 / Fintype.card ι := div_nonneg zero_le_two (Nat.cast_nonneg _)
  have pair (i j : ι) : (μ.pr fun π => i ≠ j ∧ (π (x i)).2 = (π (x j)).2) ≤
      ((unif (G × H ≃ G × H)).pr fun π => i ≠ j ∧ (π (x i)).2 = (π (x j)).2) + 2 / Fintype.card ι * η' := by
    obtain rfl | ne := eq_or_ne i j
    · simpa using mul_nonneg share_nonneg η'_nonneg
    have two : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, j, ne⟩
    have two' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
    simp only [ne_eq, ne, not_false_eq_true, true_and]
    refine (h.pr_agree_le (by omega) (hx.ne ne)).trans (add_le_add le_rfl ?_)
    calc (97 * (2 / halfSize G H : ℝ) ^ 2) ^ (k + 1) = (2 / Fintype.card ι : ℝ) ^ (2 * (k + 1)) * η' := by
          rw [pow_mul, ← mul_pow, mul_left_comm, ← mul_pow, div_mul_div_cancel₀ (by linarith)]
      _ ≤ 2 / Fintype.card ι * η' := mul_le_mul_of_nonneg_right
          (pow_le_of_le_one share_nonneg (div_le_one_of_le₀ two' (Nat.cast_nonneg _)) (by omega)) η'_nonneg
  simp only [ex_distinctBlocks hx, agreements_eq_sum, Law.ex_sum, ex_ind]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_right_inj]
  obtain zero | pos := eq_or_ne (Fintype.card ι : ℝ) 0
  · rw [zero]; ring
  · field_simp

/-- **The case `k ≥ 3`.** Six more rounds gain another factor `97ρ²`. -/
theorem NearlyUniform.six_more (h : NearlyUniform μ (k + 1)) : NearlyUniform (μ ≫ Ψ₆ G H) (k + 2) := by
  intro ι _ few x z hx hz
  have product := ex_mul_ge_of_second (ex_relativeProb_from μ hx) (ex_relativeProb_to (Ψ₆ G H) hz)
    (fun y hy => h ι few x y hx (injective_of_mem_distinctBlocks hx hy))
    fun y hy => six_ge_of_le few (injective_of_mem_distinctBlocks hx hy) hz (alikePairs_le_inputs y z)
  rw [← relativeProb_andThen _ _ hx, ex_images_eq _ hx] at product
  simp only [Law.ex_const_mul, Law.ex_div_const] at product
  have uniform := div_le_sq (ex_agreements_distinctBlocks hx)
  have close := div_le_div_of_nonneg_right (h.ex_agreements_le few hx) (halfSize G H).cast_nonneg
  have sparse := load_le few
  have ρ_nonneg : (0 : ℝ) ≤ Fintype.card ι / halfSize G H := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [add_div, mul_div_right_comm, mul_div_assoc] at close
  rw [pow_succ _ (k + 1)]
  generalize (Fintype.card ι / halfSize G H : ℝ) = ρ at *
  have weight : 0 ≤ ρ ^ 2 * (97 * ρ ^ 2) ^ (k + 1) := by positivity
  generalize (97 * ρ ^ 2) ^ (k + 1) = η' at *
  linarith [mul_le_mul_of_nonneg_left (uniform.trans (pow_le_pow_left₀ ρ_nonneg sparse 2)) weight,
    mul_le_mul_of_nonneg_left close (sq_nonneg ρ), mul_le_mul_of_nonneg_left sparse weight]

/-- **Inequality (7.2).** -/
theorem nearlyUniform_cascade : ∀ k, NearlyUniform (cascade (Ψ₆ G H) (k + 2)) (k + 2)
  | 0 => nearlyUniform_twelve
  | k + 1 => (nearlyUniform_cascade k).six_more

/-- A bound for every transcript is a bound on the advantage. -/
theorem NearlyUniform.queryIndist (h : NearlyUniform μ k) {q : ℕ} (few : 24 * q ≤ halfSize G H) :
    QueryIndist q ((100 * q ^ 2 / halfSize G H ^ 2) ^ k) (twoWayOracle μ) (idealPermutation (G × H)) := by
  classical
  refine .of_agrees (by positivity) fun τ short O hO agrees => ?_
  have attainable : Possible (idealPermutation (G × H)) τ := ⟨O, hO, agrees⟩
  have known := (card_known_le_length τ).trans short
  obtain ⟨inputs, outputs⟩ := injective_of_attainable attainable
  rw [pr_agrees_twoWayOracle μ attainable]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (h _ (by omega) _ _ inputs outputs)) (Law.pr_nonneg _ _)
  generalize Fintype.card (knownPairs τ) = q' at *
  rw [mul_div_assoc, ← div_pow]
  gcongr
  norm_num

/-- **Corollary 5.4.** -/
theorem multiples_of_six_rounds : MultiplesOfSixRounds := by
  intro G H _ _ _ _ q k few
  match k with
  | 0 => exact .of_one_le (pow_zero _).ge
  | 1 => rw [pow_one]; exact six_rounds G H q few
  | k + 2 => exact (nearlyUniform_cascade k).queryIndist few

end LubyRackoffSix

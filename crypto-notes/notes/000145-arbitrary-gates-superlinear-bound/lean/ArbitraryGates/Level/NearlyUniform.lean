import ArbitraryGates.Sums.FewExceptions
import ArbitraryGates.Background.Characters
import ArbitraryGates.Moves.Tools

/-! # Pseudorandom values, with a few true exceptions

Three times we would like a uniform value at every position: for the hashes, for the third share of the words, and for
the middle move. We can only afford values that come from short seeds, with `h` exceptions. By Lemma 8.5 this is enough
to fool every character up to an error that is exponentially small in `h`. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {ι Seed Ω : Type} [Fintype ι] [DecidableEq ι] [Strings Seed] [Strings Ω] [Fintype Ω] {h y E : ℕ}
  {generator : Seed → Ω}

/-- The weight of the values `Δ`. Choose the exceptions with the weights μₕ, and then uniform seeds and uniform
exceptional values. -/
def pseudorandom (h : ℕ) (generator : Seed → Ω) (Δ : ι → Ω) : ℝ :=
  ∑ J, exceptionWeight h J * (unif (ι → Seed × Ω)).ex fun coins => 𝟙[Δ = fun i => pick generator (J i, coins i)]

theorem sum_pseudorandom_mul (f : (ι → Ω) → ℝ) : ∑ Δ, pseudorandom h generator Δ * f Δ =
    ∑ J, exceptionWeight h J * (unif (ι → Seed × Ω)).ex fun coins => f fun i => pick generator (J i, coins i) := by
  simp only [pseudorandom, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun J _ => ?_)
  simp only [mul_assoc, ← mul_sum, ← Law.ex_mul_const, ← Law.ex_sum, sum_ind_eq]

/-- Only the choice of the exceptions has negative weights. -/
theorem sum_abs_pseudorandom : ∑ Δ : ι → Ω, |pseudorandom h generator Δ| ≤ 2 ^ (2 * Fintype.card ι) := by
  have exceptions : NormLE (fun (_ : Unit) (J : ι → Bool) => exceptionWeight h J) _ :=
    .of_sum fun _ => sum_abs_exceptionWeight
  have values (J : ι → Bool) := normLE_function fun (coins : ι → Seed × Ω) i => pick generator (J i, coins i)
  exact (exceptions.bind (fun _ => .average (unif _) values) zero_le_one () univ).trans (mul_one _).le

/-- Permuting the positions does not change the weights. -/
theorem pseudorandom_symmetric {π : ι → ι} (bijective : Bijective π) (f : (ι → Ω) → ℝ) :
    ∑ Δ, pseudorandom h generator Δ * f (Δ ∘ π) = ∑ Δ, pseudorandom h generator Δ * f Δ := by
  rw [sum_pseudorandom_mul, sum_pseudorandom_mul]
  refine Fintype.sum_bijective _ bijective.comp_right _ _ fun J => congrArg₂ _ ?_ ?_
  · exact (exceptionWeight_perm (.ofBijective π bijective) J).symm
  · exact ex_unif_comp (law_bijective bijective.comp_right) fun coins : ι → Seed × Ω =>
      f fun i => pick generator (J (π i), coins i)

/-- A program can draw such values. What follows has to work only when there are few exceptions. -/
theorem Runs.pseudorandom [Fintype Seed] {O : Oracle} {α β : Type} [Strings α] [Strings β] {c : ℕ}
    {H : α × (ι → Bool × Seed × Ω) → β → ℝ} (rest : Runs O 1 H c) (h : ℕ) (generator : Seed → Ω)
    (F : α → (ι → Ω) → β → ℝ)
    (value : ∀ x choice z, flagged choice ≤ h → H (x, choice) z = F x (fun i => pick generator (choice i)) z) :
    Runs O 1 (fun x z => ∑ Δ, pseudorandom h generator Δ * F x Δ z)
      (Fintype.card ι * (8 * (len Seed + len Ω) + 2 * O.guessPrice + 20) + 10 + c) := by
  have exceptions : Runs O 1 (fun (_ : α) (J : ι → Bool) => exceptionWeight h J) _ :=
    Runs.step (isSignedSum_exceptionWeight.comp (Circ.snd Circ.id)) (.of_sum fun _ => sum_abs_exceptionWeight)
  have withCoins := rest.pre (s := 0) fun p : (α × (ι → Bool)) × (ι → Seed × Ω) => (p.1.1, fun i => (p.1.2 i, p.2 i))
  refine (exceptions.bind withCoins.average).finish (fun x z => ?_) (by lengths; linarith)
  refine (sum_pseudorandom_mul _).trans (sum_congr rfl fun J _ => ?_)
  rcases Nat.lt_or_ge h (size J) with many | few
  · simp only [exceptionWeight_eq_zero many, zero_mul]
  · exact congrArg _ (Law.ex_congr _ fun coins => (value x (fun i => (J i, coins i)) z few).symm)

variable [AddCommGroup Ω] [LinearBits Ω]

/-- Weights of moderate norm that fool every character and treat all positions alike. -/
structure NearlyUniform (E : ℕ) (weight : (ι → Ω) → ℝ) : Prop where
  norm : ∑ Δ, |weight Δ| ≤ 2 ^ (2 * Fintype.card ι)
  fools : Fools weight (1 / 2 ^ E)
  symmetric : ∀ π : ι → ι, Bijective π → ∀ f : (ι → Ω) → ℝ, ∑ Δ, weight Δ * f (Δ ∘ π) = ∑ Δ, weight Δ * f Δ

/-- The norm of a program that draws such values and goes on with norm 1. -/
theorem NearlyUniform.normLE {α β : Type} {weight : (ι → Ω) → ℝ} (h : NearlyUniform E weight) {F : (ι → Ω) → α → β → ℝ}
    (norm : ∀ Δ, NormLE (F Δ) 1) : NormLE (fun x z => ∑ Δ, weight Δ * F Δ x z) (2 ^ (2 * Fintype.card ι)) :=
  (NormLE.sum fun Δ _ => (norm Δ).smul (w := fun _ _ => weight Δ) (fun _ _ => le_rfl) (abs_nonneg _)).mono
    (by simpa only [mul_one] using h.norm)

/-- Once the exceptions are fixed, the positions are independent, and the values at the exceptions are uniform. -/
theorem ex_character_pick (ξ : ι → Ω) (J : ι → Bool) :
    (unif (ι → Seed × Ω)).ex (fun coins => character ξ fun i => pick generator (J i, coins i)) =
      ∏ i, if J i then 𝟙[ξ i = 0] else (unif Seed).ex fun seed => character (ξ i) (generator seed) := by
  simp only [character_pi]
  rw [ex_unif_prod (Ω := fun _ => Seed × Ω) fun i coin => character (ξ i) (pick generator (J i, coin))]
  exact prod_congr rfl fun i _ => by cases J i <;> simp [pick, ex_unif_pair, ex_character]

/-- Each exception gains `y` bits of accuracy. -/
theorem SmallBias.nearlyUniform (bias : SmallBias generator (1 / 2 ^ y)) (enough : E + Fintype.card ι ≤ y * h) :
    NearlyUniform E (pseudorandom (ι := ι) h generator) where
  norm := sum_abs_pseudorandom
  symmetric _ := pseudorandom_symmetric
  fools ξ := by
    have bounded (i) : |(unif Seed).ex fun seed => character (ξ i) (generator seed)| ≤ 1 :=
      Law.abs_ex_le_const _ (by simp)
    have close (i) := (abs_sub_comm _ _).trans_le (bias.close (by positivity) (ξ i))
    rw [sum_pseudorandom_mul, ind_congr (funext_iff (f := ξ)), ← prod_ind]
    simp only [ex_character_pick]
    refine (few_exceptions bounded close (by positivity) (half_pow_le_one y)).trans ?_
    rw [div_pow, one_pow, ← pow_mul, ← two_pow_mul_half_pow (Fintype.card ι) E]
    exact mul_le_mul_of_nonneg_left (half_pow_le enough) (by positivity)

end ArbitraryGates

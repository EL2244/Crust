import TestableCodes.Construction.Constants
import TestableCodes.Heavy
import TestableCodes.Light
import TestableCodes.Test.WindowHash

/-!
# The hash counts errors (Theorem 7.1)

Up to `D = 100 d` errors usually land in different buckets, and turn these buckets odd. The other case is a word that no
`D` errors explain. Then some window is heavy, because light windows fit together (`Light.lean`). So most windows of its
type are heavy (`Heavy.lean`), and in each of them the hash often has more than `D` odd buckets.

The hash is defined in `Test/WindowHash.lean`. The other files of that folder derive the tests of Theorems 1.1 and 7.2.
-/

namespace TestableCodes
open Finset Matrix

/-! ## The constants are small enough -/

namespace Admissible
variable {D K r e : ℕ} {γ δ : ℝ} (constants : Admissible D γ K r δ e)
include constants

private theorem δ_nonneg : 0 ≤ δ := le_trans (by positivity) constants.collisions

/-- There is room for a loss of `5 δ` for each pair of `D` errors, and for one more such loss. -/
private theorem losses_le : D ^ 2 * (5 * δ) + 5 * δ ≤ min γ 1 / 300 := by
  have large : (100 : ℝ) ≤ D := by exact_mod_cast constants.D_large
  have square : δ ≤ D ^ 2 * δ := le_mul_of_one_le_left constants.δ_nonneg (one_le_pow₀ (by linarith))
  have cube : 100 * (D ^ 2 * δ) ≤ D * (D ^ 2 * δ) := mul_le_mul_of_nonneg_right large (constants.δ_nonneg.trans square)
  linarith [constants.δ_small, constants.δ_nonneg]

private theorem loss_le : 5 * δ ≤ min γ 1 / 300 :=
  le_trans (le_add_of_nonneg_left (by have := constants.δ_nonneg; positivity)) constants.losses_le

private theorem γ_nonneg : 0 ≤ γ := by linarith [constants.loss_le, constants.δ_nonneg, min_le_left γ 1]

end Admissible

namespace Labels
variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n K D d : ℕ} [NeZero ν] {γ δ : ℝ} {Λ : LocalCodes F r δ}
  (Z : Labels Λ ν n) {w : Word n}

section
variable (constants : Admissible D γ K r δ (bits F))
include constants

/-! ## Conditioning on surjectivity -/

theorem rarely_not_surjective : ((law (Z.windowHash K)).pr fun φ => ¬Function.Surjective (φ *ᵥ ·)) ≤ 5 * δ := by
  have small : (2 : ℝ) ^ K / 2 ^ bits F ≤ 1 / 2 ^ K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← two_mul]
    exact pow_le_pow_right₀ one_le_two constants.two_mul_le
  linarith [Z.pr_not_surjective_le (K := K), constants.collisions]

theorem pr_surjective_pos : 0 < (law (Z.windowHash K)).pr fun φ => Function.Surjective (φ *ᵥ ·) := by
  have rare := Z.rarely_not_surjective constants
  rw [Law.pr_not] at rare
  linarith [Λ.δ_le]

/-- The conditioning changes every probability by at most `5 δ`. -/
theorem close_randomHash : Close (5 * δ) (law (Z.windowHash K)) (Z.randomHash K) :=
  (close_cond _ _).mono (Z.rarely_not_surjective constants)

theorem bucket_mem_of_mem_support {φ : Hash K n} (hφ : φ ∈ (Z.randomHash K).support) (y : Fin K → F₂) :
    bucket φ y ∈ Z.checks K := by
  obtain ⟨seed, rfl⟩ := mem_support_law.1 ((Law.mem_support_cond (Z.pr_surjective_pos constants)).1 hφ).1
  exact Z.bucket_mem_checks seed y

/-! ## A few errors -/

/-- **A few positions usually land in different buckets.** -/
theorem pr_injOn {S : Set (Position n)} (few : S.ncard ≤ D) :
    1 - γ ≤ (Z.randomHash K).pr fun φ => S.InjOn (φ *ᵥ ·) := by
  have pair (z z' : Position n) (ne : z ≠ z') : ((law (Z.windowHash K)).pr fun φ => φ *ᵥ z = φ *ᵥ z') ≤ 5 * δ := by
    linarith [Z.pr_collision_le (K := K) ne, constants.collisions]
  rw [sub_le_comm, ← Law.pr_not]
  calc ((Z.randomHash K).pr fun φ => ¬S.InjOn (φ *ᵥ ·))
    _ ≤ ((law (Z.windowHash K)).pr fun φ => ¬S.InjOn (φ *ᵥ ·)) + 5 * δ := (Z.close_randomHash constants).symm.pr_le _
    _ ≤ D ^ 2 * (5 * δ) + 5 * δ :=
      add_le_add (pr_not_injOn_le (by linarith [Λ.δ_pos]) few fun z _ z' _ => pair z z') le_rfl
    _ ≤ γ := by linarith [constants.losses_le, constants.γ_nonneg, min_le_left γ 1]

/-- If at most `D` errors explain a word, then they turn one bucket odd each, unless two of them collide. -/
theorem le_ex_oddBuckets_of_near (near : weight (Z.checks K) w ≤ D) :
    (1 - γ) * weight (Z.checks K) w ≤ (Z.randomHash K).ex fun φ => oddBuckets φ w := by
  obtain ⟨x, few, explains⟩ := weight_le_iff.1 near
  have counts (φ) (hφ : φ ∈ (Z.randomHash K).support) (apart : (Function.support x).InjOn (φ *ᵥ ·)) :
      weight (Z.checks K) w ≤ oddBuckets φ w :=
    calc weight (Z.checks K) w
      _ ≤ hammingNorm x := weight_le_iff.2 ⟨x, le_rfl, explains⟩
      _ ≤ oddBuckets φ x := by rwa [oddBuckets_eq, le_hammingNorm_push_iff]
      _ = oddBuckets φ w := by simp only [oddBuckets, fun y => explains _ (Z.bucket_mem_of_mem_support constants hφ y)]
  have often : 1 - γ ≤ (Z.randomHash K).pr fun φ => weight (Z.checks K) w ≤ oddBuckets φ w :=
    (Z.pr_injOn constants ((ncard_support x).trans_le few)).trans (Law.pr_mono_support _ counts)
  exact mul_le_ex often (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) fun _ => Nat.cast_le.2

/-! ## Many errors -/

/-- **Many errors cannot pose as a few.** If no `D` errors explain a word, then it often has more than `D` odd
buckets. -/
theorem pr_many_oddBuckets (far : D < weight (Z.checks K) w) :
    1 / 75 ≤ (law (Z.windowHash K)).pr fun φ => D < oddBuckets φ w := by
  let Heavy (t g) := D < weight (Z.localChecks K (window t g)) w
  let success (t g) := (unif (Fin K → Z.forms (window t g))).pr (D < numOdd · w)
  -- Proposition 6.1: some window is heavy.
  obtain ⟨t, g, heavy⟩ : ∃ t g, Heavy t g := by
    by_contra! light
    exact far.not_ge <| Z.weight_le_of_light constants.prime constants.factorial_le
      (le_trans (by omega) constants.D_large) ((four_mul_le_leastDegree D).trans constants.K_large)
      (by linarith [constants.δ_small, min_le_right γ 1]) fun t g => not_lt.1 (light t g)
  -- Lemma 5.4: so are most windows of its type.
  have most : 4 / 5 ≤ (unif (G F ν)).pr (Heavy t) := by
    simp only [Heavy, ← not_le, Law.pr_not]
    linarith [Z.few_light_windows constants.K_large constants.r_large heavy, Λ.δ_le]
  -- Lemma 5.1: in each of them, the hash has more than D odd buckets with probability at least 1 / 4.
  have this_type : 4 / 5 * (1 / 4) ≤ (unif (G F ν)).ex (success t) :=
    mul_le_ex most (by norm_num) (fun _ => Law.pr_nonneg ..) fun _ => pr_many_odd constants.K_large
  -- The type is one of 15.
  have type : (1 / 15 : ℝ) ≤ (unif WindowType).pr (· = t) := by simp [pr_unif_eq, WindowType.card_eq]
  calc (1 / 75 : ℝ)
    _ = 1 / 15 * (4 / 5 * (1 / 4)) := by norm_num
    _ ≤ (unif WindowType).ex fun t => (unif (G F ν)).ex (success t) :=
      mul_le_ex type (by norm_num) (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) fun _ same => same ▸ this_type
    _ = (law (Z.windowHash K)).pr fun φ => D < oddBuckets φ w := by
      simp only [pr_windowHash, oddBuckets_eq]
      rfl

/-- So it has at least `D / 100` odd buckets on average, even after the conditioning. -/
theorem le_ex_oddBuckets_of_far (far : D < weight (Z.checks K) w) :
    1 / 100 * (D : ℝ) ≤ (Z.randomHash K).ex fun φ => oddBuckets φ w := by
  have conditioned := (Z.pr_many_oddBuckets constants far).trans ((Z.close_randomHash constants).pr_le _)
  have often : 1 / 100 ≤ (Z.randomHash K).pr fun φ => D < oddBuckets φ w := by
    linarith [constants.loss_le, min_le_right γ 1]
  exact mul_le_ex often D.cast_nonneg (fun _ => Nat.cast_nonneg _) fun _ many => Nat.cast_le.2 many.le

end

/-! ## The theorem -/

/-- **Theorem 7.1.** The hash through a random window counts errors. -/
theorem countsErrors (constants : Admissible (100 * d) γ K r δ (bits F)) :
    CountsErrors (Z.checks K) (Z.randomHash K) d γ where
  invariant := Z.translationInvariant_checks
  surjective _ hφ := ((Law.mem_support_cond (Z.pr_surjective_pos constants)).1 hφ).2
  bucket_mem _ := Z.bucket_mem_of_mem_support constants
  separates S few := Z.pr_injOn constants (by simpa using few)
  many_odd w := by
    change (1 - γ) * (min (weight (Z.checks K) w) d : ℕ) ≤ _
    obtain vacuous | nonneg := le_total (1 - γ) 0
    · exact (mul_nonpos_of_nonpos_of_nonneg vacuous (Nat.cast_nonneg _)).trans
        (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)
    obtain near | far := le_or_gt (weight (Z.checks K) w) (100 * d)
    · calc _ ≤ (1 - γ) * weight (Z.checks K) w := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_left ..)) nonneg
        _ ≤ _ := Z.le_ex_oddBuckets_of_near constants near
    · calc _ ≤ (1 - γ) * d := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_right ..)) nonneg
        _ ≤ 1 / 100 * ((100 * d : ℕ) : ℝ) := by push_cast; linarith [mul_nonneg constants.γ_nonneg d.cast_nonneg]
        _ ≤ _ := Z.le_ex_oddBuckets_of_far constants far

end Labels

end TestableCodes

import Superlinear.Oracles.Runs
import Superlinear.Oracles.Correction
import Superlinear.Levels.SmallBias

/-! # Short seeds in place of uniform masks (Lemma 18.1)

We would like to average over a uniform mask for each of `m` items. (Section 18 says "shift" for mask.) But a mask is
as long as a word and has to follow its item, so we can only afford masks that come from short seeds. Write the uniform
law `U` as `G + (U - G)`, where `G` is the law of a generator of small bias. Expand the product over the items, and keep
the terms in which at most `t` items have the correction `U - G`.

The result is a signed measure. In each of its terms all but `t` masks have seeds, and it differs from the uniform law
on every parity by an amount that is exponentially small in `t`.

Throughout, `ι` is the set of items and `Ω` the set of masks. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι Seed Ω : Type} [Fintype ι] [DecidableEq ι] [Strings Seed] [Fintype Seed] [Strings Ω] [Fintype Ω]
  {G : Seed → Ω} {t : ℕ} {δ : ℝ}

/-- The mass of the mask `y` of one item: under `U - G` if the item is corrected, and under `G` if it is not. -/
def itemMass (G : Seed → Ω) (corrected : Bool) (y : Ω) : ℝ :=
  if corrected then (unif Ω).mass y - (law G).mass y else (law G).mass y

/-- The paper's signed measure 𝓜ₜ, at the array of masks `Δ`. The sum is over the sets `I` of at most `t` corrected
items. -/
def nearlyUniform (t : ℕ) (G : Seed → Ω) (Δ : ι → Ω) : ℝ :=
  ∑ I : ι → Bool, 𝟙[#{i | I i} ≤ t] * ∏ i, itemMass G (I i) (Δ i)

/-- The measure treats all items alike. -/
theorem sum_nearlyUniform_comp {π : ι → ι} (bijective : Function.Bijective π) (f : (ι → Ω) → ℝ) :
    ∑ Δ : ι → Ω, nearlyUniform t G Δ * f (fun i => Δ (π i)) = ∑ Δ, nearlyUniform t G Δ * f Δ := by
  have sameSize (I : ι → Bool) : #{i | I i} = #{i | I (π i)} := (card_bijective π bijective (by simp)).symm
  have invariant (Δ : ι → Ω) : nearlyUniform t G Δ = nearlyUniform t G (Δ ∘ π) := by
    refine Fintype.sum_bijective (fun I => I ∘ π) bijective.comp_right _ _ fun I => ?_
    rw [sameSize, ← bijective.prod_comp]
    rfl
  exact Fintype.sum_bijective (fun Δ => Δ ∘ π) bijective.comp_right _ _ fun Δ => congrArg (· * _) (invariant Δ)

/-! ## The measure is almost uniform -/

/-- The integral of a product over the items factors in each term. -/
theorem sum_nearlyUniform_mul_prod (f : ι → Ω → ℝ) : ∑ Δ : ι → Ω, nearlyUniform t G Δ * ∏ i, f i (Δ i) =
    ∑ I : ι → Bool, 𝟙[#{i | I i} ≤ t] * ∏ i, ∑ y, itemMass G (I i) y * f i y := by
  simp only [nearlyUniform, sum_mul, mul_assoc, ← prod_mul_distrib]
  refine sum_comm.trans (sum_congr rfl fun I _ => ?_)
  rw [← mul_sum, ← Fintype.prod_sum fun i y => itemMass G (I i) y * f i y]

/-- Every parity `ξ` has almost the same mean as under the uniform law. Each of the terms that were left out has more
than `t` corrections, and each correction contributes a factor of at most the bias `δ`. -/
theorem nearlyUniform_fools (bias : SmallBias G δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (ξ : ι → Ω) :
    |∑ Δ, nearlyUniform t G Δ * character ξ Δ - (unif (ι → Ω)).ex (character ξ)| ≤ 2 ^ Fintype.card ι * δ ^ t := by
  let factor (i : ι) (corrected : Bool) : ℝ := ∑ y, itemMass G corrected y * character (ξ i) y
  have plain (i : ι) : factor i false = (law G).ex (character (ξ i)) := (Law.ex_eq_sum_mass _ _).symm
  have corrected (i : ι) : factor i true = (unif Ω).ex (character (ξ i)) - (law G).ex (character (ξ i)) := by
    simp only [factor, itemMass, ite_true, Law.ex_eq_sum_mass, sub_mul, sum_sub_distrib]
  have allTerms : (unif (ι → Ω)).ex (character ξ) = ∑ I : ι → Bool, ∏ i, factor i (I i) := by
    rw [← Fintype.prod_sum factor, funext (character_pi ξ), ex_unif_prod (Ω := fun _ : ι => Ω) fun i => character (ξ i)]
    simp only [Fintype.sum_bool, plain, corrected, sub_add_cancel]
  have keptTerms :
      ∑ Δ, nearlyUniform t G Δ * character ξ Δ = ∑ I : ι → Bool, 𝟙[#{i | I i} ≤ t] * ∏ i, factor i (I i) := by
    simpa only [character_pi] using sum_nearlyUniform_mul_prod (t := t) (G := G) fun i => character (ξ i)
  have leftOut (I : ι → Bool) (many : t < #{i | I i}) : |∏ i, factor i (I i)| ≤ δ ^ t := by
    have each (i : ι) : |factor i (I i)| ≤ if I i then δ else 1 := by
      cases I i
      · exact plain i ▸ Law.abs_ex_le_const _ fun _ => (abs_character _ _).le
      · exact corrected i ▸ bias (ξ i)
    calc |∏ i, factor i (I i)| = ∏ i, |factor i (I i)| := abs_prod _ _
      _ ≤ ∏ i, if I i then δ else 1 := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => each i
      _ = δ ^ #{i | I i} := by rw [← prod_filter, prod_const]
      _ ≤ δ ^ t := pow_le_pow_of_le_one δ0 δ1 many.le
  rw [allTerms, keptTerms, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => δ ^ t) fun I _ => ?_).trans (by simp))
  by_cases few : #{i | I i} ≤ t
  · rw [ind_pos few, one_mul, sub_self, abs_zero]
    exact pow_nonneg δ0 t
  · rw [ind_neg few, zero_mul, zero_sub, abs_neg]
    exact leftOut I (not_le.1 few)

/-- **Lemma 18.1(a).** Averaging a bounded function over the masks makes it almost constant, in the mean square. -/
theorem nearlyUniform_smooths [AddCommGroup Ω] [LinearBits Ω] (bias : SmallBias G δ) (δ1 : δ ≤ 1) {g : (ι → Ω) → ℝ}
    (bounded : ∀ x, |g x| ≤ 1) :
    (unif (ι → Ω)).ex (fun x => (∑ Δ, nearlyUniform t G Δ * g (x + Δ) - (unif (ι → Ω)).ex g) ^ 2) ≤
      (2 ^ Fintype.card ι * δ ^ t) ^ 2 :=
  smoothing (nearlyUniform_fools bias bias.nonneg δ1) bounded

/-! ## Its total mass -/

theorem sum_abs_itemMass (corrected : Bool) : ∑ y, |itemMass G corrected y| ≤ 2 := by
  have each (y : Ω) : |itemMass G corrected y| ≤ (unif Ω).mass y + (law G).mass y := by
    have := (unif Ω).mass_nonneg y
    have := (law G).mass_nonneg y
    rw [itemMass, abs_le]
    split_ifs <;> constructor <;> linarith
  refine (sum_le_sum fun y _ => each y).trans_eq ?_
  rw [sum_add_distrib, Law.sum_mass, Law.sum_mass, one_add_one_eq_two]

/-- **Lemma 18.1(b).** The absolute values of the masses add up to at most 4 to the number of items. -/
theorem sum_abs_nearlyUniform (S : Finset (ι → Ω)) : ∑ Δ ∈ S, |nearlyUniform t G Δ| ≤ 2 ^ (2 * Fintype.card ι) := by
  have chooseSet : NormLE (fun (_ : Unit) (I : ι → Bool) => 𝟙[#{i | I i} ≤ t]) (2 ^ Fintype.card ι) :=
    .of_sum fun _ => (sum_le_sum fun _ _ => (abs_ind _).trans_le (ind_le_one _)).trans (by simp)
  have chooseMasks : NormLE (fun (I : ι → Bool) (Δ : ι → Ω) => ∏ i, itemMass G (I i) (Δ i)) (2 ^ Fintype.card ι) :=
    .prod fun _ => .of_sum sum_abs_itemMass
  rw [Nat.two_mul, pow_add]
  exact chooseSet.bind (fun _ => chooseMasks) (by positivity) () S

/-! ## A program can integrate against it -/

/-- The masks of one term. Each item has drawn a seed and a uniform string as its `coins`. An exceptional item takes the
uniform string, and any other item takes what its seed generates. -/
def masks (G : Seed → Ω) (exceptional : ι → Bool) (coins : ι → Seed × Ω) (i : ι) : Ω :=
  if exceptional i then (coins i).2 else G (coins i).1

theorem mass_masks (exceptional : ι → Bool) (Δ : ι → Ω) : (law (masks G exceptional)).mass Δ =
    ∏ i, if exceptional i then (unif Ω).mass (Δ i) else (law G).mass (Δ i) := by
  unfold masks
  rw [law_pi_eq_pi (Ω := fun _ : ι => Seed × Ω) fun i c => if exceptional i then c.2 else G c.1, Law.mass_pi]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [law_snd fun x : Ω => x, law_id]
  · rw [law_fst G]

/-- The signed measure is a combination of true probability laws, with coefficients 0, 1 and -1. Choose the corrected
items `I`, and among them the exceptional items `B`, which take the term `U` of `U - G`. Then toss coins. -/
theorem sum_nearlyUniform_mul (f : (ι → Ω) → ℝ) : ∑ Δ, nearlyUniform t G Δ * f Δ =
    ∑ I : ι → Bool, ∑ B, 𝟙[#{i | I i} ≤ t] * correction I B * (unif _).ex fun coins => f (masks G B coins) := by
  have byMasses (B : ι → Bool) :
      (unif _).ex (fun coins => f (masks G B coins)) = ∑ Δ, (law (masks G B)).mass Δ * f Δ := by
    rw [← ex_law (masks G B) f, Law.ex_eq_sum_mass]
  simp only [byMasses, nearlyUniform, itemMass, ← sum_correction, ← mass_masks, sum_mul, mul_sum, mul_assoc]
  exact sum_comm.trans (sum_congr rfl fun I _ => sum_comm)

/-- **Lemma 18.1(c).** Let the program `H` evaluate the kernel `h` at the masks that are given to it by exception bits
and coins. It need only be right if at most `t` items are exceptional. Then a program integrates `h` against the signed
measure, at the price of the coins and two guessed bits for each item. -/
theorem Runs.nearlyUniform {O : Oracle} {α β : Type} [Strings α] [Strings β] {N c : ℕ}
    {H : α × (ι → Bool) × (ι → Seed × Ω) → β → ℝ} (runs : Runs O N H c) (t : ℕ) (G : Seed → Ω)
    (h : α → (ι → Ω) → β → ℝ)
    (value : ∀ x B coins y, #{i | B i} ≤ t → H (x, B, coins) y = h x (masks G B coins) y) :
    Runs O N (fun x y => ∑ Δ, nearlyUniform t G Δ * h x Δ y)
      (c + Fintype.card ι * (8 * (len Seed + len Ω) + 2 * O.guessPrice + 20) + 6) := by
  -- The program guesses the sets `I` and `B`, computes their coefficient, tosses the coins and runs `H`.
  have few : HasCirc (fun p : α × (ι → Bool) × (ι → Bool) => #{i | p.2.1 i} ≤ t) _ :=
    Circ.at_most (Fintype.card ι) t (s := 5 * Fintype.card ι) (by gates)
      fun _ => (card_le_univ _).trans_lt Nat.lt_two_pow_self
  have coefficient := (IsSignedSum.test few).mul (isSignedSum_correction.comp (Circ.snd Circ.id))
  have bounded (I B : ι → Bool) : |𝟙[#{i | I i} ≤ t] * correction I B| ≤ 1 := by
    rw [abs_mul, abs_ind]
    exact mul_le_one₀ (ind_le_one _) (abs_nonneg _) (abs_correction_le _ _)
  have tossed :=
    (runs.pre (s := 0) fun p : (α × (ι → Bool) × (ι → Bool)) × (ι → Seed × Ω) => (p.1.1, p.1.2.2, p.2)).average
  refine (tossed.guess coefficient fun _ => bounded _ _).finish (fun x y => ?_) (by lengths; linarith)
  -- Where the coefficient is not zero, there are few exceptional items, so `H` is right.
  rw [sum_nearlyUniform_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun I _ => sum_congr rfl fun B _ => ?_
  by_cases zero : 𝟙[#{i | I i} ≤ t] * correction I B = 0
  · simp only [zero, zero_mul]
  have fewCorrected : #{i | I i} ≤ t := not_not.1 (mt ind_neg (left_ne_zero_of_mul zero))
  have among : #{i | B i} ≤ #{i | I i} :=
    card_le_card fun i hi => by simpa using of_correction_ne_zero (right_ne_zero_of_mul zero) i (mem_filter.1 hi).2
  simp only [value _ _ _ _ (among.trans fewCorrected)]

end Superlinear.Recursion

import KRW.Formulas.Calculus
import Shared.Probability.Uniform

/-!
# A random formula that is usually right gives one that is always right

The paper takes one large majority and uses Hoeffding's inequality. Here we take a majority of three again and again, which
needs neither that inequality nor formulas for majority: if `g` is the chance of being right, each round squares `4g(1 - g)`.
-/

noncomputable section

namespace KRW

open Complexity

variable {α : Type}

/-- The majority of three independent copies of a random predicate. -/
def majorityOfThree (H : Law (α → Prop)) : Law (α → Prop) :=
  H.bind fun a => H.bind fun b => H.map fun c x => (a x ∧ b x) ∨ (c x ∧ (a x ∨ b x))

theorem decides_majorityOfThree [Bits α] {M : Measure} {d : ℝ} {H : Law (α → Prop)} (h : ∀ q ∈ H.support, M.Decides d q) :
    ∀ q ∈ (majorityOfThree H).support, M.Decides (d + 3) q := by
  simp only [majorityOfThree, Law.mem_support_bind, Law.mem_support_map]
  rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
  have third := ((h c hc).mono (le_add_of_nonneg_right zero_le_one)).and ((h a ha).or (h b hb))
  exact ((((h a ha).and (h b hb)).mono (le_add_of_nonneg_right zero_le_one)).or third).mono (by linarith)

/-- The chance that the random predicate agrees with `p` on all of `S`. -/
def chanceRight (H : Law (α → Prop)) (S p : α → Prop) : ℝ := H.pr fun q => ∀ x, S x → (q x ↔ p x)

theorem le_chanceRight_majorityOfThree (H : Law (α → Prop)) (S p : α → Prop) :
    3 * chanceRight H S p ^ 2 - 2 * chanceRight H S p ^ 3 ≤ chanceRight (majorityOfThree H) S p := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : (α → Prop) → ℝ, I = fun q => if ∀ x, S x → (q x ↔ p x) then 1 else 0 := ⟨_, rfl⟩
  have mean (H : Law (α → Prop)) : chanceRight H S p = H.ex fun q => I q := by rw [hI, chanceRight, Law.pr_eq]
  calc _ = H.ex fun a => H.ex fun b => H.ex fun c => I a * I b + (I a + I b - 2 * I a * I b) * I c := by
        simp only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const, ← mean]
        ring
    _ ≤ _ := by
        rw [mean]
        refine H.ex_mono fun a => H.ex_mono fun b => H.ex_mono fun c => ?_
        simp only [hI, Law.ex_pure]
        split_ifs <;> first | linarith | (exfalso; grind)

/-- A chance `g ≥ 1/2` with `4g(1 - g) ≤ e⁻ˣ`. -/
def Confidence (x g : ℝ) : Prop := 1 / 2 ≤ g ∧ 4 * g * (1 - g) ≤ Real.exp (-x)

theorem Confidence.double {x g g' : ℝ} (h : Confidence x g) (one : g ≤ 1) (next : 3 * g ^ 2 - 2 * g ^ 3 ≤ g') :
    Confidence (2 * x) g' := by
  obtain ⟨half, small⟩ := h
  have var : 0 ≤ 4 * g * (1 - g) := mul_nonneg (by linarith) (by linarith)
  have up : g ≤ 3 * g ^ 2 - 2 * g ^ 3 := by linarith [mul_nonneg var (sub_nonneg.2 half)]
  refine ⟨by linarith, ?_⟩
  calc 4 * g' * (1 - g') ≤ (4 * g * (1 - g)) ^ 2 := by
        linarith [mul_nonneg (sub_nonneg.2 next) (show 0 ≤ g' + (3 * g ^ 2 - 2 * g ^ 3) - 1 by linarith),
          sq_nonneg (2 * g * (1 - g) * (2 * g - 1))]
    _ ≤ Real.exp (-x) ^ 2 := by gcongr
    _ = Real.exp (-(2 * x)) := by rw [sq, ← Real.exp_add]; congr 1; ring

/-- After `k` rounds the cost has grown by `3k`, and the confidence by a factor `2ᵏ`. -/
theorem exists_confident [Bits α] {M : Measure} {d x : ℝ} {H : Law (α → Prop)} (cheap : ∀ q ∈ H.support, M.Decides d q) (k : ℕ) :
    ∃ H' : Law (α → Prop), (∀ q ∈ H'.support, M.Decides (d + 3 * k) q) ∧
      ∀ S p, Confidence x (chanceRight H S p) → Confidence (2 ^ k * x) (chanceRight H' S p) := by
  induction k with
  | zero => exact ⟨H, by simpa using cheap, by simp⟩
  | succ k ih =>
    obtain ⟨H', cheap', sure⟩ := ih
    refine ⟨majorityOfThree H', fun q hq => (decides_majorityOfThree cheap' q hq).mono (by push_cast; linarith), fun S p h => ?_⟩
    rw [pow_succ', mul_assoc]
    exact (sure S p h).double (H'.pr_le_one _) (le_chanceRight_majorityOfThree H' S p)

/-- Let the inputs fall into finitely many cases. If in each case a random formula is right on all its inputs with probability
`1/2 + 1/s`, then one formula is always right, at an extra cost of `O(log s + log log #cases)`. -/
theorem amplification : ∃ C : ℕ, ∀ (M : Measure) (α Case : Type) [Bits α] [Finite Case] (case : α → Case) (p : α → Prop)
    (H : Law (α → Prop)) (s : ℕ) (d : ℝ), 2 ≤ s → Nat.card Case ≤ 2 ^ s → (∀ q ∈ H.support, M.Decides d q) →
    (∀ c, 1 / 2 + 1 / s ≤ H.pr fun q => ∀ x, case x = c → (q x ↔ p x)) → M.Decides (d + C * lg s) p := by
  refine ⟨12, fun M α Case _ _ which p H s d hs few cheap usually => ?_⟩
  have := Fintype.ofFinite Case
  have s0 : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have bias : (0 : ℝ) < 1 / s := by positivity
  obtain ⟨H', cheap', sure⟩ := exists_confident (x := (1 / s) ^ 2) cheap ⌈lg (s ^ 3)⌉₊
  have rarely (c : Case) : (H'.pr fun q => ¬ ∀ x, which x = c → (q x ↔ p x)) ≤ Real.exp (-s) := by
    have start : 1 / 2 + 1 / (s : ℝ) ≤ chanceRight H (which · = c) p := usually c
    obtain ⟨half, small⟩ := sure (which · = c) p ⟨by linarith, by
      nlinarith [Real.add_one_le_exp (-(1 / (s : ℝ)) ^ 2)]⟩
    have rounds : (s : ℝ) ^ 3 ≤ 2 ^ ⌈lg (s ^ 3)⌉₊ := by exact_mod_cast le_two_pow_ceil (n := s ^ 3) le_rfl
    calc _ = 1 - chanceRight H' (which · = c) p := H'.pr_not _
      _ ≤ Real.exp (-(2 ^ ⌈lg (s ^ 3)⌉₊ * (1 / s) ^ 2)) := by
        have one : chanceRight H' (which · = c) p ≤ 1 := H'.pr_le_one _
        linarith [mul_nonneg (sub_nonneg.2 half) (sub_nonneg.2 one)]
      _ ≤ Real.exp (-((s : ℝ) ^ 3 * (1 / s) ^ 2)) := by gcongr
      _ = Real.exp (-s) := by congr 1; field_simp
  have few : (Fintype.card Case : ℝ) < Real.exp s := calc
    (Fintype.card Case : ℝ) ≤ 2 ^ s := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast few
    _ < Real.exp 1 ^ s := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]) zero_le_two (by omega)
    _ = Real.exp s := by rw [← Real.exp_nat_mul, mul_one]
  obtain ⟨q, hq, right⟩ := H'.exists_not_of_pr_lt_one ((H'.pr_exists_le_card_mul_const rarely).trans_lt (by
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]))
  refine ((cheap' q hq).mono ?_).congr fun x => not_not.1 (not_exists.1 right (which x)) x rfl
  have := lg_pow s 3
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (lg_nonneg (s ^ 3)), one_le_lg hs]

end KRW

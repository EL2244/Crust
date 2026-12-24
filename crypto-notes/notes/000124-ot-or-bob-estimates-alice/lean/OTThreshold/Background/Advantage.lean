import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube
import Shared.Complexity.Math.F2
import OTThreshold.Definitions.Sources

/-! # The two advantages

Both are maxima over all estimates (Definition 9.1), and both are multiplicative under XOR (Lemma 9.7). -/

noncomputable section
namespace OTThreshold
open Complexity

variable {Ω V V' ι : Type} {μ : Law (V × F2)} {s f : V → ℝ} {c : ℝ}

/-! ## Conditional means -/

/-- Against any function of the view, the sign may be replaced by `s`. -/
def IsCondMean (μ : Law (V × F2)) (s : V → ℝ) : Prop :=
  ∀ f : V → ℝ, (μ.ex fun p => bitSign p.2 * f p.1) = μ.ex fun p => s p.1 * f p.1

theorem abs_condMean_le (μ : Law (V × F2)) (v : V) : |condMean μ v| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le

theorem isCondMean_condMean (μ : Law (V × F2)) : IsCondMean μ (condMean μ) := fun f => by
  rw [← μ.ex_ex_cond Prod.fst fun v p => bitSign p.2 * f v]
  simp only [Law.ex_map, Law.ex_mul_const, condMean]

theorem IsCondMean.condMean_eq (h : IsCondMean μ s) {p : V × F2} (hp : p ∈ μ.support) : condMean μ p.1 = s p.1 := by
  have zero : (μ.ex fun p => (condMean μ p.1 - s p.1) ^ 2) = 0 := by
    have same := (isCondMean_condMean μ fun v => condMean μ v - s v).symm.trans (h fun v => condMean μ v - s v)
    rw [← sub_eq_zero, ← Law.ex_sub] at same
    exact (μ.ex_congr fun p => by ring).trans same
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((μ.ex_eq_zero_iff fun _ => sq_nonneg _).1 zero p hp))

theorem IsCondMean.adv_eq (h : IsCondMean μ s) : adv μ = μ.ex fun p => |s p.1| :=
  μ.ex_congr_support fun _ hp => by rw [h.condMean_eq hp]

theorem IsCondMean.adv₂_eq (h : IsCondMean μ s) : adv₂ μ = μ.ex fun p => s p.1 ^ 2 :=
  μ.ex_congr_support fun _ hp => by rw [h.condMean_eq hp]

/-! ## The advantages as maxima -/

theorem abs_le_adv (μ : Law (V × F2)) (hf : ∀ v, |f v| ≤ 1) : |μ.ex fun p => bitSign p.2 * f p.1| ≤ adv μ := by
  rw [isCondMean_condMean μ f]
  exact (μ.abs_ex_le _).trans (μ.ex_mono fun p => (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hf _)))

theorem le_adv (μ : Law (V × F2)) (hf : ∀ v, |f v| ≤ 1) : (μ.ex fun p => bitSign p.2 * f p.1) ≤ adv μ :=
  (le_abs_self _).trans (abs_le_adv μ hf)

/-- The advantage is attained by guessing the likelier value. -/
theorem exists_guess (μ : Law (V × F2)) : ∃ g : V → F2, adv μ = μ.ex fun p => bitSign p.2 * bitSign (g p.1) := by
  refine ⟨fun v => if 0 ≤ condMean μ v then 0 else 1, ?_⟩
  rw [isCondMean_condMean μ fun v => bitSign (if 0 ≤ condMean μ v then 0 else 1 : F2)]
  refine μ.ex_congr fun p => ?_
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

theorem adv_le (h : ∀ f : V → ℝ, (∀ v, |f v| ≤ 1) → (μ.ex fun p => bitSign p.2 * f p.1) ≤ c) : adv μ ≤ c :=
  let ⟨g, hg⟩ := exists_guess μ
  hg.trans_le (h (fun v => bitSign (g v)) fun _ => (abs_bitSign _).le)

theorem le_adv₂ (μ : Law (V × F2)) (f : V → ℝ) : (μ.ex fun p => 2 * bitSign p.2 * f p.1 - f p.1 ^ 2) ≤ adv₂ μ :=
  calc _ = μ.ex fun p => 2 * condMean μ p.1 * f p.1 - f p.1 ^ 2 := by
        simp only [mul_assoc, Law.ex_sub, Law.ex_const_mul, isCondMean_condMean μ f]
    _ ≤ adv₂ μ := μ.ex_mono fun p => by nlinarith [sq_nonneg (condMean μ p.1 - f p.1)]

/-- The mean-square advantage is attained by the conditional mean. -/
theorem adv₂_eq_gain (μ : Law (V × F2)) :
    adv₂ μ = μ.ex fun p => 2 * bitSign p.2 * condMean μ p.1 - condMean μ p.1 ^ 2 := by
  simp only [adv₂, mul_assoc, Law.ex_sub, Law.ex_const_mul, isCondMean_condMean μ (condMean μ), sq]
  ring

theorem adv₂_le (h : ∀ f : V → ℝ, (∀ v, |f v| ≤ 1) → (μ.ex fun p => 2 * bitSign p.2 * f p.1 - f p.1 ^ 2) ≤ c) :
    adv₂ μ ≤ c := (adv₂_eq_gain μ).trans_le (h _ (abs_condMean_le μ))

theorem adv_nonneg (μ : Law (V × F2)) : 0 ≤ adv μ := μ.ex_nonneg _ fun _ => abs_nonneg _

theorem adv₂_nonneg (μ : Law (V × F2)) : 0 ≤ adv₂ μ := μ.ex_nonneg _ fun _ => sq_nonneg _

theorem adv_le_one (μ : Law (V × F2)) : adv μ ≤ 1 := μ.ex_le_const fun _ => abs_condMean_le μ _

theorem adv₂_le_adv (μ : Law (V × F2)) : adv₂ μ ≤ adv μ := μ.ex_mono fun p => by
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_condMean_le μ _)

theorem sq_adv_le_adv₂ (μ : Law (V × F2)) : adv μ ^ 2 ≤ adv₂ μ :=
  (μ.ex_sq_le _).trans_eq (μ.ex_congr fun _ => sq_abs _)

/-! ## Seeing less does not help -/

theorem adv_map_le (μ : Law (V × F2)) (g : V → V') : adv (μ.map fun p => (g p.1, p.2)) ≤ adv μ :=
  adv_le fun f hf => le_adv μ (f := fun v => f (g v)) fun _ => hf _

theorem adv₂_map_le (μ : Law (V × F2)) (g : V → V') : adv₂ (μ.map fun p => (g p.1, p.2)) ≤ adv₂ μ :=
  adv₂_le fun f _ => le_adv₂ μ fun v => f (g v)

/-! ## Independent samples (Lemma 9.7) -/

section
variable [Fintype ι] {V : ι → Type} (μ : ∀ i, Law (V i × F2))

/-- All the views, with the XOR of all the bits to be guessed. -/
def xorOf : Law ((∀ i, V i) × F2) := (Law.pi μ).map fun p => (fun i => (p i).1, ∑ i, (p i).2)

/-- The estimate of a product of independent signs is the product of the estimates. -/
theorem isCondMean_xorOf : IsCondMean (xorOf μ) fun v => ∏ i, condMean (μ i) (v i) := fun f => by
  have fibers : ((Law.pi fun i => (μ i).map Prod.fst).bind fun v =>
      (Law.pi fun i => (μ i).cond (·.1 = v i)).map fun p i => (v i, (p i).2)) = Law.pi μ := by
    simp only [← fun v : ∀ i, V i => Law.pi_map (fun i => (μ i).cond (·.1 = v i)) fun i p => (v i, p.2)]
    rw [← Law.pi_bind _ fun i v => ((μ i).cond (·.1 = v)).map fun p => (v, p.2)]
    exact congrArg Law.pi (funext fun i => Law.ext' fun φ => (μ i).ex_ex_cond Prod.fst fun v p => φ (v, p.2))
  rw [xorOf, ← fibers]
  simp only [Law.ex_map, Law.ex_bind, Law.ex_const, Law.ex_mul_const, bitSign_sum]
  exact Law.ex_congr _ fun v => congrArg (· * f v) (Law.ex_pi_prod _ fun i (p : V i × F2) => bitSign p.2)

theorem adv_xorOf : adv (xorOf μ) = ∏ i, adv (μ i) := by
  rw [(isCondMean_xorOf μ).adv_eq]
  simp only [xorOf, Law.ex_map, Finset.abs_prod]
  exact Law.ex_pi_prod μ fun i p => |condMean (μ i) p.1|

theorem adv₂_xorOf : adv₂ (xorOf μ) = ∏ i, adv₂ (μ i) := by
  rw [(isCondMean_xorOf μ).adv₂_eq]
  simp only [xorOf, Law.ex_map, ← Finset.prod_pow]
  exact Law.ex_pi_prod μ fun i p => condMean (μ i) p.1 ^ 2

end

/-- Flipping the bit changes the law by at most the advantage. -/
theorem close_flip (μ : Law (V × F2)) : Close (adv μ) μ (μ.map fun p => (p.1, 1 + p.2)) := fun E => by
  classical
  let f (v : V) : ℝ := (if E (v, 0) then 1 else 0) - if E (v, 1) then 1 else 0
  refine le_of_eq_of_le ?_ (abs_le_adv μ (f := f) fun v => by simp only [f]; split_ifs <;> norm_num)
  rw [Law.pr_map, Law.pr_eq, Law.pr_eq, ← Law.ex_sub]
  refine congrArg _ (μ.ex_congr fun ⟨v, y⟩ => ?_)
  rcases F2.eq_zero_or_one y with rfl | rfl
  · simp [f]
  · simp [f, CharTwo.add_self_eq_zero]

/-- A uniform bit that is masked by each of several independent bits is no easier to guess than the sum of their
advantages allows. -/
theorem ex_masked_le [Fintype ι] {V : ι → Type} (μ : ∀ i, Law (V i × F2)) {f : (∀ i, V i × F2) → ℝ} (hf : ∀ v, |f v| ≤ 1) :
    ((unif F2).ex fun c => (Law.pi μ).ex fun p => bitSign c * f fun i => ((p i).1, c + (p i).2)) ≤ ∑ i, adv (μ i) := by
  have close := (Close.pi fun i => close_flip (μ i)).abs_ex_sub_le_mul (fun v => (abs_le.1 (hf v)).1)
    fun v => (abs_le.1 (hf v)).2
  rw [Law.pi_map, Law.ex_map] at close
  simp only [ex_unif_F2, Law.ex_const_mul, bitSign_zero, bitSign_one, zero_add]
  linarith [(abs_le.1 close).2]

end OTThreshold

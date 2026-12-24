import Foundations.Prob.Moments
import LearningDnf.Labels.Distinguishers

/-! # Fourier coefficients of a random example -/

noncomputable section
namespace LearningDnf.NoisyParities
open Pke Finset Distinguishers

variable {N : ℕ}

/-- The parity of those bits of the example w that a selects. -/
def parity (a w : Example N) : F2 := a.1 ⬝ᵥ w.1 + a.2 * w.2

/-- The sign of that parity is a character of the group of examples. -/
def chi (a : Example N) : AddChar (Example N) ℝ where
  toFun w := F2.sign (parity a w)
  map_zero_eq_one' := by simp [parity]
  map_add_eq_mul' w w' := by
    simp only [parity, ← F2.sign_add, Prod.fst_add, Prod.snd_add, dotProduct_add, mul_add]
    rw [add_add_add_comm]

/-- The Fourier coefficient of a distribution at a is the bias of that parity. -/
def bias (μ : Law (Example N)) (a : Example N) : ℝ := μ.ex (chi a)

theorem chi_apply (a w : Example N) : chi a w = F2.sign (parity a w) := rfl

theorem chi_comm (a w : Example N) : chi a w = chi w a := by
  rw [chi_apply, chi_apply, parity, parity, dotProduct_comm, mul_comm]

/-- Only the empty parity gives the trivial character. -/
theorem chi_eq_zero_iff {a : Example N} : chi a = 0 ↔ a = 0 := by
  refine AddChar.eq_zero_iff.trans ⟨fun h => ?_, fun h w => by simp [h, chi_apply, parity]⟩
  have even (w) : parity a w = 0 := F2.ne_one_iff.1 fun odd => absurd (h w) (by norm_num [chi_apply, odd])
  exact Prod.ext (dotProduct_eq_zero _ fun x => by simpa [parity] using even (x, 0)) (by simpa [parity] using even (0, 1))

theorem bias_zero (μ : Law (Example N)) : bias μ 0 = 1 := by
  rw [bias, chi_eq_zero_iff.2 rfl]
  exact μ.ex_const 1

theorem ex_chi (a : Example N) : (unif (Example N)).ex (chi a) = if a = 0 then 1 else 0 := by
  simp only [ex_unif, AddChar.expect_eq_ite, chi_eq_zero_iff]

theorem ex_sign_dotProduct (v : V N) : ((unif (V N)).ex fun x => F2.sign (v ⬝ᵥ x)) = if v = 0 then 1 else 0 := by
  simpa [ex_unif_pair, chi_apply, parity] using ex_chi (v, 0)

theorem parseval (g : Example N → ℝ) : ∑ a, (∑ w, g w * chi a w) ^ 2 = Fintype.card (Example N) * ∑ w, g w ^ 2 := by
  have expand (a) : (∑ w, g w * chi a w) ^ 2 = ∑ w, ∑ w', g w * g w' * chi (w + w') a := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun w _ => sum_congr rfl fun w' _ => by rw [chi_comm _ a, AddChar.map_add_eq_mul]; ring
  simp only [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_eq_ite, chi_eq_zero_iff, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self, mul_ite, mul_zero,
    Fintype.sum_ite_eq]
  ring

/-- Distributions with nearly the same Fourier coefficients are statistically close. -/
theorem close_of_bias {μ ν : Law (Example N)} {δ : ℝ} (nonneg : 0 ≤ δ) (h : ∑ a, (bias μ a - bias ν a) ^ 2 ≤ δ ^ 2) :
    Close δ μ ν := by
  simp only [bias, Law.ex_sub_ex, parseval] at h
  have cauchy := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun w => |μ.pr (· = w) - ν.pr (· = w)|)
  simp only [sq_abs, card_univ] at cauchy
  exact close_of_sum_abs ((le_of_sq_le_sq (cauchy.trans h) nonneg).trans (by linarith))

/-- If the points are smooth, then the Fourier coefficients have a small sum of squares, whatever the labels are. -/
theorem sum_sq_bias_le {μ : Law (Example N)} {B : ℝ} (smooth : ∀ x, (μ.pr fun w => w.1 = x) ≤ B / 2 ^ N) :
    ∑ a, bias μ a ^ 2 ≤ 2 * B := by
  have each (w : Example N) : μ.pr (· = w) ^ 2 ≤ B / 2 ^ N * μ.pr (· = w) := sq (μ.pr (· = w)) ▸
    mul_le_mul_of_nonneg_right ((μ.pr_mono fun _ h => congrArg Prod.fst h).trans (smooth w.1)) (μ.pr_nonneg _)
  have total := sum_le_sum fun w (_ : w ∈ univ) => each w
  rw [← mul_sum, μ.sum_pr, mul_one] at total
  have card : (Fintype.card (Example N) : ℝ) = 2 ^ N * 2 := by simp
  have expand (a) : bias μ a = ∑ w, μ.pr (· = w) * chi a w := μ.ex_eq_sum (chi a)
  simp only [expand, parseval, card]
  exact (mul_le_mul_of_nonneg_left total (by positivity)).trans (le_of_eq (by field_simp))

/-! ## A DNF formula is correlated with a parity -/

def holds (T : Term N) (x : V N) : ℝ := if ∀ l ∈ T, x l.1 = l.2 then 1 else 0

theorem holds_cons (i : Fin N) (b : F2) (T : Term N) (x : V N) :
    holds ((i, b) :: T) x = (1 + F2.sign b * F2.sign (x i)) / 2 * holds T x := by
  have literal (c : F2) : (1 + F2.sign b * F2.sign c) / 2 = if c = b then 1 else 0 := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one c with rfl | rfl <;>
      norm_num [F2.sign_zero, F2.sign_one]
  rw [literal, holds, holds]
  by_cases h : x i = b
  · rw [ite_eq_left h, one_mul]
    exact if_congr (List.forall_mem_cons.trans (and_iff_right h)) rfl rfl
  · rw [ite_eq_right h, zero_mul]
    exact ite_eq_right fun all => h (all _ List.mem_cons_self)

/-- A term is an average of signed parities, so it is no more correlated with g than they are. -/
theorem abs_ex_term_le {D : Law (V N)} {g : V N → ℝ} {θ : ℝ} (h : ∀ a, |D.ex fun x => F2.sign (a ⬝ᵥ x) * g x| ≤ θ) :
    ∀ (T : Term N) (a : V N), |D.ex fun x => holds T x * (F2.sign (a ⬝ᵥ x) * g x)| ≤ θ
  | [], a => by simpa [holds] using h a
  | (i, b) :: T, a => by
    have split (x) : holds ((i, b) :: T) x * (F2.sign (a ⬝ᵥ x) * g x) = 1 / 2 * (holds T x * (F2.sign (a ⬝ᵥ x) * g x)) +
        F2.sign b / 2 * (holds T x * (F2.sign ((a + Pi.single i 1) ⬝ᵥ x) * g x)) := by
      rw [holds_cons, add_dotProduct, single_dotProduct, one_mul, F2.sign_add]
      ring
    simp only [split, Law.ex_add, Law.ex_const_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, F2.abs_sign, abs_one, abs_two]
    linarith [abs_ex_term_le h T a, abs_ex_term_le h T (a + Pi.single i 1)]

/-- **Jackson's lemma.** Under every distribution, some parity has correlation 1/(2N + 1) with a formula of N terms. -/
theorem exists_correlated_parity {f : V N → F2} (dnf : IsDnf N f) (D : Law (V N)) :
    ∃ a, 1 / (2 * N + 1) ≤ |D.ex fun x => F2.sign (a ⬝ᵥ x) * F2.sign (f x)| := by
  obtain ⟨F, few, isOr⟩ := dnf
  by_contra! none
  have pointwise (x : V N) : 1 ≤ F2.sign (f x) - 2 * ∑ j : Fin F.length, holds F[j] x * F2.sign (f x) := by
    rw [← sum_mul]
    rcases F2.eq_zero_or_one (f x) with h | h
    · have zero (j : Fin F.length) : holds F[j] x = 0 :=
        ite_eq_right fun all => zero_ne_one (h.symm.trans ((isOr x).2 ⟨_, List.getElem_mem _, all⟩))
      simp only [zero, h, F2.sign_zero]
      simp
    · obtain ⟨T, mem, all⟩ := (isOr x).1 h
      obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
      have one : 1 ≤ ∑ j : Fin F.length, holds F[j] x := (show holds F[j] x = 1 from ite_eq_left all).ge.trans
        (single_le_sum (f := fun j : Fin F.length => holds F[j] x) (fun _ _ => by unfold holds; split_ifs <;> norm_num)
          (mem_univ ⟨j, lt⟩))
      rw [h, F2.sign_one]
      linarith
  have mean := D.const_le_ex pointwise
  rw [Law.ex_sub, Law.ex_const_mul, Law.ex_sum] at mean
  have constant := (le_abs_self _).trans_lt (none 0)
  have terms := sum_le_sum fun (j : Fin F.length) (_ : j ∈ univ) => (abs_le.1 (abs_ex_term_le (fun a => (none a).le) F[j] 0)).1
  simp only [zero_dotProduct, F2.sign_zero, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at constant terms
  have total : (2 * N + 1 : ℝ) * (1 / (2 * N + 1)) = 1 := by field_simp
  have count := mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity : (0 : ℝ) ≤ 1 / (2 * N + 1))
  nlinarith

end LearningDnf.NoisyParities

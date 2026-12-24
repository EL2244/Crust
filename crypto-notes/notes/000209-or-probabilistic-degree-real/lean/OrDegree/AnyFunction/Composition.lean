import OrDegree.Background.ProbabilisticDegree
import Shared.Probability.Concentration.Hoeffding

/-! # Probabilistic degree under substitution, composition, random reductions and error reduction -/

namespace OrDegree

open Finset MvPolynomial

variable {ι α Ω : Type} [Fintype α] (F : Type*) [Field F] {ε δ : ℝ} {d e : ℕ}

/-- Substituting exact polynomials of degree `e` for the variables multiplies the degree by `e`. -/
theorem pdeg_substitute_le (hε : 0 ≤ ε) (f : (α → Bool) → Bool) (π : (ι → Bool) → α → Bool)
    (degree : ∀ a, HasCubeDegreeLE (fun x => (bit (π x a) : F)) e) : pdeg F ε (fun x => f (π x)) ≤ pdeg F ε f * e :=
  have ⟨p, low, error⟩ := exists_optimal F hε f
  pdeg_le p (fun P x => P (π x)) (fun P hP => (low P hP).comp degree) fun x => error (π x)

theorem pdeg_xor_le (hε : 0 ≤ ε) (b : Bool) (f : (α → Bool) → Bool) : pdeg F ε (fun x => xor b (f x)) ≤ pdeg F ε f := by
  cases b
  · simp
  obtain ⟨p, low, error⟩ := exists_optimal F hε f
  refine pdeg_le p (fun P x => 1 - P x) (fun P hP => .sub (.const 1) (low P hP)) fun x => ?_
  exact (p.pr_mono fun P => mt fun right => by rw [right]; cases f x <;> simp).trans (error x)

variable {F} in
omit [Fintype α] in
theorem degree_eval {H : MvPolynomial α F} (hH : totalDegree H ≤ d) {G : α → (ι → Bool) → F}
    (hG : ∀ a, HasCubeDegreeLE (G a) e) : HasCubeDegreeLE (fun x => eval (G · x) H) (d * e) :=
  (HasDegreeLEIn.of_eval (v := id) hH).comp (g := fun x a => G a x) hG

variable [Fintype ι]

/-- Under composition, degrees multiply and errors add. -/
theorem pdeg_comp_le (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : (α → Bool) → Bool) (g : α → (ι → Bool) → Bool)
    (hg : ∀ a, pdeg F δ (g a) ≤ e) : pdeg F (ε + Fintype.card α * δ) (fun x => h (g · x)) ≤ pdeg F ε h * e := by
  obtain ⟨outer, houter⟩ := pdeg_attained F hε h
  choose inner low error using fun a => exists_optimal F hδ (g a)
  refine pdeg_le ((Law.pi inner).prod outer) (fun ω x => eval (ω.1 · x) ω.2) (fun ω hω => ?_) fun x => ?_
  · rw [Law.mem_support_prod, Law.mem_support_pi] at hω
    exact degree_eval (houter.degree_le _ hω.2) fun a => (low a _ (hω.1 a)).mono (hg a)
  have inner_wrong : ((Law.pi inner).pr fun G => ∃ a, G a x ≠ bit (g a x)) ≤ Fintype.card α * δ :=
    Law.pr_exists_le_card_mul_const _ fun a => (Law.pr_pi_apply inner a (· x ≠ bit (g a x))).trans_le (error a x)
  rw [Law.pr_prod]
  refine (Law.ex_le_add_pr _ hε (fun _ => Law.pr_le_one _ _) fun G right => ?_).trans (add_le_add le_rfl inner_wrong)
  have value : (G · x) = cubePoint (g · x) := funext fun a => not_not.1 (not_exists.1 right a)
  simp only [value, Law.pr_not]
  linarith [houter.correct (g · x)]

/-- If on each input `f` agrees, except with probability `δ`, with a random function of low probabilistic degree, then `f`
has low probabilistic degree too. -/
theorem pdeg_le_of_random (hε : 0 ≤ ε) {f : (ι → Bool) → Bool} (ν : Law Ω) (g : Ω → (ι → Bool) → Bool)
    (hg : ∀ ω, pdeg F ε (g ω) ≤ d) (close : ∀ x, (ν.pr fun ω => g ω x ≠ f x) ≤ δ) : pdeg F (ε + δ) f ≤ d := by
  choose p low error using fun ω => exists_optimal F hε (g ω)
  refine pdeg_le (ν.bind p) id (fun P hP => ?_) fun x => ?_
  · obtain ⟨ω, -, hP⟩ := Law.mem_support_bind.1 hP
    exact (low ω P hP).mono (hg ω)
  · rw [Law.pr_bind]
    refine (ν.ex_le_add_pr hε (fun _ => Law.pr_le_one _ _) fun ω right => ?_).trans (add_le_add le_rfl (close x))
    exact not_not.1 right ▸ error ω x

variable {F} in
/-- If some inputs are bits that already determine `h`, its multilinear polynomial ignores the other inputs, even when they
are not bits. -/
theorem eval_multilinearExtension_of_forced [DecidableEq α] {h : (α → Bool) → F} {z : α → F} {c : F}
    (forced : ∀ y : α → Bool, (∀ a b, z a = bit b → y a = b) → h y = c) : eval z (multilinearExtension h) = c := by
  have total : ∑ y : α → Bool, ∏ a, (if y a then z a else 1 - z a) = 1 := by
    rw [← Fintype.prod_sum fun a (b : Bool) => if b then z a else 1 - z a]
    simp
  rw [eval_multilinearExtension]
  refine (sum_congr rfl fun y _ => ?_).trans ((mul_sum _ _ c).symm.trans ((congrArg _ total).trans (mul_one c)))
  by_cases! consistent : ∀ a b, z a = bit b → y a = b
  · rw [forced y consistent]
  · obtain ⟨a, b, value, ne⟩ := consistent
    rw [prod_eq_zero (mem_univ a) (by rw [value, Bool.eq_not_of_ne ne]; cases b <;> simp), mul_zero, mul_zero]

/-- **Error reduction.** Take the majority of `18 t` independent copies. -/
theorem pdeg_amplify_le (f : (ι → Bool) → Bool) (t : ℕ) : pdeg F (1 / 2 ^ t) f ≤ 18 * t * pdeg F (1 / 3) f := by
  classical
  obtain ⟨p, low, error⟩ := exists_optimal F (ε := 1 / 3) (by norm_num) f
  let majority : MvPolynomial (Fin (18 * t)) F := multilinearExtension fun y => bit (9 * t < #{a | y a})
  have degree : totalDegree majority ≤ 18 * t :=
    (isMultilinear_multilinearExtension _).totalDegree_le.trans_eq (Fintype.card_fin _)
  refine pdeg_le (p.iid _) (fun G x => eval (G · x) majority)
    (fun G hG => degree_eval degree fun a => low _ (Law.mem_support_pi.1 hG a)) fun x => ?_
  have hoeffding := Law.hoeffding_majority (ε := 1 / 6) (fun _ : Fin (18 * t) => p) (fun _ P => P x = bit (f x))
    (fun _ => by linarith [error x, p.pr_not fun P => P x = bit (f x)]) (by norm_num)
  rw [Fintype.card_fin] at hoeffding
  refine (Law.pr_mono _ fun G wrong => ?_).trans (hoeffding.trans ?_)
  · refine not_lt.1 fun most => wrong (eval_multilinearExtension_of_forced fun y consistent => congrArg bit ?_)
    have votes : 9 * t < #{a | y a = f x} := lt_of_lt_of_le (b := #{a | G a x = bit (f x)}) (by omega)
      (card_le_card fun a ha => mem_filter.2 ⟨mem_univ a, consistent a _ (mem_filter.1 ha).2⟩)
    have all : #{a | y a = true} + #{a | y a = false} = 18 * t := by
      simpa using card_filter_add_card_filter_not (s := univ) (y · = true)
    cases value : f x <;> rw [value] at votes
    · exact decide_eq_false (by omega)
    · exact decide_eq_true votes
  · rw [show 2 * ((18 * t : ℕ) : ℝ) * (1 / 6) ^ 2 = t * 1 by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, ← one_div]
    gcongr
    linarith [Real.add_one_le_exp 1]

end OrDegree

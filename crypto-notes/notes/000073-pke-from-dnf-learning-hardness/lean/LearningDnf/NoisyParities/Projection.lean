import LearningDnf.NoisyParities.Fourier

/-! # The projection of Feldman, Gopalan, Khot and Ponnuswami

Add a random combination of k vectors u to each example. This keeps the Fourier coefficients at the parities that vanish on
all the vectors, and removes the others. For random vectors a given coefficient survives with probability 2^-k, and it is
then almost always the only one of any size that does. -/

noncomputable section
namespace LearningDnf.NoisyParities
open Pke Finset Distinguishers

variable {N k : ℕ} {Ω : Type} [Finite Ω] [Nonempty Ω]

def project (u : Fin k → Example N) (X : Ω → Example N) (p : Ω × V k) : Example N := X p.1 + ∑ j, p.2 j • u j

def Survives (a : Example N) (u : Fin k → Example N) : Prop := ∀ j, parity a (u j) = 0
deriving Decidable

/-- The indicator of survival, as a product. -/
def survives (a : Example N) (u : Fin k → Example N) : ℝ := ∏ j, (1 + chi a (u j)) / 2

theorem survives_eq (a : Example N) (u : Fin k → Example N) : survives a u = if Survives a u then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun j _ => by rw [chi_apply, h j, F2.sign_zero]; norm_num
  · obtain ⟨j, ne⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ j) (by rw [chi_apply, F2.eq_one_of_ne_zero ne, F2.sign_one]; norm_num)

theorem chi_sum {ι : Type} (a : Example N) (s : Finset ι) (w : ι → Example N) : chi a (∑ j ∈ s, w j) = ∏ j ∈ s, chi a (w j) := by
  simpa only [AddChar.toMonoidHom_apply, toAdd_prod, toAdd_ofAdd] using
    map_prod (chi a).toMonoidHom (fun j => Multiplicative.ofAdd (w j)) s

theorem bias_project (u : Fin k → Example N) (X : Ω → Example N) (a : Example N) :
    bias (law (project u X)) a = survives a u * bias (law X) a := by
  have combination : ((unif (V k)).ex fun r => ∏ j, chi a (r j • u j)) = survives a u :=
    (ex_unif_prod fun j (c : F2) => chi a (c • u j)).trans (prod_congr rfl fun j _ => by simp [ex_unif_F2])
  simp only [bias, law, Law.ex_map, ex_unif_pair, project, AddChar.map_add_eq_mul, chi_sum, Law.ex_const_mul, combination]
  simp only [mul_comm _ (survives a u), Law.ex_const_mul]

theorem pr_survives {a : Example N} (ha : a ≠ 0) : (unif (Fin k → Example N)).pr (Survives a) = 1 / 2 ^ k := by
  have one : ((unif (Example N)).ex fun w => (1 + chi a w) / 2) = 1 / 2 := by
    simp only [div_eq_inv_mul, Law.ex_const_mul, Law.ex_add, Law.ex_const, ex_chi, ite_eq_right ha, add_zero]
  rw [Law.pr_eq]
  simp only [← survives_eq]
  exact (ex_unif_prod fun (_ : Fin k) w => (1 + chi a w) / 2).trans (by rw [one, prod_const, one_div_pow]; simp)

/-- Two different coefficients survive independently. -/
theorem ex_both_survive {a b : Example N} (ha : a ≠ 0) (hb : b ≠ 0) (ne : b ≠ a) :
    ((unif (Fin k → Example N)).ex fun u => survives a u * survives b u) = 1 / 4 ^ k := by
  have expand (w) : (1 + chi a w) / 2 * ((1 + chi b w) / 2) = 1 / 4 * (1 + chi a w + chi b w + chi (b + a) w) := by
    rw [chi_comm (b + a), AddChar.map_add_eq_mul, chi_comm w, chi_comm w]
    ring
  have one : ((unif (Example N)).ex fun w => (1 + chi a w) / 2 * ((1 + chi b w) / 2)) = 1 / 4 := by
    have sum : b + a ≠ 0 := by rwa [← ZModModule.sub_eq_add, sub_ne_zero]
    simp only [expand, Law.ex_const_mul, Law.ex_add, Law.ex_const, ex_chi, ite_eq_right ha, ite_eq_right hb, ite_eq_right sum]
    norm_num
  simp only [survives, ← prod_mul_distrib]
  exact (ex_unif_prod fun (_ : Fin k) w => (1 + chi a w) / 2 * ((1 + chi b w) / 2)).trans
    (by rw [one, prod_const, one_div_pow]; simp)

/-- Let ν have a single nontrivial Fourier coefficient, at a, and let X have nearly the same coefficient there. It is very
rare that this coefficient survives and yet the projection of X is far from ν. -/
theorem pr_survives_and_far_le {X : Ω → Example N} {ν : Law (Example N)} {a : Example N} {S δ : ℝ} (ha : a ≠ 0) (pos : 0 < δ)
    (single : ∀ b, b ≠ 0 → b ≠ a → bias ν b = 0) (same : (bias (law X) a - bias ν a) ^ 2 ≤ δ ^ 2 / 2)
    (weight : ∑ b, bias (law X) b ^ 2 ≤ S) :
    ((unif (Fin k → Example N)).pr fun u => Survives a u ∧ ¬Close δ (law (project u X)) ν) ≤ S * (1 / 4 ^ k) / (δ ^ 2 / 2) := by
  -- The weight of the other coefficients that survive together with a.
  let c (b : Example N) : ℝ := if b = 0 ∨ b = a then 0 else bias (law X) b ^ 2
  let others (u : Fin k → Example N) : ℝ := ∑ b, c b * (survives a u * survives b u)
  have nonneg (u) : 0 ≤ others u := sum_nonneg fun b _ => by simp only [c, survives_eq]; split_ifs <;> positivity
  have mean : (unif _).ex others ≤ S * (1 / 4 ^ k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right weight (by positivity))
    rw [Law.ex_sum, sum_mul]
    refine sum_le_sum fun b _ => ?_
    rw [Law.ex_const_mul]
    by_cases h : b = 0 ∨ b = a
    · simp only [c, ite_eq_left h, zero_mul]; positivity
    · simp only [c, ite_eq_right h]; rw [ex_both_survive ha (not_or.1 h).1 (not_or.1 h).2]
  refine le_trans (Law.pr_mono _ fun u h => le_of_not_gt fun light => h.2 (close_of_bias pos.le ?_))
    (((unif _).pr_ge_le nonneg (by positivity)).trans (div_le_div_of_nonneg_right mean (by positivity)))
  have each (b) : (bias (law (project u X)) b - bias ν b) ^ 2 ≤
      (if b = a then δ ^ 2 / 2 else 0) + c b * (survives a u * survives b u) := by
    by_cases zero : b = 0
    · simp [zero, bias_zero, c, ha.symm]
    by_cases eq : b = a
    · simpa [eq, c, bias_project, survives_eq, h.1] using same
    · by_cases kept : Survives b u <;> simp [zero, eq, c, bias_project, single b zero eq, survives_eq, h.1, kept]
  refine (sum_le_sum fun b _ => each b).trans ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ a)]
  linarith [show others u < δ ^ 2 / 2 from light]

end LearningDnf.NoisyParities

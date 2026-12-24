import PlantedClique.Examples.Sums
import Shared.Probability.Fourier.LowDegree
import Shared.Probability.Fourier.Degree

/-!
# Sums that can be computed are not hard

A circuit can add up a signed count or a contraction term by term. So no pattern or network of fixed size is hard at
every exponent, and the circuits in the two definitions of hardness are able to correlate with these sums.
-/

noncomputable section

namespace PlantedClique.Examples

open Complexity Finset MeasureTheory

variable {v k m : ℕ}

/-! ## Signed counts -/

/-- No pattern is hard at every exponent, because a circuit can add up the count term by term. So in Theorem 10.9 the
number of nodes has to grow with the exponent. -/
theorem counting_is_possible (hv : 1 ≤ v) : ∃ C : ℕ, ∀ m ≥ 2, ∀ H : Pattern v, ¬H.IsHard C m := by
  obtain ⟨C, size⟩ : ∃ C, ∀ m, 2 ≤ m →
      17 * (m ^ (v + 1) * (((v + 1) * (v + 1) * (0 + 1) + 3) * 4) + 1 + 2) ^ 4 + 1 + m ^ (v + 1) ≤ m ^ C := by
    apply Exists.intro
    intro m large
    poly_size
  refine ⟨C, fun m large H hard => ?_⟩
  have two : (2 : ℝ) ≤ m := by exact_mod_cast large
  let count (z : H.edges → Fin m → Fin m → Bool) : ℝ := H.count fun e i j => sign (z e i j)
  -- A circuit finds the sign of the count.
  have edges : Fintype.card H.edges ≤ (v + 1) * (v + 1) := by simpa using H.edges.card_le_univ
  have easy : CliqueToHypergraph.EasyReal (m ^ (v + 1) * (((v + 1) * (v + 1) * (0 + 1) + 3) * 4)) count :=
    .mono (.div_const _ (.sum univ fun i => .prod_sgn univ fun e =>
      CliqueToHypergraph.localCirc_wires ((IsProj.apply _).comp ((IsProj.apply _).comp (.apply e)))))
      (by simp only [Fintype.card_fun, Fintype.card_fin]; gcongr)
  have circuit := CliqueToHypergraph.easy_iff.1 ((CliqueToHypergraph.EasyReal.const 0).le easy)
  have bound := hard _ (circuit.mono ((Nat.le_add_right _ _).trans (size m large)))
  have absolute (x : ℝ) : sign (decide (0 ≤ x)) * x = |x| := by
    by_cases h : 0 ≤ x
    · simp [sign, h, abs_of_nonneg h]
    · simp [sign, h, abs_of_neg (not_le.1 h)]
  simp only [count, absolute] at bound
  -- The count has mean square 1 and is at most the root of the number of terms, so it is not small on average.
  have root : 0 < √((m : ℝ) ^ (v + 1)) := by positivity
  have largest (z) : |count z| ≤ √((m : ℝ) ^ (v + 1)) := by
    have term (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
    simp only [count, Pattern.count]
    grw [abs_div, abs_of_pos root, div_le_iff₀ root, Real.mul_self_sqrt (by positivity), abs_sum_le_sum_abs]
    simp [abs_prod, term]
  have mean : 1 ≤ √((m : ℝ) ^ (v + 1)) * (unif _).ex fun z => |count z| := by
    rw [← count_mean_square H hv (by omega : 1 ≤ m), ← Law.ex_const_mul]
    exact Law.ex_mono _ fun z => by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (largest z) (abs_nonneg _)
  have small : √((m : ℝ) ^ (v + 1)) < (m : ℝ) ^ C := by
    have one : (1 : ℝ) ≤ (m : ℝ) ^ (v + 1) := one_le_pow₀ (by linarith)
    have less : m ^ (v + 1) < m ^ C := lt_of_lt_of_le (by omega) (size m large)
    exact (Real.sqrt_le_self_iff.2 (.inr one)).trans_lt (by exact_mod_cast less)
  grw [le_of_abs_le bound, mul_one_div, one_le_div (by positivity)] at mean
  exact mean.not_gt small

/-! ## Contractions -/

section

open CliqueToHypergraph Filter

/-- The signs of Gaussians are uniform, and independent of their magnitudes. -/
private theorem integral_split_signs {I : Type} [Fintype I] (G : (I → Bool) → ℝ) {φ : (I → ℝ) → ℝ}
    (whole : Integrable (fun z => G (fun x => 0 ≤ z x) * φ z) (stdGaussian I))
    (parts : ∀ y : I → Bool, Integrable (fun a => φ fun x => |a x| * sgn (y x)) (stdGaussian I)) :
    ∫ z, G (fun x => 0 ≤ z x) * φ z ∂stdGaussian I
      = (unif (I → Bool)).ex fun y => G y * ∫ a, (φ fun x => |a x| * sgn (y x)) ∂stdGaussian I := by
  let F (z : I → ℝ) : ℝ := G (fun x => 0 ≤ z x) * φ z
  have same (y : I → Bool) : MeasurePreserving (fun a i => a i * sgn (y i)) (stdGaussian I) (stdGaussian I) :=
    measurePreserving_pi _ _ fun i =>
      ⟨measurable_mul_const (sgn (y i)), by simp [ProbabilityTheory.gaussianReal_map_mul_const]⟩
  have integral (y : I → Bool) : ∫ a, (F fun i => a i * sgn (y i)) ∂stdGaussian I = ∫ z, F z ∂stdGaussian I :=
    (same y).hasLaw.integral_comp whole.1
  have given (a : I → ℝ) (nonzero : ∀ x, a x ≠ 0) : ((unif (I → Bool)).ex fun y => F fun i => a i * sgn (y i))
      = (unif (I → Bool)).ex fun y => G y * φ fun x => |a x| * sgn (y x) := by
    have undo : ∀ t b : Bool, (t == (t == b)) = b := by decide
    have flip : Function.Involutive fun (y : I → Bool) x => decide (0 ≤ a x) == y x :=
      fun y => funext fun _ => undo _ _
    have entry (x) (b : Bool) : a x * sgn (decide (0 ≤ a x) == b) = |a x| * sgn b := by
      rcases le_or_gt 0 (a x) with h | h
      · cases b <;> simp [h, abs_of_nonneg h]
      · cases b <;> simp [h.not_ge, abs_of_neg h]
    have bit (x) (b : Bool) : decide (0 ≤ |a x| * sgn b) = b := by cases b <;> simp [nonzero x]
    rw [← ex_unif_comp (law_bijective flip.bijective)]
    simp only [F, entry, bit]
  calc ∫ z, F z ∂stdGaussian I
      = (unif (I → Bool)).ex fun y => ∫ a, (F fun i => a i * sgn (y i)) ∂stdGaussian I := by simp [integral]
    _ = ∫ a, ((unif (I → Bool)).ex fun y => F fun i => a i * sgn (y i)) ∂stdGaussian I :=
        (gaussian I).law_ex_comm _ fun y _ => (same y).integrable_comp_of_integrable whole
    _ = ∫ a, ((unif (I → Bool)).ex fun y => G y * φ fun x => |a x| * sgn (y x)) ∂stdGaussian I :=
        integral_congr_ae ((ae_all_iff.2 fun x => Measure.ae_eval_ne (fun _ => stdNormal) x 0).mono given)
    _ = (unif (I → Bool)).ex fun y => ∫ a, (G y * φ fun x => |a x| * sgn (y x)) ∂stdGaussian I :=
        ((gaussian I).law_ex_comm _ fun y _ => (parts y).const_mul _).symm
    _ = _ := by simp only [integral_const_mul]

/-- Averaging over the magnitudes costs the factor `E |g|` at each node. -/
private theorem integral_magnitudes (H : Network k) (s : Fin k × Triple m → ℝ) :
    ∫ a, (H.contraction fun x => |a x| * s x) ∂stdGaussian _ = (2 / √(2 * Real.pi)) ^ k * H.contraction s := by
  have term (c : Fin k → Triple m) : ∫ a, ∏ u, |a (u, c u)| * s (u, c u) ∂stdGaussian (Fin k × Triple m)
      = ∏ u, 2 / √(2 * Real.pi) * s (u, c u) := by
    rw [stdGaussian, ← Measure.pi_map_uncurry, integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
    refine (integral_fintype_prod_eq_prod (μ := fun _ : Fin k => stdGaussian (Triple m))
      fun u z => |z (c u)| * s (u, c u)).trans (prod_congr rfl fun u _ => ?_)
    rw [integral_mul_const, integral_eval_stdGaussian (c u) (f := fun x => |x|) (by fun_prop), integral_abs_stdNormal]
  rw [← H.contraction_const_mul]
  simp only [Network.contraction, ← sum_filter, integral_div]
  rw [integral_finsetSum _ fun _ _ => by integrable_by_growth]
  simp only [term]

/-- On uniform signs, a contraction is not small on average, by Bonami's lemma. -/
private theorem one_le_ex_abs (H : Network k) (hm : 1 ≤ m) :
    1 ≤ 3 ^ k * (unif (Fin k × Triple m → Bool)).ex fun y => |H.contraction fun x => sgn (y x)| := by
  have degree : Cube.DegreeLE (fun y : Fin k × Triple m → Bool => H.contraction fun x => sgn (y x)) k := by
    simp only [Network.contraction, ← sum_filter]
    exact .div_const (.sum fun c _ => .mono (.prod fun u _ => Cube.degreeLE_apply sgn (u, c u)) (by simp)) _
  have terms (i i' : H.Edge → Fin m) : ((unif (Fin k × Triple m → Bool)).ex fun y =>
      ∏ u, sgn (y (u, fun d => i (H.edge u d))) * sgn (y (u, fun d => i' (H.edge u d)))) = if i = i' then 1 else 0 := by
    split_ifs with same
    · simp [same]
    obtain ⟨e, differ⟩ := Function.ne_iff.1 same
    obtain ⟨u, d, rfl⟩ := H.exists_leg e
    -- Negating the entry that only the first term reads at this node negates the product.
    let q : Fin k × Triple m := (u, fun d => i (H.edge u d))
    have other : (fun d => i' (H.edge u d)) ≠ q.2 := fun same => differ (congrFun same d).symm
    have flip : Function.Involutive fun (y : Fin k × Triple m → Bool) x => if x = q then !y x else y x :=
      fun y => funext fun x => by dsimp only; split_ifs <;> simp
    have := ex_unif_comp (law_bijective flip.bijective) fun y =>
      ∏ u, sgn (y (u, fun d => i (H.edge u d))) * sgn (y (u, fun d => i' (H.edge u d)))
    have negated (y : Fin k × Triple m → Bool) :
        ∏ w, sgn (if (w, fun d => i (H.edge w d)) = q then !y (w, fun d => i (H.edge w d))
            else y (w, fun d => i (H.edge w d))) *
          sgn (if (w, fun d => i' (H.edge w d)) = q then !y (w, fun d => i' (H.edge w d))
            else y (w, fun d => i' (H.edge w d)))
        = -∏ w, sgn (y (w, fun d => i (H.edge w d))) * sgn (y (w, fun d => i' (H.edge w d))) := by
      rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ _ (mem_univ u), ← neg_mul, ite_eq_left rfl,
        ite_eq_right fun same => other (congrArg Prod.snd same), sgn_not, neg_mul (sgn _)]
      refine congrArg _ (prod_congr rfl fun w mem => ?_)
      have elsewhere (c) : (w, c) ≠ q := fun same => ne_of_mem_erase mem (congrArg Prod.fst same)
      rw [ite_eq_right (elsewhere _), ite_eq_right (elsewhere _)]
    simp only [negated, Law.ex_neg] at this
    linarith
  have square : ((unif (Fin k × Triple m → Bool)).ex fun y => (H.contraction fun x => sgn (y x)) ^ 2) = 1 := by
    simp only [H.contraction_eq, div_pow, Law.ex_div_const]
    rw [pow_right_comm, Real.sq_sqrt m.cast_nonneg, div_eq_one_iff_eq (by positivity)]
    simp only [placementSum, sq, sum_mul_sum, ← prod_mul_distrib, Law.ex_sum, terms]
    simp
  have bonami := degree.ex_sq_le_ex_abs_sq
  rw [square, show (9 : ℝ) = 3 ^ 2 by norm_num, pow_right_comm, ← mul_pow] at bonami
  exact (one_le_sq_iff₀ (mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => abs_nonneg _))).1 bonami

/-- Writing one of two fixed values takes one gate more than choosing between them. -/
private theorem hasCirc_choose {X Y : Type} [Bits X] [Bits Y] {g : X → Bool} {s : ℕ} (h : HasCirc g s) (a b : Y) :
    HasCirc (fun x => if g x then a else b) (s + 1) := by
  obtain ⟨n, le, S, gates, out⟩ := h
  have wire := out ()
  refine ⟨n + 1, by omega, _, .gate (fun p _ => p + 1) gates wire wire, fun j => ?_⟩
  have constant (c : F2) : (fun _ : X => c) ∈ S := gates.subset (.inr ⟨c, rfl⟩)
  rcases F2.eq_zero_or_one (bit j a) with ha | ha <;> rcases F2.eq_zero_or_one (bit j b) with hb | hb
  · exact .inr (by simpa only [apply_ite (bit j), ha, hb, ite_self] using constant 0)
  · refine .inl (funext fun x => ?_)
    rw [apply_ite (bit j), ha, hb]
    cases g x <;> decide
  · simp only [apply_ite (bit j), ha, hb]
    exact .inr wire
  · exact .inr (by simpa only [apply_ite (bit j), ha, hb, ite_self] using constant 1)

/-- No network is hard at every exponent, because a circuit can contract the signs of the entries term by term. So in
Lemma 14.10 the number of nodes has to grow with the exponent. -/
theorem contracting_is_possible (k : ℕ) : ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ H : Network k, ¬H.IsHard C m := by
  obtain ⟨C, size⟩ : ∃ C, ∀ m, 2 ≤ m →
      17 * ((m ^ 3) ^ k * ((k * (0 + 1 + 1) + 3) * 4) + 1 + 2) ^ 4 + 1 + 1 ≤ m ^ C := by
    apply Exists.intro
    intro m large
    poly_size
  have pos : 0 < (2 / √(2 * Real.pi)) ^ k / 3 ^ k := by positivity
  have small : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) < (2 / √(2 * Real.pi)) ^ k / 3 ^ k :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const pos
  refine ⟨C, ?_⟩
  filter_upwards [small, eventually_ge_atTop 2] with m small large H hard
  let guess (y : Fin k × Triple m → Bool) : Bool := 0 ≤ H.contraction fun x => sgn (y x)
  -- A circuit reads the sign of each entry, and writes the sign of the contraction of these signs.
  have easy : EasyReal ((m ^ 3) ^ k * ((k * (0 + 1 + 1) + 3) * 4))
      fun w : Fin k × Triple m → Numeral (m ^ C) => H.contraction fun x => sgn !(w x).1 := by
    simp only [Network.contraction, ← sum_filter]
    exact .mono (.div_const _ (.sum _ fun c => .prod_sgn univ fun u =>
      localCirc_not (localCirc_wires (IsProj.id.fst.comp (.apply (u, c u)))))) (by simp)
  have circuit : HasRealCirc (fun z (_ : Unit) => sgn (guess fun x => 0 ≤ z x)) (m ^ C) := by
    refine ⟨_, (hasCirc_choose (easy_iff.1 ((EasyReal.const 0).le easy)) (fun _ => digits (m ^ C) 1)
      fun _ => digits (m ^ C) (-1)).mono (size m large), fun z _ => ?_⟩
    have range : (1 : ℤ) < 2 ^ m ^ C := one_lt_pow₀ one_lt_two (by positivity)
    have plus : value (digits (m ^ C) 1) = 1 := by simpa using value_digits_intCast (n := 1) range
    have minus : value (digits (m ^ C) (-1)) = -1 := by simpa using value_digits_intCast (n := -1) range
    have reads (x) : (!(digits (m ^ C) (z x)).1) = decide (0 ≤ z x) := by simp [digits, ← not_lt]
    simp only [reads, guess]
    cases decide (0 ≤ H.contraction fun x => sgn (decide (0 ≤ z x))) <;> simp [plus, minus]
  have bound := hard _ circuit fun _ => (abs_sgn _).le
  -- Its correlation with the contraction is a constant.
  rw [integral_split_signs (fun y => sgn (guess y))
    (H.integrable_mul_contraction (circuit.measurable.eval (a := ())) fun _ => (abs_sgn _).le)
    fun y => by simp only [Network.contraction, ← sum_filter]; integrable_by_growth] at bound
  have absolute (x : ℝ) : sgn (decide (0 ≤ x)) * x = |x| := by
    rcases le_or_gt 0 x with h | h
    · simp [h, abs_of_nonneg h]
    · simp [h.not_ge, abs_of_neg h]
  simp only [integral_magnitudes, mul_left_comm (sgn _), guess, absolute, Law.ex_const_mul] at bound
  have mean := one_le_ex_abs H (by omega : 1 ≤ m)
  rw [← div_le_iff₀' (by positivity)] at mean
  grw [← le_abs_self, ← mean, mul_one_div] at bound
  exact bound.not_gt small

end

end PlantedClique.Examples

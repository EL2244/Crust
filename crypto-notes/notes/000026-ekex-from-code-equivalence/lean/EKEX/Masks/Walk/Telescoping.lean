import EKEX.Masks.Walk.Smoothing
import EKEX.Masks.Walk.WrongCoordinate
import EKEX.Masks.Distinguishers

/-! # One test for coordinates covers the whole walk

The change of a function along the walk is a sum of changes in single steps. Each compares a rightly matched coordinate with a
wrongly matched one. Although the sum has thousands of terms, a rare set of codes contributes little to it, since the walk
forgets its first step. -/

noncomputable section
namespace EKEX.Masks
open Geometry
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {U V : Code p I} {h t : ℕ} {ψ : Code p I → ℝ}

/-- The total difference that it makes to the first `t` codes of the walk whether it starts from `U` or from `V`. -/
def drop (ψ : Code p I → ℝ) (t : ℕ) (U V : Code p I) : ℝ := ∑ i ∈ Finset.range t, (walk^[i] ψ U - walk^[i] ψ V)

theorem drop_eq : drop ψ t U V = ψ U - walk^[t] ψ U + ∑ i ∈ Finset.range t, (walk (walk^[i] ψ) U - walk^[i] ψ V) := by
  induction t with
  | zero => simp [drop]
  | succ t ih => rw [drop, Finset.sum_range_succ, ← drop, ih, Finset.sum_range_succ, Function.iterate_succ_apply']; ring

theorem ex_drop : ((unif (I → ZMod p)).ex fun x => drop ψ t U (step x U)) = ψ U - walk^[t] ψ U := by
  simp only [drop_eq, Law.ex_add, Law.ex_sum, Law.ex_sub, Law.ex_const]
  exact add_eq_left.2 (Finset.sum_eq_zero fun _ _ => sub_self _)

/-- A set of first steps contributes at most a few times its probability, however many terms the sum has. -/
theorem drop_on_event (s : SelfOrthogonal h U) (large : 100 ≤ h) (bounded : InUnit ψ) (short : t ≤ 2 ^ 14)
    (E : (I → ZMod p) → Prop) [DecidablePred E] :
    ((unif _).ex fun x => (if E x then 1 else 0) * |drop ψ t U (step x U)|) ≤ 5.7 * (unif _).pr E + 3.6 / 10 ^ 7 := by
  let term (i : ℕ) : ℝ := (unif _).ex fun x => (if E x then 1 else 0) * |walk (walk^[i] ψ) U - walk^[i] ψ (step x U)|
  have P0 := (unif _).pr_nonneg E
  have early (i) : term i ≤ (unif _).pr E := by
    rw [Law.pr_eq]
    exact Law.ex_mono _ fun x => mul_le_of_le_one_right (by positivity)
      (abs_sub_le_one (InUnit.ex (fun _ => bounded.walk i _) _) (bounded.walk i _))
  have late (i) {a b : ℝ} (pos : 0 < a) (le : 1 / 36 ^ i + 1 / 2 ^ 100 ≤ 4 * a * b) : term i ≤ a * (unif _).pr E + b := by
    have : 4 * a * term i ≤ 4 * a ^ 2 * (unif _).pr E + (unif _).variance fun x => walk^[i] ψ (step x U) := by
      rw [Law.pr_eq, Law.variance, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
      refine Law.ex_mono _ fun x => ?_
      rw [← walk, ← sq_abs (_ - _), abs_sub_comm]
      generalize |walk^[i] ψ (step x U) - walk (walk^[i] ψ) U| = d
      split_ifs <;> nlinarith only [sq_nonneg (d - 2 * a), sq_nonneg d]
    exact le_of_mul_le_mul_left (by linarith [variance_first_step s large bounded i]) pos
  have total (n : ℕ) : ∑ i ∈ Finset.range (4 + n), term i ≤
      (4 + 0.6 * (1 - 1 / 6 ^ n) + n / 2 ^ 20) * (unif _).pr E + 0.6 / 6 ^ 8 * (1 - 1 / 6 ^ n) + n / 2 ^ 82 := by
    induction n with
    | zero => exact (Finset.sum_le_sum fun i _ => early i).trans (by simp)
    | succ n ih =>
      have w0 : (0 : ℝ) < 1 / 6 ^ n := by positivity
      have square : (1 : ℝ) / 36 ^ (4 + n) = (1 / 6 ^ n) ^ 2 / 6 ^ 8 := by
        rw [pow_add, show (36 : ℝ) ^ n = 6 ^ n * 6 ^ n by rw [← mul_pow]; norm_num]; field_simp; norm_num
      have := late (4 + n) (a := 1 / 6 ^ n / 2 + 1 / 2 ^ 20) (b := 1 / 6 ^ n / (2 * 6 ^ 8) + 1 / 2 ^ 82) (by positivity)
        (by rw [square]; generalize (1 : ℝ) / 6 ^ n = w at w0; linarith only [w0])
      rw [← add_assoc, Finset.sum_range_succ, pow_succ (6 : ℝ) n, ← div_div, Nat.cast_succ]
      generalize (1 : ℝ) / 6 ^ n = w at this ih
      linarith only [this, ih]
  have split : ((unif _).ex fun x => (if E x then 1 else 0) * |drop ψ t U (step x U)|) ≤
      (unif _).pr E + ∑ i ∈ Finset.range (4 + t), term i := by
    rw [Law.pr_eq, ← Law.ex_sum, ← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    rw [← Finset.mul_sum, ← mul_one_add, drop_eq]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_sub_le_one (bounded U) (bounded.walk t U))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ => abs_nonneg _)))) (by positivity)
  have w0 : (0 : ℝ) ≤ 1 / 6 ^ t := by positivity
  have few : (t : ℝ) ≤ 2 ^ 14 := by exact_mod_cast short
  have last := total t
  generalize (1 : ℝ) / 6 ^ t = w at w0 last
  linarith only [split, last, w0, few, P0, mul_nonneg w0 P0, mul_le_mul_of_nonneg_right few P0]

/-- **Telescoping.** If the average drop at a wrong coordinate is mostly small, then `t` steps of the walk go unnoticed. -/
theorem walk_unnoticed {r : Code p I → Code p I → ℝ} {c q ε : ℝ} {o : I} (even : 2 * h ≤ Fintype.card I) (large : 100 ≤ h)
    (bounded : ∀ U, InUnit (r U)) (c0 : 0 ≤ c) (pos : 0 < t) (short : t ≤ 2 ^ 14)
    (small : MostlySmall (randomCode p (Fin 2 ⊕ I) (h + 1))
      (fun Y => c / t * drop (r (reduced Y)) t (reduced Y) (misreduced o Y)) 1 q ε) :
    c * |(randomCode p I h).ex fun U => r U U - walk^[t] (r U) U| ≤ c * (5.7 * q + 3.7 / 10 ^ 7) + t * ε := by
  classical
  have t0 : (0 : ℝ) < t := by exact_mod_cast pos
  have scale : 0 ≤ c / t := by positivity
  let size (x : Code p I × Code p I) : ℝ := |c / t * drop (r x.1) t x.1 x.2|
  have size_le (x) : size x ≤ c := by
    have : |drop (r x.1) t x.1 x.2| ≤ t := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => abs_sub_le_one ((bounded _).walk i _) ((bounded _).walk i _)).trans (by simp))
    simp only [size, abs_mul, abs_of_nonneg scale]
    exact (mul_le_mul_of_nonneg_left this scale).trans_eq (div_mul_cancel₀ _ t0.ne')
  obtain ⟨X, X0, rare, mean⟩ := small _ (fun _ => abs_nonneg _) (fun _ => le_rfl) (Law.pr_le_one _ _)
  have close := close_misreduced (p := p) even (by omega) o
  have rare' : ((randomCode p I h).ex fun U => (unif _).pr fun x => X < size (U, step x U)) ≤ q + (tiny + tiny) :=
    (close.symm.pr_le fun x => X < size x).trans (add_le_add rare le_rfl)
  have mean' : ((randomCode p I h).ex fun U => (unif _).ex fun x => min (size (U, step x U)) X) ≤ ε + (c - 0) * (tiny + tiny) :=
    (sub_le_iff_le_add'.1 ((le_abs_self _).trans (close.symm.abs_ex_sub_le_mul (φ := fun x => min (size x) X)
      (fun _ => le_min (abs_nonneg _) X0) fun x => (min_le_left _ _).trans (size_le x)))).trans (add_le_add mean le_rfl)
  have each : ∀ U ∈ (randomCode p I h).support, c / t * |r U U - walk^[t] (r U) U| ≤
      c / t * (5.7 * ((unif _).pr fun x => X < size (U, step x U)) + 3.6 / 10 ^ 7) + (unif _).ex fun x => min (size (U, step x U)) X := by
    intro U m
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
      (drop_on_event ((mem_support_randomCode even).1 m) large (bounded U) short _) scale) le_rfl)
    rw [← ex_drop, ← Law.ex_const_mul, ← Law.ex_add]
    refine (mul_le_mul_of_nonneg_left (Law.abs_ex_le _ _) scale).trans ((Law.ex_const_mul _ _ _).symm.trans_le (Law.ex_mono _ fun x => ?_))
    split_ifs with high
    · rw [one_mul]; exact le_add_of_nonneg_right (le_min (abs_nonneg _) X0)
    · rw [min_eq_left (not_lt.1 high)]; simp only [size, abs_mul, abs_of_nonneg scale, zero_mul, mul_zero, zero_add, le_rfl]
  have all := Law.ex_mono_support _ each
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const] at all
  replace all := (mul_le_mul_of_nonneg_left (Law.abs_ex_le _ _) scale).trans (all.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left rare' (by norm_num)) le_rfl) scale) mean'))
  replace all := mul_le_mul_of_nonneg_left all t0.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ t0.ne'] at all
  have little : tiny ≤ 1 / 2 ^ 200 := by norm_num [tiny, negligible]
  have few : t * tiny ≤ 2 ^ 14 * (1 / 2 ^ 200) := mul_le_mul (by exact_mod_cast short) little tiny_pos.le (by norm_num)
  linarith only [all, c0, mul_le_mul_of_nonneg_left little c0, mul_le_mul_of_nonneg_left few c0]

end EKEX.Masks

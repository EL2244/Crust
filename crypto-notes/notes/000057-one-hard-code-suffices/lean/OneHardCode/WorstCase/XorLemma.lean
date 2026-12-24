import OneHardCode.WorstCase.RandomCircuits

/-!
# From a tiny correlation with sums of bits to most single bits

A circuit is given `m` random positions of an unknown string `s`, each with a random coefficient, and its output is slightly
correlated with that sum of bits of `s`. Then almost all bits of `s` can be predicted from `m` guessed ones.

Fix the positions one at a time. The two values of the bit at the next position split the mean square of the circuit's bias
between them, and we predict the value with the larger part. If many predictions are wrong, the root mean square shrinks by a
constant factor on average. That cannot happen `m` times, because it bounds the correlation. This potential replaces the short
lists and relative entropies in Steps 2 to 4 of the paper's Lemma 20.5.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Fintype

variable {I X : Type} [Fintype I] [Nonempty I] [AddCommGroup X] {m n size : ℕ} {r θ : ℝ}

/-- The correlation of `F` with the sum of bits of `s` that its argument names. -/
def correlation (F : (Fin m → I × F2) → ℝ) (s : I → F2) : ℝ := (unif _).ex fun x => F x * bitSign (∑ k, (x k).2 * s (x k).1)

/-- The mean square of `F`. -/
def energy (F : (Fin m → I × F2) → ℝ) : ℝ := (unif _).ex fun x => F x ^ 2

/-- What is left of `F` if the first position is `i` and its bit is `z`. -/
def restrict (F : (Fin (m + 1) → I × F2) → ℝ) (i : I) (z : F2) (x : Fin m → I × F2) : ℝ :=
  (unif F2).ex fun c => F (Fin.cons (i, c) x) * bitSign (c * z)

/-- The energy that the two values of the bit at `i` split between them. -/
def energyAt (F : (Fin (m + 1) → I × F2) → ℝ) (i : I) : ℝ :=
  (unif (Fin m → I × F2)).ex fun x => (unif F2).ex fun c => F (Fin.cons (i, c) x) ^ 2

/-- How much more of it the value 0 gets than the value 1. A circuit can estimate this by running `F` twice. -/
def vote (F : (Fin (m + 1) → I × F2) → ℝ) (i : I) : ℝ :=
  (unif (Fin m → I × F2)).ex fun x => F (Fin.cons (i, 0) x) * F (Fin.cons (i, 1) x)

theorem ex_cons (φ : (Fin (m + 1) → I × F2) → ℝ) :
    (unif _).ex φ = (unif I).ex fun i => (unif (Fin m → I × F2)).ex fun x => (unif F2).ex fun c => φ (Fin.cons (i, c) x) := by
  rw [← law_id, law_finCons, Law.ex_bind, ex_unif_pair]
  exact Law.ex_congr _ fun i => Law.ex_comm (unif F2) (unif (Fin m → I × F2)) fun c x => φ (Fin.cons (i, c) x)

theorem correlation_succ (F : (Fin (m + 1) → I × F2) → ℝ) (s : I → F2) :
    correlation F s = (unif I).ex fun i => correlation (restrict F i (s i)) s := by
  rw [correlation, ex_cons]
  simp only [correlation, restrict, ← Law.ex_mul_const, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bitSign_add, mul_assoc]

theorem energy_nonneg (F : (Fin m → I × F2) → ℝ) : 0 ≤ energy F := Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem energy_restrict (F : (Fin (m + 1) → I × F2) → ℝ) (i : I) (z : F2) :
    energy (restrict F i z) = (energyAt F i + bitSign z * vote F i) / 2 := by
  rw [energyAt, vote, ← Law.ex_const_mul, ← Law.ex_add, ← Law.ex_div_const]
  refine Law.ex_congr _ fun x => ?_
  rcases F2.eq_zero_or_one z with rfl | rfl <;>
    simp only [restrict, ex_unif_F2, mul_zero, mul_one, bitSign_zero, bitSign_one] <;> ring

theorem energy_restrict_le (F : (Fin (m + 1) → I × F2) → ℝ) (i : I) (z : F2) : energy (restrict F i z) ≤ energyAt F i := by
  have other := (energy_restrict F i (z + 1)).symm.trans_ge (energy_nonneg _)
  rw [bitSign_add, bitSign_one] at other
  linarith [energy_restrict F i z]

/-- At a wrong prediction the true bit gets at most half of the energy. So if many predictions are wrong, the root of the energy
shrinks, by the Cauchy–Schwarz inequality. -/
theorem energy_shrinks (F : (Fin (m + 1) → I × F2) → ℝ) {s guess : I → F2} (r0 : 0 ≤ r) (r1 : r ≤ 1) (θ0 : 0 ≤ θ)
    (follows : ∀ i, -θ ^ 2 ≤ bitSign (guess i) * vote F i) (wrong : 2 * (1 - r ^ 2) ≤ (unif I).pr fun i => guess i ≠ s i) :
    ((unif I).ex fun i => √(energy (restrict F i (s i)))) ≤ r * √(energy F) + θ := by
  have nonneg (i) : 0 ≤ energyAt F i + θ ^ 2 := add_nonneg ((energy_nonneg _).trans (energy_restrict_le F i 0)) (sq_nonneg θ)
  let share (i : I) : ℝ := if guess i ≠ s i then 1 / 2 else 1
  have share0 (i) : 0 ≤ share i := by unfold share; split_ifs <;> norm_num
  have each (i) : √(energy (restrict F i (s i))) ≤ √(energyAt F i + θ ^ 2) * √(share i) := by
    rw [← Real.sqrt_mul (nonneg i)]
    refine Real.sqrt_le_sqrt ?_
    unfold share
    split_ifs with ne
    · rw [energy_restrict, ← F2.add_one_eq_of_ne ne.symm, bitSign_add, bitSign_one]
      linarith [follows i]
    · linarith [energy_restrict_le F i (s i), sq_nonneg θ]
  refine (Law.ex_mono _ each).trans ((le_abs_self _).trans
    (abs_le_of_sq_le_sq ((Law.ex_mul_sq_le _ _ _).trans ?_) (by positivity)))
  have mean : (unif I).ex (energyAt F) = energy F := (ex_cons fun x => F x ^ 2).symm
  simp only [Real.sq_sqrt (nonneg _), Real.sq_sqrt (share0 _), Law.ex_add, Law.ex_const, mean]
  refine (mul_le_mul_of_nonneg_left (c := r ^ 2) (by rw [Law.ex_ite]; linarith)
    (add_nonneg (energy_nonneg F) (sq_nonneg θ))).trans ?_
  rw [add_sq, mul_pow, Real.sq_sqrt (energy_nonneg F)]
  linarith [mul_le_of_le_one_right (sq_nonneg θ) (pow_le_one₀ (n := 2) r0 r1), (by positivity : 0 ≤ r * √(energy F) * θ)]

/-- **The XOR lemma,** for functions `F y` that a circuit computes from an input `y`. There is one random predictor for all `y` and
`s`. Whatever correlation exceeds `r ^ m + m θ` gives it a chance of erring on less than a fraction `2 (1 - r²)` of `s`. -/
theorem xor_lemma (r0 : 0 ≤ r) (r1 : r ≤ 1) (θ0 : 0 ≤ θ)
    (sign : ∀ f : X → ℝ, IsBias f (n + n) → ∃ D : X → F2, Ands D size ∧ ∀ y, -θ ^ 2 ≤ bitSign (D y) * f y)
    (F : X → (Fin m → I × F2) → ℝ) (circuits : ∀ x, IsBias (F · x) n) :
    ∃ π : Law (X → I → F2), (∀ P ∈ π.support, ∀ i, Ands (P · i) size) ∧ ∀ y s, correlation (F y) s ≤
      r ^ m * √(energy (F y)) + m * θ + 4 ^ m * π.pr fun P => ((unif I).pr fun i => P y i ≠ s i) < 2 * (1 - r ^ 2) := by
  induction m with
  | zero =>
    refine ⟨.pure fun _ _ => 0, by simpa using Ands.of_affine (.const 0),
      fun y s => le_add_of_le_of_nonneg ?_ (by simpa using Law.pr_nonneg _ _)⟩
    simpa [correlation, energy] using (le_abs_self _).trans (Real.abs_le_sqrt ((unif _).ex_sq_le (F y)))
  | succ m ih =>
    choose D small follows using fun i => sign (fun y => vote (F y) i) (.ex _ fun x => (circuits _).mul (circuits _))
    choose π small' later using fun i z =>
      ih (fun y => restrict (F y) i z) fun x => .ex _ fun c => (circuits _).mul_bitSign _
    -- Either follow the votes now, or guess the bit at one more position and go on.
    refine ⟨(unif Bool).bind fun now => if now then .pure fun y i => D i y else (unif (I × F2)).bind fun c => π c.1 c.2,
      fun P hP => ?_, fun y s => ?_⟩
    · obtain ⟨_ | _, -, hP⟩ := Law.mem_support_bind.1 hP
      · obtain ⟨c, -, hP⟩ := Law.mem_support_bind.1 (show P ∈ ((unif (I × F2)).bind fun c => π c.1 c.2).support from hP)
        exact small' _ _ P hP
      · obtain rfl : P = fun y i => D i y := by simpa using hP
        exact small
    let success (i z) := (π i z).pr fun P => ((unif I).pr fun i => P y i ≠ s i) < 2 * (1 - r ^ 2)
    have guessed : ((unif I).ex fun i => success i (s i)) / 2 ≤ (unif (I × F2)).ex fun c => success c.1 c.2 := by
      rw [ex_unif_pair, ← Law.ex_div_const]
      exact Law.ex_mono _ fun i => le_of_eq_of_le (by simp [mass_unif, div_eq_inv_mul])
        (Law.mass_mul_le_ex _ (φ := success i) (fun _ => Law.pr_nonneg _ _) (s i))
    have nonneg : 0 ≤ (unif (I × F2)).ex fun c => success c.1 c.2 := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
    have four : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    rw [Law.pr_bind, ex_unif_bool, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Law.pr_pure, Law.pr_bind, pow_succ 4]
    split_ifs with good
    · -- The votes are mostly right.
      refine le_add_of_nonneg_of_le (by positivity)
        (le_trans (b := (1 : ℝ)) (Law.ex_le_const _ fun x => (le_abs_self _).trans ?_) ?_)
      · simpa [abs_mul] using (circuits x).abs_le y
      · linarith [mul_nonneg (zero_le_one.trans four) nonneg]
    · -- Many are wrong, so the energy shrinks.
      rw [correlation_succ]
      refine (Law.ex_mono _ fun i => later i (s i) y s).trans ?_
      rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, pow_succ r m, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (energy_shrinks (F y) r0 r1 θ0 (follows · y) (not_lt.1 good)) (pow_nonneg r0 m),
        mul_le_of_le_one_left θ0 (pow_le_one₀ (n := m) r0 r1), mul_le_mul_of_nonneg_left guessed (zero_le_one.trans four)]

end OneHardCode.WorstCase

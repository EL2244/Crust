import OneWayToHiding.Walk.Detecting

/-! # Finding the input (Theorem 10.4)

The mirror `turn u` makes crucial parts linger, which is a penalty on them. For u = 0 they are free, and for u ≥ 2n + 1 they are
practically forbidden. Each doubling of u raises the minimum by at most a constant times the probability of finding the input. -/

noncomputable section
namespace OneWayToHiding
namespace Walk
open Matrix Shared.Quantum
open scoped RealInnerProductSpace
variable {ι : Type}

/-- The active part of a history, tensored with α |active⟩ + γ |inactive⟩. -/
abbrev along {n : ℕ} (α γ : ℝ) : Module.End ℝ (History ι n) := mix α 0 γ 0

variable [Fintype ι]

theorem inner_along {n : ℕ} (α γ α' γ' : ℝ) (φ φ' : History ι n) :
    ⟪along α γ φ, along α' γ' φ'⟫ = (α * α' + γ * γ') * ⟪along 1 0 φ, along 1 0 φ'⟫ := by
  rw [inner_mix, inner_mix, ← inner_smul_right, mix_mix, mix_mix]
  refine congrArg _ (History.ext fun c z f => ?_)
  cases z <;> simp

theorem norm_along {n : ℕ} (α γ : ℝ) (φ : History ι n) : ‖along α γ φ‖ ^ 2 = (α ^ 2 + γ ^ 2) * ‖along 1 0 φ‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, ← sq] using inner_along α γ α γ φ φ

variable [DecidableEq ι] (s : BlockSetting ι) (n : ℕ) (u : ℝ)

theorem norm_crucialPart_le (Ψ : History ι n) : ‖crucialPart s n Ψ‖ ≤ ‖Ψ‖ := by
  have := real_inner_le_norm Ψ (crucialPart s n (crucialPart s n Ψ))
  rw [← inner_crucialPart, crucialPart_twice, real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg Ψ]

variable [NeZero n]

/-- The crucial part of the solution, the paper's Π f_u, is the active part of this vector. -/
def lingering : History ι n := (1 + u ^ 2 / (2 * n + 1))⁻¹ • crucialPart s n (steady s n (turn u))

/-- The paper's η_u. -/
def caughtAt : ℝ := (1 / (n + 1)) ^ 2 * (1 + u ^ 2) * ‖along 1 0 (lingering s n u)‖ ^ 2

theorem findProb_eq (t : ℕ) : s.findProb n u t = ‖crucialPart s n (orbit s n (turn u) t)‖ ^ 2 := by
  have same := walk_eq_orbit s n (onQubits_reflection u) (isMirror_turn s n u).commute t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  simp only [History.norm_sq, sumClock_succ, crucialPart_apply, crucialAt, lt_irrefl, ite_false, zero_mulVec, normSq_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.1 hi)
  simp only [lingeringMirror, same (.startOf (i + 1)) hi, same (.endOf i) (Nat.lt_of_succ_lt hi), ite_eq_left hi, outcomeProb_eq_normSq,
    Finset.sum_add_distrib]

theorem findProb_nonneg (t : ℕ) : 0 ≤ s.findProb n u t := findProb_eq s n u t ▸ sq_nonneg _

theorem findProb_le_one (t : ℕ) : s.findProb n u t ≤ 1 := by
  grw [findProb_eq, norm_crucialPart_le, (isMirror_turn s n u).norm_orbit, one_pow]

/-! ## The parameter is a penalty -/

/-- An inactive state does not move, so in the steady state it is a fixed multiple of the active state beside it. -/
theorem crucialPart_steady : crucialPart s n (steady s n (turn u)) =
    along (1 + u ^ 2 / (2 * n + 1)) (u - u / (2 * n + 1)) (lingering s n u) := by
  have stays (c f) : crucialPart s n (steady s n (turn u)) c (true, f) =
      (n / (n + 1) : ℝ) • turn u (crucialPart s n (steady s n (turn u))) c (true, f) := by
    rw [← (isMirror_turn s n u).crucialPart_reflect]
    conv_lhs => rw [(isMirror_turn s n u).steady_eq]
    rcases c with (_ | i) | i
    · simp [crucialAt]
    all_goals simp [mulVec_smul]
  rw [lingering]
  generalize crucialPart s n (steady s n (turn u)) = p at stays
  ext1 c z f
  cases z <;> simp only [mix_apply, History.smul_apply, Pi.smul_apply, ite_true, Bool.false_eq_true, ite_false] at stays ⊢
  · match_scalars <;> field
  · have scaled := congrArg (((n + 1) * (1 + u ^ 2) / (2 * n + 1 + u ^ 2) : ℝ) • ·) (sub_eq_zero.2 (stays c f))
    simp only [smul_zero] at scaled
    refine sub_eq_zero.1 (Eq.trans ?_ scaled)
    match_scalars <;> field

theorem turn_crucialPart_steady : turn u (crucialPart s n (steady s n (turn u))) =
    along (1 - u ^ 2 / (2 * n + 1)) (u + u / (2 * n + 1)) (lingering s n u) := by
  rw [crucialPart_steady]
  ext1 c z f
  cases z <;> simp only [mix_apply, ite_true, Bool.false_eq_true, ite_false] <;> match_scalars <;> field

theorem caughtAt_le : caughtAt s n u ≤ amplitudeAverage n (s.findProb n u) := by
  have sum := (isMirror_turn s n u).hasSum_steady.map (crucialPart s n) (crucialPart s n).continuous_of_finiteDimensional
  simp only [Function.comp_def, map_smul] at sum
  refine le_trans ?_ (norm_le_amplitudeAverage (findProb_eq s n u) (findProb_le_one s n u) sum)
  rw [crucialPart_steady, norm_along, caughtAt, mul_assoc]
  gcongr _ * (?_ * _)
  simp only [div_eq_mul_inv]
  linarith [sq_nonneg (u ^ 2 * (2 * n + 1 : ℝ)⁻¹), sq_nonneg (u * (2 * n + 1 : ℝ)⁻¹)]

/-! ## Doubling the parameter -/

theorem minimum_turn_sub (u' : ℝ) : minimum s n (turn u') - minimum s n (turn u) =
    (1 / (n + 1)) ^ 2 * (u' ^ 2 - u ^ 2) * ⟪along 1 0 (lingering s n u), along 1 0 (lingering s n u')⟫ := by
  refine ((problem s n).minimum_sub (isMirror_turn s n u).isReflection_reflect (isMirror_turn s n u').isReflection_reflect).trans ?_
  rw [← steady, ← steady, reflect_sub_reflect, ← crucialPart_twice, ← crucialPart_mix, ← crucialPart_mix _ _ (crucialPart s n _),
    ← map_sub, ← inner_crucialPart, inner_sub_right, ← (isReflection_turn u').symm, turn_crucialPart_steady,
    turn_crucialPart_steady, crucialPart_steady, crucialPart_steady, inner_along, inner_along (1 - _), real_inner_comm, problem_r]
  field

theorem minimum_double {u u' : ℝ} (le : u ^ 2 ≤ u' ^ 2) (near : 1 + u' ^ 2 ≤ 4 * (1 + u ^ 2)) :
    minimum s n (turn u') - minimum s n (turn u) ≤ 3 / 4 * (caughtAt s n u + caughtAt s n u') := by
  rw [minimum_turn_sub, caughtAt, caughtAt]
  generalize along 1 0 (lingering s n u) = φ, along 1 0 (lingering s n u') = φ'
  have pos : 0 < 1 + u ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c, u' ^ 2 = u ^ 2 + 3 / 2 * c * (1 + u ^ 2) := ⟨2 / 3 * (u' ^ 2 - u ^ 2) / (1 + u ^ 2), by field⟩
  rw [hc] at le near ⊢
  have range : c ^ 2 ≤ 1 + 3 / 2 * c := by
    have : 0 ≤ c ∧ c ≤ 2 := ⟨by nlinarith only [le, pos], by nlinarith only [near, pos]⟩
    nlinarith only [this.1, this.2]
  have square : 0 ≤ ‖φ‖ ^ 2 - 2 * (c * ⟪φ, φ'⟫) + (1 + 3 / 2 * c) * ‖φ'‖ ^ 2 := by
    grw [← range]
    simpa only [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using sq_nonneg ‖φ - c • φ'‖
  linarith [mul_nonneg (mul_nonneg (sq_nonneg (1 / (n + 1) : ℝ)) pos.le) square]

/-- If the penalty is large, deleting the crucial part of the solution costs little,
and gives a history that every oracle allows. -/
theorem minimum_pass_le {O : ℕ → Op ι} (hO : IsOracle s O) (large : 2 * n + 1 ≤ u) :
    minimum s n (pass s n O) ≤ minimum s n (turn u) + 2 * caughtAt s n u := by
  have hM := isMirror_turn s n u
  set f := solution s n (turn u)
  have fixed : reflect s n (turn u) (f - crucialPart s n f) = f - crucialPart s n f := by
    rw [map_sub, reflect_eq s n (crucialPart s n f) hO, crucialPart_twice, sub_self, map_zero, zero_add, ← hM.crucialPart_reflect,
      show reflect s n (turn u) f = f from hM.solution_fixed]
  refine ((isMirror_pass s n hO).minimum_le (fixed_of_quiet s n (by simp) fixed _)).trans
    (((problem s n).pythagoras hM.isReflection_reflect fixed).trans_le (add_le_add le_rfl ?_))
  set φ := lingering s n u
  have deleted : f - crucialPart s n f - f = along (-1) 0 φ - along 0 u φ := by
    rw [sub_sub_cancel_left]
    simp only [f, solution_eq, map_smul, map_add, hM.crucialPart_reflect, turn_crucialPart_steady]
    rw [crucialPart_steady]
    ext1 c z x
    cases z <;> simp <;> module
  have still : (problem s n).X (along 0 u φ) = along 0 u φ := by by_entries i x <;> simp
  have apart : ⟪along (-1) 0 φ, along 0 u φ⟫ = 0 := by rw [inner_along]; ring
  have bound := (problem s n).defect_sub_le still apart
  rw [norm_along, norm_along 0, ← deleted] at bound
  refine bound.trans ?_
  have slope : (1 + n / (n + 1) : ℝ) ^ 2 ≤ (1 / (n + 1) * u) ^ 2 := by
    rw [show (1 + n / (n + 1) : ℝ) = 1 / (n + 1) * (2 * n + 1) by field]; gcongr
  have nonneg := sq_nonneg ‖along 1 0 φ‖
  simp only [problem_r, one_sub_damping, caughtAt]
  linarith [mul_le_mul_of_nonneg_right slope nonneg, mul_nonneg (sq_nonneg (1 / (n + 1) : ℝ)) nonneg]

theorem gap_le_find {l : ℕ} (le : n ≤ 2 ^ l) :
    s.gap n ≤ (12 * l + 50) * lingerAverage l fun u => amplitudeAverage n (s.findProb n u) := by
  set P := fun u => amplitudeAverage n (s.findProb n u)
  have caught (u) : caughtAt s n u ≤ P u := caughtAt_le s n u
  have chain (k : ℕ) : minimum s n (turn (2 ^ k)) ≤
      minimum s n (signMirror 1) + (3 / 4 * P 0 + ∑ j ∈ Finset.range k, 3 / 2 * P (2 ^ j) + 3 / 4 * P (2 ^ k)) := by
    induction k with
    | zero =>
      have free : turn (ι := ι) (n := n) 0 = signMirror 1 := by simp [turn]
      have := minimum_double s n (u := 0) (u' := 1) (by norm_num) (by norm_num)
      rw [free] at this
      rw [Finset.sum_range_zero, pow_zero]; linarith [caught 0, caught 1]
    | succ k ih =>
      have four : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
      have := minimum_double s n (u := 2 ^ k) (u' := 2 ^ (k + 1)) (by linarith [sq_nonneg ((2 : ℝ) ^ k)]) (by linarith)
      rw [Finset.sum_range_succ]; linarith [caught (2 ^ k), caught (2 ^ (k + 1))]
  have large : (2 * n + 1 : ℝ) ≤ 2 ^ (l + 2) := by
    exact_mod_cast (by have := NeZero.pos n; rw [pow_add]; omega : 2 * n + 1 ≤ 2 ^ (l + 2))
  rw [lingerAverage]
  set total := 3 / 4 * P 0 + ∑ j ∈ Finset.range (l + 2), 3 / 2 * P (2 ^ j) + 11 / 4 * P (2 ^ (l + 2)) with def_total
  have between := gap_le_of_between s n (high := minimum s n (signMirror 1) + total) fun O hO =>
    ⟨minimum_allowed_le s n hO, by linarith [minimum_pass_le s n _ hO large, chain (l + 2), caught (2 ^ (l + 2))]⟩
  rw [add_sub_cancel_left] at between
  have nonneg : 0 ≤ total := by linarith [show 0 ≤ s.gap n from abs_nonneg _]
  rw [← mul_div_assoc, mul_div_right_comm]
  refine between.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 ?_) nonneg)
  linarith [Nat.cast_nonneg (α := ℝ) l]

end Walk

/-- The distribution of the parameter u. -/
def lingerLaw (l : ℕ) : Law ℝ where
  ex := lingerAverage l
  isAverage := by
    let weight : Bool ⊕ Fin (l + 2) → ℝ := Sum.elim (fun last => if last then 11 / 4 else 3 / 4) fun _ => 3 / 2
    refine ⟨_, inferInstance, fun i => weight i / (3 / 4 + (l + 2) * (3 / 2) + 11 / 4),
      Sum.elim (fun last => if last then 2 ^ (l + 2) else 0) fun k => 2 ^ (k : ℕ), fun i => ?_, ?_, fun f => ?_⟩
    · exact div_nonneg (by rcases i with (_ | _) | _ <;> norm_num [weight]) (by positivity)
    · rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
      simp [weight]; ring
    · simp only [div_mul_eq_mul_div (weight _), ← Finset.sum_div, lingerAverage, Finset.sum_range]
      congr 1
      simp [weight]; ring

theorem logarithmic_loss : LogarithmicLoss := by
  intro ι _ _ μ n l pos le
  have : NeZero n := ⟨by omega⟩
  have swap (t) : (lingerAverage l fun u => μ.ex (·.findProb n u t)) = μ.ex fun s => (lingerLaw l).ex (s.findProb n · t) :=
    (lingerLaw l).ex_comm μ fun u s => s.findProb n u t
  simp only [swap]
  exact lossAtMost_ex μ (by positivity) (fun s t => Law.ex_nonneg _ _ (Walk.findProb_nonneg s n · t))
    (fun s t => Law.ex_le_const _ (Walk.findProb_le_one s n · t)) fun s => (Walk.gap_le_find s n le).trans
    (mul_le_mul_of_nonneg_left (ex_amplitudeAverage_le n (lingerLaw l) (fun u t => Walk.findProb_nonneg s n u t)
      fun u t => Walk.findProb_le_one s n u t) (by positivity))

end OneWayToHiding

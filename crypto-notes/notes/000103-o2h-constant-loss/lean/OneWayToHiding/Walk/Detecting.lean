import OneWayToHiding.Statements
import OneWayToHiding.Walk.RoundTrip

/-! # Every oracle lies between two mirrors (Theorem 10.2)

The mirror with the sign +1 allows any crucial parts, and the mirror with the sign -1 forbids them. The minimum of every oracle
lies between theirs. By Pythagoras' theorem the gap is a squared distance between the two walks, and the flag measures it. -/

noncomputable section
namespace OneWayToHiding
namespace Walk
open Matrix Shared.Quantum
variable {ι : Type}

/-- An active state is turned round with the sign `σ`. -/
abbrev signMirror {n : ℕ} (σ : ℝ) : Module.End ℝ (History ι n) := mix σ 0 0 (-1)

/-- The component in which the flag is α |0⟩ + β |1⟩. -/
def flagPart {n : ℕ} (α β : ℝ) : Module.End ℝ (History ι n) where
  toFun Ψ := .mk (fun c x => if x.2 then 0 else α • Ψ c (x.1, false) + β • Ψ c (x.1, true)) fun c hc x => by simp [Ψ.beyond hc]
  map_add' Ψ Φ := by ext1; simp only [History.mk_apply, History.add_apply, Pi.add_apply]; split_ifs <;> module
  map_smul' r Ψ := by
    ext1; simp only [History.mk_apply, History.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> module

@[simp] theorem flagPart_apply {n : ℕ} (α β : ℝ) (Ψ : History ι n) (c x) :
    flagPart α β Ψ c x = if x.2 then 0 else α • Ψ c (x.1, false) + β • Ψ c (x.1, true) := rfl

variable [Fintype ι] [DecidableEq ι] (s : BlockSetting ι) (n : ℕ) {O : ℕ → Op ι} {M : Module.End ℝ (History ι n)}

theorem isMirror_sign {σ : ℝ} (h : σ * σ = 1) : IsMirror s n (signMirror σ) :=
  ⟨⟨fun Ψ => by rw [mix_mix]; ext1 c z f; cases z <;> simp [h], fun _ _ => inner_mix ..⟩, fun _ => crucialPart_mix ..⟩

/-! ## The fixed spaces are nested -/

/-- A history without crucial parts is allowed for one mirror if it is for another. -/
theorem fixed_of_quiet {f : History ι n} (quiet : crucialPart s n f = 0) (fixed : reflect s n M f = f)
    (M' : Module.End ℝ (History ι n)) : reflect s n M' f = f := by
  have := reflect_sub_reflect s n f M' M
  rwa [quiet, map_zero, map_zero, sub_self, fixed, sub_eq_zero] at this

variable [NeZero n]

/-- The sign -1 forbids crucial parts. -/
theorem fixed_of_forbidden {f : History ι n} (fixed : reflect s n (signMirror (-1)) f = f) (M : Module.End ℝ (History ι n)) :
    reflect s n M f = f := by
  have h := (isMirror_sign s n (σ := -1) (by norm_num)).crucialPart_reflect f
  rw [fixed] at h
  refine fixed_of_quiet s n (History.ext fun c z x => self_eq_neg.1 ((congrArg (· c (z, x)) h).trans ?_)) fixed M
  cases z <;> simp

/-- The sign +1 drops the tie between the crucial parts on the two sides of a query. -/
theorem fixed_of_answered (hO : IsOracle s O) {f : History ι n} (fixed : reflect s n (pass s n O) f = f) :
    reflect s n (signMirror 1) f = f := by
  have h := (isMirror_pass s n hO).crucialPart_reflect f
  have e := reflect_sub_reflect s n f (signMirror 1) (pass s n O)
  rw [fixed] at h e
  have active (c x) : crucialPart s n f c (true, x) = 0 := by
    rcases c with (_ | i) | i
    · exact zero_mulVec _
    all_goals exact self_eq_neg.1 (congrFun (DFunLike.congr_fun h _) _)
  rw [← sub_eq_zero, e, ← h, sub_eq_zero]
  ext1 c z x
  cases z <;> simp [active, -crucialPart_apply]

theorem minimum_allowed_le (hO : IsOracle s O) : minimum s n (signMirror 1) ≤ minimum s n (pass s n O) :=
  (isMirror_sign s n (one_mul 1)).minimum_le (fixed_of_answered s n hO (isMirror_pass s n hO).solution_fixed)

theorem minimum_le_forbidden (hO : IsOracle s O) : minimum s n (pass s n O) ≤ minimum s n (signMirror (-1)) :=
  (isMirror_pass s n hO).minimum_le (fixed_of_forbidden s n (isMirror_sign s n (σ := -1) (by norm_num)).solution_fixed _)

/-! ## The flag runs both walks at once -/

omit [NeZero n] in
theorem flagPart_pass (α β : ℝ) (Ψ : History ι n) : flagPart α β (pass s n O Ψ) = pass s n O (flagPart α β Ψ) := by
  ext1 c z f
  rcases c with (_ | i) | i <;> simp only [flagPart_apply, pass_first, pass_startOf, pass_endOf, mix_apply] <;> split_ifs <;>
    (try simp only [mulVec_add, mulVec_smul, mulVec_zero]) <;> module

omit [NeZero n] in
theorem flagPart_step (α β : ℝ) {M' : Module.End ℝ (History ι n)} (h : ∀ Ψ, flagPart α β (M Ψ) = M' (flagPart α β Ψ))
    (Ψ : History ι n) : flagPart α β (advance s n (reflect s n M Ψ)) = advance s n (reflect s n M' (flagPart α β Ψ)) := by
  have X (Ψ) : flagPart α β (advance s n Ψ) = advance s n (flagPart α β Ψ) := by
    by_entries i f <;> cases f <;> simp [mulVec_add, mulVec_smul]
  have crucial : flagPart α β (crucialPart s n Ψ) = crucialPart s n (flagPart α β Ψ) := by
    ext1 c z f; cases f <;> simp [mulVec_add, mulVec_smul]
  rw [X, reflect_eq s n _ (isOracle s), reflect_eq s n _ (isOracle s), (flagPart α β).map_add, flagPart_pass, h,
    (flagPart α β).map_sub, crucial]

theorem orbit_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) (t : ℕ) : orbit s n (signMirror σ) t = flagPart 1 σ (orbit s n flipFlag t) := by
  induction t with
  | zero => by_entries i f <;> cases f <;> simp [orbit_zero]
  | succ t ih =>
    rw [orbit_succ, orbit_succ, ih]
    refine (flagPart_step s n 1 σ (fun Ψ => ?_) _).symm
    ext1 c z f
    rcases h with rfl | rfl <;> cases z <;> cases f <;> simp <;> abel

theorem flagProb_eq (t : ℕ) : s.flagProb n t = ‖flagPart 0 1 (orbit s n flipFlag t)‖ ^ 2 := by
  have same := walk_eq_orbit s n onQubits_flagMirror (isMirror_flipFlag s n).commute t
  rw [History.norm_sq]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [same (.startOf i) (Finset.mem_range.1 hi), same (.endOf i) (Finset.mem_range.1 hi), Finset.sum_add_distrib]
  simp [Fintype.sum_prod_type]

omit [DecidableEq ι] [NeZero n] in
theorem norm_flagPart_le (Ψ : History ι n) : ‖flagPart 0 1 Ψ‖ ≤ ‖Ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), History.norm_sq, History.norm_sq]
  refine sumClock_mono n fun c => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun z _ => by simp [normSq_nonneg]

theorem flagProb_nonneg (t : ℕ) : 0 ≤ s.flagProb n t := flagProb_eq s n t ▸ sq_nonneg _

theorem flagProb_le_one (t : ℕ) : s.flagProb n t ≤ 1 := by
  grw [flagProb_eq, norm_flagPart_le, (isMirror_flipFlag s n).norm_orbit, one_pow]

/-! ## The theorem -/

/-- The steady state of the part that carries the flag, which is half the difference of those for the two signs. -/
def flagged : History ι n := (1 / 2 : ℝ) • (steady s n (signMirror 1) - steady s n (signMirror (-1)))

/-- **Every oracle lies between the two mirrors.** -/
theorem gap_le_mirrors : s.gap n ≤ 7.6 * (minimum s n (signMirror (-1)) - minimum s n (signMirror 1)) :=
  gap_le_of_between s n fun _ hO => ⟨minimum_allowed_le s n hO, minimum_le_forbidden s n hO⟩

/-- **Pythagoras.** The gap between the two mirrors is the squared length of the flagged part. -/
theorem mirrors_eq_flagged : minimum s n (signMirror (-1)) - minimum s n (signMirror 1) =
    (2 + 1 / n) ^ 2 * ((1 / (n + 1)) ^ 2 * ‖flagged s n‖ ^ 2) := by
  have allow := isMirror_sign s n (one_mul 1)
  have forbid := isMirror_sign s n (σ := -1) (by norm_num)
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine mul_left_cancel₀ (by positivity : (n / (n + 1) : ℝ) ^ 2 ≠ 0) (((problem s n).minimum_sub_of_nested
    allow.isReflection_reflect forbid.isReflection_reflect (fixed_of_forbidden s n forbid.solution_fixed _)).trans ?_)
  simp only [flagged, steady, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, problem_r]
  field

/-- **Measuring the flag at a random time** sees at least that much. -/
theorem flagged_le : (1 / (n + 1)) ^ 2 * ‖flagged s n‖ ^ 2 ≤ amplitudeAverage n (s.flagProb n) := by
  have allow := (isMirror_sign s n (one_mul 1)).hasSum_steady
  have forbid := (isMirror_sign s n (σ := -1) (by norm_num)).hasSum_steady
  have difference (Ψ : History ι n) : flagPart 0 1 Ψ = (1 / 2 : ℝ) • (flagPart 1 1 Ψ - flagPart 1 (-1) Ψ) := by
    ext1 c z f
    simp only [flagPart_apply, History.smul_apply, History.sub_apply, Pi.smul_apply, Pi.sub_apply]
    split_ifs <;> module
  refine norm_le_amplitudeAverage (flagProb_eq s n) (flagProb_le_one s n)
    (((allow.sub forbid).const_smul (1 / 2 : ℝ)).congr_fun fun t => ?_)
  rw [difference, orbit_sign s n (.inl rfl), orbit_sign s n (.inr rfl)]; module

/-- Theorem 10.2, for one value of the random variables. -/
theorem gap_le_flag (large : 128 ≤ n) : s.gap n ≤ 30.7 * amplitudeAverage n (s.flagProb n) :=
  have small : (1 / n : ℝ) ≤ 1 / 128 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  calc s.gap n ≤ 7.6 * (minimum s n (signMirror (-1)) - minimum s n (signMirror 1)) := gap_le_mirrors s n
    _ = 7.6 * ((2 + 1 / n) ^ 2 * ((1 / (n + 1)) ^ 2 * ‖flagged s n‖ ^ 2)) := by rw [mirrors_eq_flagged]
    _ ≤ 7.6 * ((2 + 1 / 128) ^ 2 * amplitudeAverage n (s.flagProb n)) := by grw [small, flagged_le]
    _ ≤ 30.7 * amplitudeAverage n (s.flagProb n) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Walk

theorem constant_loss : ConstantLoss := fun _ _ _ μ n large =>
  have : NeZero n := ⟨by omega⟩
  lossAtMost_ex μ (by norm_num) (Walk.flagProb_nonneg · n) (Walk.flagProb_le_one · n) (Walk.gap_le_flag · n large)

end OneWayToHiding

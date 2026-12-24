import SymmetricActions.Rotation.Derivable
import SymmetricActions.Protocol.Converse
import SymmetricActions.Layouts.Hashed
import SymmetricActions.Layouts.Exhaustive
import SymmetricActions.Quantum.Search
import SymmetricActions.Solver.Solves
import SymmetricActions.Reduction
import SymmetricActions.Agreement.Exponents

/-! # Key agreement from a hard action

The four steps of `Outline` give either a key or an attack. What is left is to choose the exponents. -/

noncomputable section
namespace SymmetricActions
open Filter Complexity Cryptography

/-- **Step 2.** The parties run the derivations of Step 1. -/
theorem falseSymmetryGivesKey : FalseSymmetryGivesKey := fun _ _ usable =>
  let ⟨setup, covers⟩ := Cards.exists_setup rotationIsDerivable usable
  ⟨setup.protocol, setup.runIn, fun _ => setup.hard_of_secure, fun _ => setup.exposes usable covers⟩

/-- **Step 4.** The solver ends with the quantum search. -/
theorem sortingSolves : SortingSolves := sortingSolves_of smallClasses

/-- **Theorem 15.4.** -/
theorem eitherKeyOrAttack : EitherKeyOrAttack := fun δ pos le => by
  obtain ⟨P, time, converse, attack⟩ := keyOrAttack_of falseSymmetryGivesKey sortingSolves
    (enoughLayouts_linear (δ := δ / 4) (by positivity)) (fun _ => Nat.zero_le _)
    (.of_forall fun n => mul_le_of_le_one_left n.cast_nonneg (by linarith))
  refine ⟨P, time, converse, fun A hA Q ε hε => (attack A hA Q (min ε 1) (by positivity)).mono fun n h => ?_⟩
  have share : 0 ≤ δ / 4 * n ∧ δ / 4 * n ≤ n := ⟨by positivity, mul_le_of_le_one_left n.cast_nonneg (by linarith)⟩
  refine h.mono le_rfl ((add_zero _).trans_le (two_rpow_le ?_)) ((two_rpow_le ?_).trans_eq (zero_add _).symm)
  · exact mul_le_mul (min_le_left ..) share.2 share.1 hε.le
  · linarith [mul_le_mul_of_nonneg_right (min_le_right ε 1) share.1]

/-- In the form that the theorems use: for parties who run in polynomial time, the solver loses a factor `2 ^ (4 δ n)`, for any
`δ > 0`. -/
theorem keyOrAttack_linear {δ : ℝ} (pos : 0 < δ) (le : δ ≤ 1) :
    ∃ P : ∀ n, BlackBoxParties n, BlackBoxParties.RunIn (fun _ => 1) P ∧ SecureOnlyIfHard (fun _ => 0) P ∧
      ∀ A : Action, A.IsEfficient → ∀ Q, ∀ᶠ n : ℕ in atTop, KeyOrAttack Q ((P n).acting (A.Object n)) (2 ^ (4 * (δ * n))) := by
  obtain ⟨P, time, converse, attack⟩ := keyOrAttack_of falseSymmetryGivesKey sortingSolves (enoughLayouts_linear pos)
    (fun _ => Nat.zero_le _) (.of_forall fun n => mul_le_of_le_one_left n.cast_nonneg le)
  refine ⟨P, time, converse, fun A hA Q => ?_⟩
  filter_upwards [attack A hA Q (1 / 2) one_half_pos, (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop 2]
    with n attack two using attack.absorb two

/-- **Theorem 13.2.** For parties who run in time `n ^ O(√n)`, it loses `2 ^ (4 n ^ e)`, for any `e > 1/2`. -/
theorem keyOrAttack_power {e : ℝ} (half : 1 / 2 < e) (le : e ≤ 1) :
    ∃ P : ∀ n, BlackBoxParties n, BlackBoxParties.RunIn (fun n => n ^ Nat.sqrt n) P ∧ SecureOnlyIfHard Nat.sqrt P ∧
      ∀ A : Action, A.IsEfficient → ∀ Q, ∀ᶠ n : ℕ in atTop, KeyOrAttack Q ((P n).acting (A.Object n)) (2 ^ (4 * (n : ℝ) ^ e)) := by
  obtain ⟨P, time, converse, attack⟩ := keyOrAttack_of falseSymmetryGivesKey sortingSolves (enoughLayouts_power half)
    (fun _ => le_rfl) (rpow_le_self le)
  refine ⟨P, time, converse, fun A hA Q => ?_⟩
  filter_upwards [attack A hA Q (1 / 2) one_half_pos,
    ((tendsto_rpow_atTop (one_half_pos.trans half)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with n attack two using attack.absorb two

/-- A constant factor is eventually lost in the exponent. -/
theorem eventually_mul_le {b : ℕ → ℝ} (grows : Tendsto b atTop atTop) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ σ : ℝ, K * 2 ^ σ ≤ 2 ^ (b n + σ) := by
  filter_upwards [grows.eventually_ge_atTop K, grows.eventually_ge_atTop 1] with n le one σ
  have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) one
  rw [Real.rpow_add two_pos]
  exact mul_le_mul_of_nonneg_right (by rw [one_add_one_eq_two] at this; linarith) (by positivity)

/-- An eavesdropper as in Theorem 1.1 would give a solver of size `2 ^ (0.995 c n)`. -/
theorem blackBox : BlackBox := fun c pos half => by
  have small : 0 < c / 1000 := by positivity
  obtain ⟨P, time, -, attack⟩ := keyOrAttack_linear small (by linarith)
  refine ⟨P, time, fun A hA Q K => ?_⟩
  filter_upwards [attack A hA Q, eventually_ge_atTop 2, eventually_mul_le (tendsto_natCast_atTop_atTop.const_mul_atTop small) K]
    with n attack two factor x
  have := mul_nonneg pos.le n.cast_nonneg
  have := mul_le_mul_of_nonneg_right half.le n.cast_nonneg
  exact ⟨two_rpow_neg_nat n ▸ attack.1 x,
    fun hard => (attack.secure hard two (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)).mono (factor _) le_rfl⟩

/-- **Theorem 1.1.** The same parties, with their messages written as strings. -/
theorem exponentialHardness : ExponentialHardness := fun A hA c pos half => by
  have small : 0 < c / 1000 := by positivity
  obtain ⟨P, time, -, attack⟩ := keyOrAttack_linear small (by linarith)
  obtain ⟨m, P', time', same⟩ := (ample_linear small).exists_common (.const 0) (fun _ => Nat.zero_le _) hA time
  refine ⟨m, P', time', fun Q K => ?_⟩
  filter_upwards [attack A hA Q, same, eventually_ge_atTop 2,
    eventually_mul_le (tendsto_natCast_atTop_atTop.const_mul_atTop small) K] with n attack same two factor x
  have := mul_nonneg pos.le n.cast_nonneg
  have := mul_le_mul_of_nonneg_right half.le n.cast_nonneg
  exact ⟨(same x).1.trans_le (two_rpow_neg_nat n ▸ attack.1 x),
    fun hard => ((same x).2 Q _ _ (by linarith) (attack.secure hard two (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))).mono
      (factor _) le_rfl⟩

/-- Protocol number `k` is the one for `δ = 1 / (k + 1)`. -/
theorem hardnessIsNecessary : HardnessIsNecessary := by
  have le (k : ℕ) : 1 / (k + 1 : ℝ) ≤ 1 := div_le_self zero_le_one (by simp)
  choose P time converse attack using fun k : ℕ => keyOrAttack_linear (by positivity) (le k)
  refine ⟨P, time, fun A hA Q x => ⟨fun k => (attack k A hA Q).mono fun n h => two_rpow_neg_nat n ▸ h.1 _, ?_, ?_⟩⟩
  · rintro ⟨c, pos, hard⟩
    obtain ⟨k, small⟩ := exists_nat_one_div_lt (show 0 < c / 7 by positivity)
    refine ⟨k, 1 / (k + 1), by positivity, ?_⟩
    filter_upwards [attack k A hA Q, hard, eventually_ge_atTop 2] with n attack hard two
    exact attack.secure hard two ⟨by positivity, by positivity, mul_le_of_le_one_left n.cast_nonneg (le k),
      by linarith [mul_le_mul_of_nonneg_right small.le n.cast_nonneg]⟩
  · rintro ⟨k, c, pos, secure⟩
    obtain ⟨C, converse⟩ := converse k A hA
    have below {s} := (ample_linear (half_pos pos)).pbound_le (d := fun _ => 0) (s := s) fun _ => Nat.zero_le _
    refine ⟨c / 2, half_pos pos, ?_⟩
    filter_upwards [secure, below (ptime_degree.pbound.pow C), below (.const 4), eventually_ge_atTop 3] with n secure size four three
    have nonneg : 0 ≤ c / 2 * n := by positivity
    refine converse Q n (by omega) _ _ (Real.one_le_rpow one_le_two nonneg) (secure.mono ?_ ?_)
    · rw [show c * n = c / 2 * n + c / 2 * n by ring, Real.rpow_add two_pos]
      exact mul_le_mul_of_nonneg_left (by simpa using size) (by positivity)
    · have small := one_div_le_one_div_of_le (by positivity) (four.trans (two_rpow_le (show _ ≤ c * n by linarith)))
      rw [two_rpow_neg, ← mul_one_div 2]
      push_cast at small
      linarith [one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (one_le_two (α := ℝ)) three)]

/-- **Corollary 1.2.** An eavesdropper would give a solver of size `2 ^ (0.966 c n)`. -/
theorem noCommonInput : NoCommonInput := fun A hA μ hμ c pos half j => by
  have small : 0 < c / 1000 := by positivity
  obtain ⟨P, time, -, attack⟩ := keyOrAttack_linear small (by linarith)
  obtain ⟨m, P', time', sampled⟩ := (ample_linear small).exists_sampled (q := fun n => n ^ j + 1) (.const 0) (fun _ => Nat.zero_le _)
    hA time hμ (ptime_degree.powConst j).succ fun _ => Nat.succ_pos _
  refine ⟨m, P', time', fun Q K => ?_⟩
  filter_upwards [attack A hA Q, sampled, eventually_gt_atTop 0,
    eventually_mul_le (tendsto_natCast_atTop_atTop.const_mul_atTop small) K] with n attack sampled _ factor
  have := mul_nonneg pos.le n.cast_nonneg
  have := mul_le_mul_of_nonneg_right half.le n.cast_nonneg
  obtain ⟨error, secure⟩ := sampled Q attack ⟨by linarith, by linarith⟩
  exact ⟨error, fun oneWay => (secure _ _ (c * n) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    (oneWay.mono le_rfl (one_div_le_one_div_of_le (by positivity) (by simp)))).mono (factor _) le_rfl⟩

/-- **Theorem 5.1.** Take the parties for an exponent between 1/2 and `e`. An eavesdropper would give a solver of size
`2 ^ ((4/5 + o(1)) n ^ e)`. -/
theorem subexponentialHardness : SubexponentialHardness := fun A hA μ hμ e half le => by
  obtain ⟨e', half, lt⟩ := exists_between half
  obtain ⟨P, time, -, attack⟩ := keyOrAttack_power half (by linarith)
  have budget : PTime (clock Nat.sqrt) fun n => n ^ Nat.sqrt n := PTree.self.snd
  obtain ⟨m, P', time', sampled⟩ := (ample_power half).exists_sampled (q := fun n => n ^ Nat.sqrt n * 2 + 1) PTime.self.sqrt
    (fun _ => le_rfl) hA time hμ (budget.mulNat (.const 2)).succ fun _ => Nat.succ_pos _
  refine ⟨m, P', time', fun Q K => ?_⟩
  filter_upwards [attack A hA Q, sampled, eventually_rpow_le lt 30, rpow_le_self le, eventually_ge_atTop 2, eventually_mul_le
    ((tendsto_rpow_atTop (one_half_pos.trans half)).comp tendsto_natCast_atTop_atTop) K] with n attack sampled _ _ two factor
  have : 0 ≤ (n : ℝ) ^ e' := by positivity
  obtain ⟨error, secure⟩ := sampled Q attack ⟨this, by linarith⟩
  refine ⟨error, fun oneWay => (secure ((n : ℝ) ^ e' + (n : ℝ) ^ e / 5) _ ((n : ℝ) ^ e) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    (oneWay.mono le_rfl ?_)).mono (factor _) le_rfl⟩
  have root : √n ≤ (Nat.sqrt n + 1 : ℕ) := mod_cast Real.real_sqrt_le_nat_sqrt_succ
  rw [two_rpow_neg]
  refine one_div_le_one_div_of_le (by positivity) (((two_rpow_le root).trans_eq (Real.rpow_natCast ..)).trans ?_)
  exact_mod_cast (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left two (Nat.sqrt n))).step

/-- **Corollary 13.10.** The time of these parties is taken as the security parameter. -/
theorem usualKeyAgreement : UsualKeyAgreement := fun A hA μ hμ e half le => by
  obtain ⟨m, P, time, secure⟩ := subexponentialHardness A hA μ hμ e half le
  obtain ⟨ν, hν, small, grows, large⟩ := exists_length
  obtain ⟨e', half, lt⟩ := exists_between half
  refine ⟨_, fun N => P (ν N), time.comp hν small, fun Q oneWay c => ?_⟩
  filter_upwards [grows.eventually (((secure Q 1).and oneWay).and ((ample_power half c).and
    ((eventually_rpow_le lt 5).and (rpow_le_self le)))), eventually_gt_atTop 0] with N ⟨⟨⟨error, secure⟩, oneWay⟩, time, _, _⟩ _
  have size : ((N ^ c : ℕ) : ℝ) ≤ 2 ^ ((ν N : ℝ) ^ e / 5) :=
    ((Nat.cast_le.2 (Nat.pow_le_pow_left (large N).le c)).trans time).trans (two_rpow_le (by linarith))
  have advantage := (two_rpow_neg _).trans_le (one_div_le_one_div_of_le (by positivity) size)
  exact ⟨error.trans ((two_rpow_le (by linarith [(ν N).cast_nonneg (α := ℝ)])).trans advantage),
    (secure oneWay).mono (size.trans_eq (one_mul _).symm) advantage⟩

end SymmetricActions

import UnconditionalEncryption.Degree.Bias
import UnconditionalEncryption.Degree.Flags
import UnconditionalEncryption.Degree.TwoLevels

/-!
# The ideal execution

In the ideal execution there are no flags, and Bob solves his puzzle on Alice's hidden bits themselves. It rarely differs from
the real one, and its density is made of planted densities on two levels.
-/

noncomputable section
namespace UnconditionalEncryption.Protocol
open Complexity Finset Cube

variable (P : Protocol)

def idealTranscript (b : P.Table) (ω : P.Coins) : P.Transcript :=
  (((P.aliceMessage b ω.1).1, 0), (identifier (P.outer.solution (P.hiddenBits b ω.1) ω.2), 0))

def idealKey (b : P.Table) (ω : P.Coins) : F2 := hiddenBit (P.outer.solution (P.hiddenBits b ω.1) ω.2)

theorem eq_ideal {b : P.Table} {ω : P.Coins} (lucky : ¬P.Unlucky b ω.1) :
    P.transcript b ω = P.idealTranscript b ω ∧ P.key b ω = P.idealKey b ω := by
  have alice : (P.aliceMessage b ω.1).2 = 0 := flag_eq_zero.2 fun clash => lucky (.inr clash)
  have bob : (P.bobMessage b (P.aliceMessage b ω.1) ω.2).2 = 0 :=
    flag_eq_zero.2 fun ⟨_, ambiguous⟩ => lucky (.inl ⟨_, ambiguous⟩)
  have solved := P.bobSolution_eq b ω.1 ω.2 bob
  exact ⟨Prod.ext (Prod.ext rfl alice) (Prod.ext (congrArg identifier solved) bob),
    (ite_eq_left ⟨alice, bob⟩).trans (congrArg hiddenBit solved)⟩

variable {P} in
/-- Removing the flags changes the bias by little. -/
theorem IsStandard.close_to_ideal {h : ℕ} (std : P.IsStandard h) :
    familyNorm (keyBias P.transcript P.key - keyBias P.idealTranscript P.idealKey) ≤ 1 / 100 := by
  rw [show (1 / 100 : ℝ) = 2 * (1 / 200) by norm_num]
  refine familyNorm_keyBias_sub_le P.transcript P.idealTranscript P.key P.idealKey fun ω => ?_
  refine le_trans (Law.pr_mono _ fun b differ => ?_) (std.pr_unlucky_le ω.1)
  by_contra lucky
  exact differ (P.eq_ideal lucky)

/-! ## Its density -/

/-- The paper's `J`, for Alice's identifiers `y` and Bob's solution `v`, with any functions in place of the planted densities. -/
def joint (outer : Str (P.L + 1) → (P.Row → F2) → ℝ) (inner : Str (P.L + 1) → (P.inner.Place → F2) → ℝ)
    (y : P.Row → Str P.L) (v : Str (P.L + 1)) : P.Table → ℝ :=
  twoLevels (outer v) fun u η => inner (withHidden (y u) η)

/-- The number of pairs of identifiers `(y, z)` that the parties can send. -/
def messageCount : ℝ := (2 ^ P.L) ^ Fintype.card P.Row * 2 ^ P.L

theorem messageCount_pos : 0 < P.messageCount := by unfold messageCount; positivity

/-- Given the table, Alice's solutions are independent, and the planted densities are their densities. -/
theorem prod_planted (b : P.Table) (y : P.Row → Str P.L) (η : P.Row → F2) :
    (∏ u, P.inner.planted (withHidden (y u) (η u)) fun c => b (u, c)) = (unif P.AliceCoins).ex fun α =>
      if (P.aliceMessage b α).1 = y ∧ P.hiddenBits b α = η then (2 ^ (P.L + 1)) ^ Fintype.card P.Row else 0 := by
  refine (ex_unif_prod fun u a => P.inner.plantedAt (withHidden (y u) (η u)) a (row b u)).symm.trans
    (Law.ex_congr _ fun α => ?_)
  simp only [PuzzleSystem.plantedAt]
  rw [Fintype.prod_ite_zero, prod_const, card_univ]
  refine if_congr ?_ rfl rfl
  simp only [eq_withHidden, forall_and]
  exact and_congr funext_iff.symm funext_iff.symm

/-- Equation (12.1). -/
theorem joint_planted (y : P.Row → Str P.L) (v : Str (P.L + 1)) (b : P.Table) :
    P.joint P.outer.planted P.inner.planted y v b = 2 * P.messageCount *
      (unif P.Coins).pr fun ω => (P.aliceMessage b ω.1).1 = y ∧ P.outer.solution (P.hiddenBits b ω.1) ω.2 = v := by
  simp only [joint, twoLevels, prod_planted, ← Law.ex_const_mul]
  rw [Law.ex_comm, pr_unif_prod, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun α => ?_
  by_cases sent : (P.aliceMessage b α).1 = y
  · have columns : (Fintype.card (P.Row → F2) : ℝ) = 2 ^ Fintype.card P.Row := by
      rw [Fintype.card_fun, ZMod.card]; push_cast; rfl
    simp only [sent, true_and, mul_ite, mul_zero]
    rw [ex_unif, sum_ite_eq, ite_eq_left (mem_univ _), columns, PuzzleSystem.planted]
    simp only [PuzzleSystem.plantedAt]
    rw [Law.ex_ite, messageCount, pow_succ, mul_pow, div_eq_iff (by positivity)]
    ring
  · simp [sent]

/-! ## From a density to a bias -/

/-- The bias of the key in an execution without flags that has the density `J`. -/
def biasOf (J : (P.Row → Str P.L) → Str (P.L + 1) → P.Table → ℝ) : Family P.Transcript P.Cell := fun t b =>
  (if t.1.2 = 0 ∧ t.2.2 = 0 then (2 * P.messageCount)⁻¹ else 0) *
    (J t.1.1 (withHidden t.2.1 0) b - J t.1.1 (withHidden t.2.1 1) b)

theorem keyBias_ideal : keyBias P.idealTranscript P.idealKey = P.biasOf (P.joint P.outer.planted P.inner.planted) := by
  funext ⟨⟨y, f⟩, z, f'⟩ b
  have event (κ : F2) (ω : P.Coins) : P.idealTranscript b ω = ((y, f), z, f') ∧ P.idealKey b ω = κ ↔ (f = 0 ∧ f' = 0) ∧
      (P.aliceMessage b ω.1).1 = y ∧ P.outer.solution (P.hiddenBits b ω.1) ω.2 = withHidden z κ := by
    simp only [idealTranscript, idealKey, Prod.mk.injEq, eq_withHidden, eq_comm (a := (0 : F2))]
    tauto
  simp only [keyBias_eq_sub, event, biasOf, joint_planted, ← mul_sub]
  by_cases unset : f = 0 ∧ f' = 0
  · rw [ite_eq_left unset, inv_mul_cancel_left₀ (mul_pos two_pos P.messageCount_pos).ne']
    simp only [unset, true_and]
  · simp only [unset, false_and, sub_self, ite_false, zero_mul]

theorem biasOf_close {J J' : (P.Row → Str P.L) → Str (P.L + 1) → P.Table → ℝ} {ε : ℝ}
    (close : ∀ y v, ((unif P.Table).ex fun b => |J y v b - J' y v b|) ≤ ε) : familyNorm (P.biasOf J - P.biasOf J') ≤ ε := by
  have pos := P.messageCount_pos
  let weight (t : P.Transcript) : ℝ := if t.1.2 = 0 ∧ t.2.2 = 0 then (2 * P.messageCount)⁻¹ else 0
  have nonneg (t : P.Transcript) : 0 ≤ weight t := by unfold weight; split_ifs <;> positivity
  have total : ∑ t, weight t = P.messageCount * (2 * P.messageCount)⁻¹ := by
    have count : P.messageCount = Fintype.card (P.Row → Str P.L) * Fintype.card (Str P.L) := by simp [messageCount]
    simp only [weight]
    generalize (2 * P.messageCount)⁻¹ = c
    rw [count]
    simp [Fintype.sum_prod_type, ite_and, mul_assoc]
  have one (t : P.Transcript) : ((unif P.Table).ex fun b => |P.biasOf J t b - P.biasOf J' t b|) ≤ weight t * (ε + ε) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (close t.1.1 (withHidden t.2.1 0)) (close t.1.1 (withHidden t.2.1 1))) (nonneg t))
    rw [← Law.ex_add, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun b => ?_
    rw [biasOf, biasOf, ← mul_sub, abs_mul, abs_of_nonneg (nonneg t), sub_sub_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (nonneg t)
  calc familyNorm (P.biasOf J - P.biasOf J') ≤ ∑ t, weight t * (ε + ε) := sum_le_sum fun t _ => one t
    _ = ε := by rw [← sum_mul, total]; field_simp; ring

theorem coeffAt_biasOf {J : (P.Row → Str P.L) → Str (P.L + 1) → P.Table → ℝ} {ξ : P.Table}
    (same : ∀ y v v', coeffAt (J y v) ξ = coeffAt (J y v') ξ) (t : P.Transcript) : coeffAt (P.biasOf J t) ξ = 0 := by
  unfold biasOf
  rw [coeffAt_const_mul, coeffAt_sub, same t.1.1 _ (withHidden t.2.1 1), sub_self, mul_zero]

end UnconditionalEncryption.Protocol

import KeysThatCompose.Background.Matching
import KeysThatCompose.Comparing.Tampering
import KeysThatCompose.Pairs.Moves
import Shared.Probability.Concentration.Hoeffding

/-!
# Piecing the key together (Theorem 6.4)

For 3-cycles `ρ` and `σ`, we test the guess that the key `g` takes the letters of `ρ` to those of `σ`. We tamper with
many known pairs by `σ`, and see whether Eve accepts as often as she should if the guess is right. The guesses that pass
determine `g`.
-/

noncomputable section
namespace KeysThatCompose.Comparing
open Complexity Cryptography Finset Pairs

/-- A 3-cycle, or the identity. -/
abbrev Cycle (n : ℕ) : Type := {ρ : EvenKey n // ρ ∈ cycles n}

variable {n T K : ℕ} {X : Type}

/-! ## From right guesses to the key -/

/-- A letter is known by the cycles that move it, and its image by the cycles whose images move that. -/
def keyOfGuesses (right : Cycle n → Cycle n → Bool) : EvenKey n :=
  makeEven <| matchColors (K := Finset (Cycle n))
    (fun i => {ρ ∈ univ | ρ.1.1 i ≠ i}) fun j => {ρ ∈ univ | ∃ σ, right ρ σ ∧ σ.1.1 j ≠ j}

theorem keyOfGuesses_eq (large : 4 ≤ n) {right : Cycle n → Cycle n → Bool} {g : EvenKey n}
    (h : ∀ ρ σ, right ρ σ ↔ ρ.1 = g⁻¹ * σ * g) : keyOfGuesses right = g := by
  rw [keyOfGuesses, matchColors_eq (g := g.1), makeEven, dite_eq_left (Equiv.Perm.mem_alternatingGroup.1 g.2)]
  · intro i i' same
    by_contra ne
    obtain ⟨j, hj, k, hk, jk⟩ := one_lt_card.1
      (show 1 < #({i, i'} : Finset (Fin n))ᶜ by rw [card_compl, card_pair ne, Fintype.card_fin]; omega)
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj hk
    have moves := Finset.ext_iff.1 same ⟨evenCycle i j k, evenCycle_mem_cycles i j k⟩
    simp [coe_evenCycle (Ne.symm hj.1) jk, Equiv.Perm.threeCycle_apply (Ne.symm hj.1) (Ne.symm hk.1) jk, hj.1,
      Ne.symm ne, Ne.symm hj.2, Ne.symm hk.2] at moves
  · refine fun i => filter_congr fun ρ _ => ⟨?_, fun moves => ?_⟩
    · rintro ⟨σ, guess, moves⟩
      simpa [(h ρ σ).1 guess, Equiv.symm_apply_eq] using moves
    · exact ⟨⟨_, conj_mem_cycles g _ ρ.2⟩, (h ..).2 (by simp [mul_assoc]), by simpa using moves⟩

/-! ## Testing the guesses -/

/-- What is wired into the solver. Probabilities are measured in some small unit `1 / K`. -/
structure Advice (n : ℕ) (X : Type) where
  /-- How likely Eve is to accept two given pairs, once they are tampered with by two given keys. -/
  estimate : EvenKey n × EvenKey n × (Fin 2 → X × X) → ℕ
  /-- A key after which she treats the guess `ρ` and its rival `ρ'` differently. -/
  probe : (ρ ρ' : Cycle n) → EvenKey n
  /-- How likely she is to accept after that key, if `ρ` is the right guess. -/
  expected : (ρ ρ' : Cycle n) → ℕ

/-- The solver splits its known pairs into `T` batches of two. A guess passes if, against every rival, the mean of the
estimates is within five units of what is expected. -/
def Advice.solver (A : Advice n X) (batches : Fin T → Fin 2 → X × X) : EvenKey n :=
  keyOfGuesses fun ρ σ => ∀ ρ', ∑ b, A.estimate (A.probe ρ ρ', σ, batches b) ≤ T * (A.expected ρ ρ' + 5) ∧
    T * A.expected ρ ρ' ≤ ∑ b, A.estimate (A.probe ρ ρ', σ, batches b) + T * 5

variable [MulAction (EvenKey n) X] {x : X} {Eve : (Fin 2 → X × X) → F2} {A : Advice n X}

variable (x Eve K A) in
/-- The advice is what it is meant to be, up to a few units. -/
structure Advice.IsGood : Prop where
  accurate : ∀ p, |A.estimate p - K * (tampered Eve p.1 p.2.1 p.2.2).pr (· = 1)| ≤ 2
  expects : ∀ ρ ρ' : Cycle n, |A.expected ρ ρ' - K * acceptance x Eve (ρ.1 * A.probe ρ ρ')| ≤ 1
  separates : ∀ ρ ρ' : Cycle n, ρ ≠ ρ' →
    10 < |K * acceptance x Eve (ρ.1 * A.probe ρ ρ') - K * acceptance x Eve (ρ'.1 * A.probe ρ ρ')|

variable (x Eve K) in
/-- The batches give a false picture of how Eve treats pairs that are tampered with by `v` and `σ`. -/
def Misleading (g v σ : EvenKey n) (batches : Fin T → Fin 2 → X × X) : Prop :=
  2 / K ≤ |(∑ b, (tampered Eve v σ (batches b)).pr (· = 1)) / T - acceptance x Eve (g⁻¹ * σ * g * v)|

theorem pr_misleading_le {m : ℕ} (hK : 0 < K) (many : m * K ^ 2 ≤ T) (g v σ : EvenKey n) :
    ((knownPairs (randomEncryption (EvenKey n) x) 2 g).iid (Fin T)).pr (Misleading K x Eve g v σ) ≤
      2 / 2 ^ (8 * m) := by
  have tail := Law.hoeffding_mean (Fin T) (knownPairs (randomEncryption (EvenKey n) x) 2 g)
    (fun pairs => (tampered Eve v σ pairs).pr (· = 1)) (fun _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩) (ε := 2 / K)
    (by positivity)
  rw [ex_tampered, Fintype.card_fin, sub_zero, one_pow, div_one, Real.exp_neg] at tail
  refine tail.trans ?_
  have exponent : ((8 * m : ℕ) : ℝ) * 1 ≤ 2 * T * (2 / K) ^ 2 := by
    have : (m * K ^ 2 : ℝ) ≤ T := by exact_mod_cast many
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast
    linarith
  rw [div_eq_mul_inv 2 (2 ^ _)]
  gcongr
  calc (2 : ℝ) ^ (8 * m) ≤ Real.exp 1 ^ (8 * m) := pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := (Real.exp_nat_mul ..).ge.trans (Real.exp_le_exp.2 exponent)

/-- Unless the batches are misleading, the mean of the estimates is within four units of the truth. -/
theorem Advice.IsGood.mean_near (h : A.IsGood K x Eve) (hK : 0 < K) (hT : 0 < T) {g v σ : EvenKey n}
    {batches : Fin T → Fin 2 → X × X} (fair : ¬Misleading K x Eve g v σ batches) :
    |(∑ b, (A.estimate (v, σ, batches b) : ℝ)) / T - K * acceptance x Eve (g⁻¹ * σ * g * v)| ≤ 2 + 2 := by
  have posT : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have posK : (0 : ℝ) < K := Nat.cast_pos.2 hK
  refine (abs_sub_le _ (K * ((∑ b, (tampered Eve v σ (batches b)).pr (· = 1)) / T)) _).trans (add_le_add ?_ ?_)
  · rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib, abs_div, abs_of_pos posT, div_le_iff₀' posT]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun b _ => h.accurate (v, σ, batches b)).trans (by simp))
  · rw [← mul_sub, abs_mul, abs_of_pos posK, ← le_div_iff₀' posK]
    exact (not_le.1 fair).le

/-- Then a right guess passes, and a wrong guess fails against the right one. -/
theorem Advice.IsGood.solver_eq (h : A.IsGood K x Eve) (large : 4 ≤ n) (hK : 0 < K) (hT : 0 < T) {g : EvenKey n}
    {batches : Fin T → Fin 2 → X × X} (fair : ∀ ρ ρ' σ : Cycle n, ¬Misleading K x Eve g (A.probe ρ ρ') σ batches) :
    A.solver batches = g := by
  have posT : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have passes (total expected : ℕ) :
      total ≤ T * (expected + 5) ∧ T * expected ≤ total + T * 5 ↔ |(total : ℝ) / T - expected| ≤ 5 := by
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_comm, div_le_iff₀' posT, le_div_iff₀' posT, mul_sub,
      sub_le_iff_le_add]
    norm_cast
  refine keyOfGuesses_eq large fun ρ σ => ?_
  simp only [decide_eq_true_eq, passes, Nat.cast_sum]
  refine ⟨fun all => by_contra fun wrong => ?_, fun right ρ' => ?_⟩
  · let truth : Cycle n := ⟨g⁻¹ * σ * g, by simpa using conj_mem_cycles g⁻¹ _ σ.2⟩
    obtain ⟨_, _⟩ := abs_le.1 (all truth)
    obtain ⟨_, _⟩ := abs_le.1 (h.mean_near hK hT (fair ρ truth σ))
    obtain ⟨_, _⟩ := abs_le.1 (h.expects ρ truth)
    exact (h.separates ρ truth fun eq => wrong (congrArg Subtype.val eq)).not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  · obtain ⟨_, _⟩ := abs_le.1 (right ▸ h.mean_near hK hT (fair ρ ρ' σ))
    obtain ⟨_, _⟩ := abs_le.1 (h.expects ρ ρ')
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem card_cycle_le : Fintype.card (Cycle n) ≤ 2 ^ (3 * Nat.log 2 n + 3) :=
  calc _ ≤ n ^ 3 + 1 := by
        rw [Fintype.card_coe]
        exact (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans_eq (by simp [pow_succ, mul_assoc])))
    _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two n) three_ne_zero
    _ = _ := by ring

/-- **With enough batches, the solver finds every key.** -/
theorem Advice.IsGood.pr_solver_eq (h : A.IsGood K x Eve) (large : 4 ≤ n) (hK : 0 < K)
    (many : 2 * Nat.log 2 n * K ^ 2 ≤ T) (g : EvenKey n) :
    2 / 3 ≤ ((knownPairs (randomEncryption (EvenKey n) x) 2 g).iid (Fin T)).pr (A.solver · = g) := by
  have two : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two large
  have hT : 0 < T := lt_of_lt_of_le (by positivity) many
  have rare := ((knownPairs (randomEncryption (EvenKey n) x) 2 g).iid (Fin T)).pr_exists_le_card_mul_const
    fun p : Cycle n × Cycle n × Cycle n => pr_misleading_le (Eve := Eve) hK many g (A.probe p.1 p.2.1) p.2.2
  have quarter : (Fintype.card (Cycle n × Cycle n × Cycle n) : ℝ) * (2 / 2 ^ (8 * (2 * Nat.log 2 n))) ≤ 1 / 4 := by
    have few : Fintype.card (Cycle n × Cycle n × Cycle n) * 8 ≤ 2 ^ (8 * (2 * Nat.log 2 n)) :=
      calc _ = Fintype.card (Cycle n) ^ 3 * 2 ^ 3 := by simp only [Fintype.card_prod]; ring
        _ ≤ (2 ^ (3 * Nat.log 2 n + 3)) ^ 3 * 2 ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card_cycle_le 3)
        _ ≤ _ := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (by omega)
    have : (Fintype.card (Cycle n × Cycle n × Cycle n) * 8 : ℝ) ≤ 2 ^ (8 * (2 * Nat.log 2 n)) := by exact_mod_cast few
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ <| Law.pr_mono _ fun batches
    (fair : ¬∃ p : Cycle n × Cycle n × Cycle n, Misleading K x Eve g (A.probe p.1 p.2.1) p.2.2 batches) =>
      h.solver_eq large hK hT fun ρ ρ' σ => not_exists.1 fair (ρ, ρ', σ)
  rw [Law.pr_not]
  linarith

/-! ## Running time -/

section
variable {α : Type} {e : α → Tree} {n T : α → ℕ} {X : α → Type} [∀ a, Coded (X a)]

theorem listed_cycle (hn : PTime e n) : Listed e fun a => Cycle (n a) := .coeFinset (ptime_cycles hn)

@[ptime] theorem ptime_keyOfGuesses {right : ∀ a, Cycle (n a) → Cycle (n a) → Bool} (hn : PTime e n)
    (h : PTime e right) : PTime e fun a => keyOfGuesses (right a) :=
  have _ := listed_cycle hn
  ptime_makeEven hn (by ptime)

/-- The advice can be consulted in polynomial time. -/
structure PAdvice (e : α → Tree) (A : ∀ a, Advice (n a) (X a)) : Prop where
  estimate : PTime (ext e fun a => EvenKey (n a) × EvenKey (n a) × (Fin 2 → X a × X a)) fun p => (A p.1).estimate p.2
  probe : PTime e fun a => (A a).probe
  expected : PTime e fun a => (A a).expected

theorem PAdvice.solver {A : ∀ a, Advice (n a) (X a)} (h : PAdvice e A) (hn : PTime e n) (hT : PTime e T) :
    PTime (ext e fun a => Fin (T a) → Fin 2 → X a × X a) fun p => (A p.1).solver p.2 := by
  obtain ⟨estimate, probe, expected⟩ := h
  have := listed_cycle hn
  unfold Advice.solver
  ptime

end
end KeysThatCompose.Comparing

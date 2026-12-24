import TweakableRounds.Entries.Cases
import TweakableRounds.Sampling.Procedure

/-!
# A few backward entries look independent of the keys (Section 7)

Whatever the layers are, a gambler who bets on a few prescribed entries and states gains at most a constant factor over the whole
backward phase. So they appear at most a constant times as often as in a random function.
-/

noncomputable section
namespace TweakableRounds.Constraint
open Finset Function Equiv Setting History

variable {τ : Setting} {o : Outcome τ} {C : Constraint τ} {h : History o} {j : τ.ι} {S : τ.SBoxes}

/-- The path `p` comes to the state that is prescribed for `j`, after a round in which it meets no known or prescribed entry. -/
def Reaches (C : Constraint τ) (h : History o) (j : τ.ι) (p : ℕ → τ.State) : Prop :=
  o.m j ≤ C.round j ∧ p (C.round j) = C.state j ∧ ∃ k, C.round j < k ∧ k ≤ τ.r ∧ Fresh (h.known k ∪ C.Z k) (p k)

namespace Consistent

/-- An inconsistent history has no consistent extension. -/
theorem of_after (consistent : C.Consistent (h.after j S)) (allows : h.Allows S) : C.Consistent h where
  extendable i hi := (consistent.extendable i hi).imp fun _ =>
    And.imp_left fun agree => (agree.mono (allows.known_subset (mem_Icc.1 hi).2)).trans (allows i hi)
  backward i hi b hb := (consistent.backward i hi b hb).imp_right <| mt fun left => by
    obtain ⟨new, ℓ, hℓ, block⟩ := mem_left.1 left
    rw [← allows.output_eq (mem_Icc.1 hi).2 (hℓ.imp_right And.left)] at block
    exact mem_left.2 ⟨new, ℓ, hℓ.imp_right (And.imp_left mem_insert_of_mem), block⟩
  states ℓ hℓ done := by
    obtain ⟨le, state, i, lt, hi, alone, misses⟩ := consistent.states ℓ hℓ (mem_insert_of_mem done)
    refine ⟨le, (allows.output_eq (by omega) (.inr done)).symm.trans state, i, lt, hi, ?_⟩
    rw [NonColliding, ← allows.output_eq hi (.inr done), ← allows.used_eq hi fun _ hℓ' => .inr (mem_of_mem_erase hℓ')]
    exact ⟨Fresh.anti alone (used_mono (erase_subset_erase _ (subset_insert _ _))), misses⟩

theorem reaches (consistent : C.Consistent (h.after j S)) (next : h.Next j) (allows : h.Allows S) (hj : j ∈ C.Λ) :
    C.Reaches h j (τ.output o.T S j) := by
  obtain ⟨le, state, i, lt, hi, alone, misses⟩ := consistent.states j hj (mem_insert_self _ _)
  refine ⟨le, state, i, lt, hi, alone.1, fun a ha => (mem_union.1 ha).elim (fun ha => alone.2 a ?_) fun ha => misses ⟨a, ha⟩⟩
  rwa [next.known_eq (by omega), ← allows.used_eq hi fun _ => .inr, ← erase_insert next.not_done] at ha

/-- If the history stays consistent, the fortune is multiplied by the gains along the path, and by `ρ` if `j ∈ Λ`. -/
theorem fortune_after (consistent : C.Consistent (h.after j S)) (next : h.Next j) (allows : h.Allows S) :
    C.fortune (h.after j S) = C.fortune h * (if j ∈ C.Λ then τ.ρ else 1) * C.gains h j τ.r (τ.output o.T S j) := by
  have gains : C.gains h j τ.r (τ.output o.T S j) = τ.α ^ ∑ k ∈ Ico (o.m j) τ.r, C.bets h (k + 1) (τ.output o.T S j (k + 1)) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun k hk => ite_eq_left ?_
    have round : k + 1 ∈ Icc 1 τ.r := mem_Icc.2 ⟨by omega, (mem_Ico.1 hk).2⟩
    obtain ⟨π, known, prescribed⟩ := consistent.extendable _ round
    exact ⟨π, ⟨(known.mono (allows.known_subset (mem_Ico.1 hk).2)).trans (allows _ round), prescribed⟩, (symm_apply_eq _).2 <|
      funext fun a => (known.apply_eq (output_mem_used (i := k + 1) (mem_union_right _ (mem_insert_self j _)) a)).symm⟩
  have appear (i) (hi : i ∈ Icc 1 τ.r) :
      #(C.Z i ∩ (h.after j S).known i) = #(C.Z i ∩ h.known i) + C.bets h i (τ.output o.T S j i) := by
    rw [allows.known_after (mem_Icc.1 hi).2, bets, inter_comm _ (C.Z i), ← union_sdiff_self_eq_union, inter_union_distrib_left]
    exact card_union_of_disjoint (disjoint_sdiff.mono inter_subset_right inter_subset_right)
  have above : ∑ k ∈ Ico (o.m j) τ.r, C.bets h (k + 1) (τ.output o.T S j (k + 1)) =
      ∑ i ∈ Icc 1 τ.r, C.bets h i (τ.output o.T S j i) := by
    rw [sum_Ico_add' fun i => C.bets h i (τ.output o.T S j i)]
    refine sum_subset (fun i => by simp only [mem_Ico, mem_Icc]; omega) fun i hi low => ?_
    refine card_eq_zero.2 (eq_empty_of_forall_notMem fun b hb => ?_)
    obtain ⟨new, backward⟩ := consistent.backward i hi b (mem_inter.1 hb).2
    refine backward (mem_left.2 ⟨new, j, ?_, mem_blocks.1 (mem_sdiff.1 (mem_inter.1 hb).1).1⟩)
    simp only [mem_Ico, mem_Icc, after, mem_insert_self, true_and] at hi low ⊢
    omega
  rw [fortune, fortune, ite_eq_left consistent, ite_eq_left (consistent.of_after allows), gains, above,
    sum_congr rfl appear, sum_add_distrib, after]
  split_ifs with hj
  · rw [inter_insert_of_mem hj, card_insert_of_notMem fun mem => next.not_done (mem_inter.1 mem).2]
    ring
  · rw [inter_insert_of_notMem hj]
    ring

end Consistent

/-- The mean fortune after a step, when only the paths in `E` leave the history consistent. -/
theorem φ_mul_step_le (next : h.Next j) (E : (ℕ → τ.State) → Prop)
    (depends : ∀ p p', (∀ k, o.m j ≤ k → k ≤ τ.r → p k = p' k) → E p → E p')
    (needed : ∀ S, h.Allows S → C.Consistent (h.after j S) → E (τ.output o.T S j)) :
    h.φ j * (h.step j).ex C.fortune ≤ C.fortune h * (if j ∈ C.Λ then τ.ρ else 1) *
      C.value h j (fun p => Fresh (h.known (o.m j)) (p (o.m j)) ∧ E p) τ.r (o.last j) := by
  classical
  refine (next.φ_mul_step_le (F := fun p => C.fortune h * (if j ∈ C.Λ then τ.ρ else 1) * if E p then C.gains h j τ.r p else 0)
    (fun p p' same => ?_) fun S allows => ?_).trans_eq ?_
  · refine congrArg _ (if_congr ⟨depends p p' same, depends p' p fun k ge le => (same k ge le).symm⟩
      (prod_congr rfl fun k hk => ?_) rfl)
    obtain ⟨ge, lt⟩ := mem_Ico.1 hk
    rw [same k ge lt.le, same (k + 1) (by omega) lt]
  · by_cases consistent : C.Consistent (h.after j S)
    · rw [consistent.fortune_after next allows, ite_eq_left (needed S allows consistent)]
    · refine (ite_eq_right consistent).trans_le (mul_nonneg (mul_nonneg (C.fortune_nonneg h) ?_) ?_) <;> split_ifs
      exacts [τ.ρ_pos.le, zero_le_one, gains_nonneg, le_rfl]
  · rw [value, ← Law.ex_const_mul]
    exact Law.ex_congr _ fun p => by by_cases fresh : Fresh (h.known (o.m j)) (p (o.m j)) <;> simp [fresh]

/-- **Lemma 7.3.** -/
theorem drift (small : C.Small) (next : h.Next j) :
    h.φ j * (h.step j).ex C.fortune ≤ C.fortune h * (h.φ j + ((1 - τ.ε) * h.error j + C.stray)) := by
  have always := φ_mul_step_le (C := C) next (fun _ => True) (fun _ _ _ => id) fun _ _ _ => trivial
  by_cases consistent : C.Consistent h
  swap
  · simpa only [show C.fortune h = 0 from ite_eq_right consistent, zero_mul] using always
  by_cases hj : j ∈ C.Λ
  swap
  · -- Case 1.
    have excess := (le_max_right _ _).trans (consistent.excess_le next (o.m_le j) le_rfl next.last_mem_possible)
    have walk : h.walkChance j τ.r (o.last j) ≤ (1 - τ.ε) * h.error j := by
      rw [error, pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ τ.one_sub_ε_pos.ne', le_div_iff₀ (pow_pos τ.one_sub_ε_pos _)]
      exact mul_le_of_le_one_right walkChance_nonneg (pow_le_one₀ τ.one_sub_ε_pos.le (sub_le_self _ τ.ε_nonneg))
    simp only [ite_eq_right hj, mul_one, and_true] at always
    exact always.trans (mul_le_mul_of_nonneg_left (by rw [φ]; linarith) (C.fortune_nonneg h))
  -- Case 2.
  have rare : C.value h j (fun p => Fresh (h.known (o.m j)) (p (o.m j)) ∧ C.Reaches h j p) τ.r (o.last j) ≤
      1 / ((1 - 2 * τ.ε) * τ.N ^ τ.w) := by
    by_cases hs : o.m j ≤ C.round j
    · exact (value_mono fun _ reaches => reaches.2.2).trans (consistent.value_state_le small next hs le_rfl)
    · exact (value_eq_zero fun _ _ reaches => hs reaches.2.1).trans_le
        (one_div_pos.2 (mul_pos τ.one_sub_two_ε_pos (pow_pos τ.N_pos _))).le
  refine (φ_mul_step_le next (C.Reaches h j) (fun p p' same ⟨hs, state, k, lt, le, fresh⟩ =>
    ⟨hs, same _ hs (by omega) ▸ state, k, lt, le, same k (by omega) le ▸ fresh⟩)
    fun S allows c => c.reaches next allows hj).trans ?_
  rw [ite_eq_left hj, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left rare τ.ρ_pos.le).trans ?_) (C.fortune_nonneg h)
  rw [ρ, mul_assoc (1 - τ.ε), mul_one_div, mul_div_cancel_right₀ _ (mul_pos τ.one_sub_two_ε_pos (pow_pos τ.N_pos _)).ne']
  have := (mul_le_mul_of_nonneg_right (le_max_right _ _) τ.one_sub_ε_pos.le).trans next.survival_mul_le
  linarith [C.stray_nonneg]

/-- The probability of an abort cancels the error term of the drift. -/
theorem survival_mul_step_le (small : C.Small) (next : h.Next j) :
    h.survival j * (h.step j).ex C.fortune ≤ (1 + C.stray / (1 - τ.ε)) * C.fortune h := by
  have stray := div_nonneg C.stray_nonneg τ.one_sub_ε_pos.le
  rcases le_or_gt (1 - h.error j) 0 with abort | go
  · rw [survival, max_eq_left abort, zero_mul]
    exact mul_nonneg (by linarith) (C.fortune_nonneg h)
  have le_φ := next.survival_mul_le
  have drift := drift small next
  rw [survival, max_eq_right go.le] at le_φ ⊢
  rw [← div_mul_cancel₀ C.stray τ.one_sub_ε_pos.ne'] at drift
  generalize C.stray / (1 - τ.ε) = ξ at *
  refine le_of_mul_le_mul_left ?_ ((mul_pos go τ.one_sub_ε_pos).trans_le le_φ)
  linarith [mul_le_mul_of_nonneg_left drift go.le,
    mul_le_mul_of_nonneg_left le_φ (mul_nonneg (C.fortune_nonneg h) (add_nonneg (h.error_nonneg (j := j)) stray))]

theorem fortune_start_le : C.fortune o.start ≤ 1 := by
  rw [fortune]
  split_ifs with consistent
  swap
  · exact zero_le_one
  rw [sum_eq_zero fun i hi => card_eq_zero.2 (eq_empty_of_forall_notMem fun b hb => ?_)]
  · simp [Outcome.start]
  obtain ⟨new, backward⟩ := consistent.backward i hi b (mem_inter.1 hb).1
  obtain ⟨ℓ, hℓ, block⟩ := (mem_known.1 (mem_inter.1 hb).2).resolve_left new
  exact backward (mem_left.2 ⟨new, ℓ, .inl (hℓ.resolve_right (notMem_empty ℓ)), block⟩)

/-- This is where the theorem needs r²ε to be small. -/
theorem Small.total_drift_le (small : C.Small) : τ.q * (C.stray / (1 - τ.ε)) ≤ 1 / 3 := by
  have size : (C.size : ℝ) ≤ (τ.r + 1) ^ 2 * τ.w := by exact_mod_cast small.size_le
  have load := (div_le_iff₀ τ.N_pos).1 τ.load_le
  rw [stray, div_div, ← mul_div_assoc, div_le_iff₀ (mul_pos (mul_pos τ.one_sub_ε_pos τ.N_pos) τ.one_sub_ε_pos)]
  linarith [mul_le_mul_of_nonneg_left size (by positivity : (0 : ℝ) ≤ τ.q * τ.w),
    mul_le_mul_of_nonneg_left load (sq_nonneg (τ.r + 1 : ℝ)), (by positivity : (0 : ℝ) ≤ (τ.r + 1) ^ 2 * τ.w * τ.p),
    mul_le_mul_of_nonneg_left τ.sq_mul_ε_le τ.N_pos.le, mul_le_mul_of_nonneg_left τ.ε_le τ.N_pos.le,
    mul_nonneg τ.N_pos.le (sq_nonneg τ.ε), τ.N_pos]

/-- **Proposition 7.2,** with 3/2 in place of 9/4. -/
theorem Small.mean_fortune_le (small : C.Small) (o : Outcome τ) {k : ℕ} (hk : k ≤ τ.q) : o.mean k C.fortune ≤ 3 / 2 := by
  have nonneg := div_nonneg C.stray_nonneg τ.one_sub_ε_pos.le
  have total {k : ℕ} (hk : k ≤ τ.q) := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) nonneg).trans small.total_drift_le
  suffices o.mean k C.fortune ≤ 1 + 3 / 2 * (k * (C.stray / (1 - τ.ε))) by linarith [total hk]
  induction k with
  | zero => simpa [Outcome.mean_zero] using fortune_start_le
  | succ k ih =>
    have step : o.mean (k + 1) C.fortune ≤ (1 + C.stray / (1 - τ.ε)) * o.mean k C.fortune := by
      rw [Outcome.mean_succ, ← Outcome.mean_const_mul]
      refine Outcome.mean_mono (by omega) fun h valid done => ?_
      split_ifs with bad
      · exact le_mul_of_one_le_left (C.fortune_nonneg h) (le_add_of_nonneg_right nonneg)
      · exact survival_mul_step_le small (Outcome.next_order valid hk (done bad))
    have before := total (k := k) (by omega)
    have ih := ih (by omega)
    generalize C.stray / (1 - τ.ε) = ξ at *
    push_cast
    linarith [mul_le_mul_of_nonneg_left ih nonneg, mul_le_mul_of_nonneg_left before nonneg]

end TweakableRounds.Constraint

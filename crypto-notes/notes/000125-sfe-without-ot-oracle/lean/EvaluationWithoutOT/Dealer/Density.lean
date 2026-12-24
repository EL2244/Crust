import EvaluationWithoutOT.Dealer.Laws
import EvaluationWithoutOT.Background.Independence

/-!
# The referee rarely speaks (Lemma 8.3(b))

As long as `τ` has not been seen to pass, the backup bits are uniform unless `τ` is one of the last two phases. So their
density is nearly constant, and the referee has little to correct.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset

variable (d : Dealer) {x y : Session} {i m v : ℕ} {z z' : Bits}

/-- The cells that determine the backup bits. -/
def Addr.Secret : Addr → Prop
  | .outcome | .time | .coin _ _ => True
  | _ => False

theorem backup_congr (h : ∀ a : Addr, a.Secret → x a = y a) : backup x = backup y := by
  funext j v
  simp only [backup, h .time trivial, h .outcome trivial, h (.coin j v) trivial]

/-- At the stage `i`, the phase `τ` is not yet public, and the bits that have been dealt are those of `z`. -/
def Ongoing (i : ℕ) (z : Bits) (x : Session) : Prop := i / 2 ≤ x .time ∧ AgreeBelow (dealt i) (backup x) z

theorem dependsOn_ongoing (i : ℕ) (z : Bits) : DependsOn (Ongoing i z) {a | a.Secret} := fun x y h => by
  rw [Ongoing, Ongoing, backup_congr h, h .time trivial]

/-- The referee's own cells do not matter for the density. -/
theorem density_eq (i : ℕ) (z : Bits) : d.density i z = 4 ^ dealt i * d.service.sessionLaw.pr (Ongoing i z) := by
  refine congrArg (4 ^ dealt i * ·)
    ((indepCells_randomCells _ _).pr_eq_of_same_cells d.indep (fun a (ha : a.Secret) => ?_) (dependsOn_ongoing i z))
  by_cases h : a ∈ d.dealerCells
  · rw [randomCells_map_of_mem _ h, d.map_cell (d.mem_dealerCells.1 h)]
    cases a <;> first | exact ha.elim | rfl
  · have : a ∉ d.cells := fun h' => (mem_union.1 h').elim h fun h' => by
      obtain ⟨c, -, rfl⟩ := mem_image.1 h'
      exact ha
    exact (randomCells_map_of_notMem _ h).trans (randomCells_map_of_notMem _ this).symm

theorem density_congr (h : AgreeBelow (dealt i) z z') : d.density i z = d.density i z' := by
  rw [density_eq, density_eq]
  exact congrArg _ (Law.pr_congr _ fun x => and_congr_right' ⟨(·.trans h), (·.trans h.symm)⟩)

theorem dealt_mono (h : m ≤ i) : dealt m ≤ dealt i := by unfold dealt; omega

theorem silence_congr (h : AgreeBelow (dealt (m + 1)) z z') : d.silence m z = d.silence m z' := by
  rw [silence, silence, d.density_congr h, d.density_congr (h.mono (dealt_mono (Nat.le_succ m)))]

/-! ## The density is nearly constant -/

/-- The coins that serve as backup bits before `τ`. -/
def earlyBits (x : Session) : Bits := fun j v => x (.coin j v) = 1

theorem agreeBelow_earlyBits (h : v ≤ x .time) : AgreeBelow v (backup x) (earlyBits x) :=
  fun j w hw => ite_eq_left (by omega)

/-- They are uniform. -/
theorem pr_earlyBits (hv : v ≤ d.W + 1) (z : Bits) :
    (d.service.sessionLaw.pr fun x => AgreeBelow v (earlyBits x) z) = (1 / 2) ^ (2 * v) := by
  have each (c : Role × ℕ) (hc : c ∈ univ ×ˢ range v) :
      (d.service.sessionLaw.pr fun x => earlyBits x c.1 c.2 = z c.1 c.2) = 1 / 2 := by
    have early : c.2 < v := mem_range.1 (mem_product.1 hc).2
    refine (d.pr_cell (a := .coin c.1 c.2) (show c.2 ≤ d.W by omega) fun n => decide (n = 1) = z c.1 c.2).trans <|
      (pr_bitLaw (p := 1 / 2) (by norm_num) (by norm_num) _).trans ?_
    cases z c.1 c.2 <;> norm_num
  have all := d.indep.pr_forall (univ ×ˢ range v) (E := fun c x => earlyBits x c.1 c.2 = z c.1 c.2)
    (T := fun c => {.coin c.1 c.2}) (fun c _ x y e => by simp only [earlyBits, e _ rfl])
    (by rintro ⟨j, w⟩ - ⟨j', w'⟩ - _ rfl ⟨⟩; rfl)
  rw [prod_congr rfl each, prod_const, show (univ ×ˢ range v : Finset (Role × ℕ)).card = 2 * v by simp] at all
  simpa only [AgreeBelow, Prod.forall, mem_product, mem_univ, mem_range, true_and] using all

/-- And they are independent of `τ`. -/
theorem pr_time_and_earlyBits (hv : v ≤ d.W + 1) (z : Bits) (E : ℕ → Prop) :
    4 ^ v * (d.service.sessionLaw.pr fun x => E (x .time) ∧ AgreeBelow v (earlyBits x) z) = d.timeLaw.pr E := by
  rw [d.indep.pr_and (T := {.time}) (fun x y e => congrArg E (e _ rfl))
      (fun x y e => by simp only [AgreeBelow, earlyBits, fun j w => e (.coin j w) (by simp)]),
    d.pr_earlyBits hv, d.pr_cell (a := .time) trivial, mul_left_comm, pow_mul, ← mul_pow,
    show (4 : ℝ) * (1 / 2) ^ 2 = 1 by norm_num, one_pow, mul_one]
  rfl

theorem time_pos : ∀ x ∈ d.service.sessionLaw.support, 0 < x .time := Law.pr_eq_one_iff.1
  ((d.pr_cell (a := .time) trivial (0 < ·)).trans ((d.pr_timeLaw 0).trans (by simp [survival, d.W_pos.ne'])))

/-- The bits of the first phase are uniform. -/
theorem density_zero (z : Bits) : d.density 0 z = 1 := by
  rw [density_eq, ← d.timeLaw.pr_true, ← d.pr_time_and_earlyBits (v := dealt 0) (Nat.le_add_left 1 _) z]
  refine congrArg _ (Law.pr_congr_support _ fun x hx => ?_)
  have h := agreeBelow_earlyBits (v := dealt 0) (d.time_pos x hx)
  exact ⟨fun e => ⟨trivial, h.symm.trans e.2⟩, fun e => ⟨Nat.zero_le _, h.trans e.2⟩⟩

/-- If `τ` comes after the phases that have been dealt, then the bits are uniform. -/
theorem le_density (hm : m < 2 * d.W) (hi : i = m ∨ i = m + 1) (z : Bits) : d.survival (m / 2 + 1) ≤ d.density i z := by
  have dealt_eq : dealt i = (i + 1) / 2 + 1 := rfl
  rw [density_eq, ← pr_timeLaw, ← d.pr_time_and_earlyBits (v := dealt i) (by omega) z]
  exact mul_le_mul_of_nonneg_left
    (Law.pr_mono _ fun x ⟨late, agree⟩ => ⟨by omega, (agreeBelow_earlyBits (by omega)).trans agree⟩) (by positivity)

/-- Otherwise `τ` is one of the last two phases, and all but four of the bits are still uniform. -/
theorem density_le (hm : m < 2 * d.W) (hi : i = m ∨ i = m + 1) (z : Bits) :
    d.density i z ≤ d.survival (m / 2 + 1) + 16 * (d.survival (m / 2 - 1) - d.survival (m / 2 + 1)) := by
  have dealt_eq : dealt i = (i + 1) / 2 + 1 := rfl
  let Late (x : Session) := m / 2 + 1 < x .time ∧ AgreeBelow (dealt i) (earlyBits x) z
  let Recent (x : Session) := (m / 2 - 1 < x .time ∧ ¬m / 2 + 1 < x .time) ∧ AgreeBelow (m / 2) (earlyBits x) z
  have late : 4 ^ dealt i * d.service.sessionLaw.pr Late = d.survival (m / 2 + 1) :=
    (d.pr_time_and_earlyBits (by omega) z (m / 2 + 1 < ·)).trans (d.pr_timeLaw _)
  have recent : 4 ^ (m / 2) * d.service.sessionLaw.pr Recent = d.survival (m / 2 - 1) - d.survival (m / 2 + 1) := by
    have split := d.timeLaw.pr_and_add_pr_and_not (m / 2 - 1 < ·) (m / 2 + 1 < ·)
    rw [d.timeLaw.pr_congr (F := (m / 2 + 1 < ·)) fun τ => by omega, pr_timeLaw, pr_timeLaw] at split
    exact (d.pr_time_and_earlyBits (by omega) z fun τ => m / 2 - 1 < τ ∧ ¬m / 2 + 1 < τ).trans (by linarith)
  have either : d.service.sessionLaw.pr (Ongoing i z) ≤
      d.service.sessionLaw.pr Late + d.service.sessionLaw.pr Recent := by
    refine le_trans (Law.pr_mono_support _ fun x hx ⟨ongoing, agree⟩ => ?_) (Law.pr_or_le ..)
    have pos := d.time_pos x hx
    by_cases h : m / 2 + 1 < x .time
    · exact .inl ⟨h, (agreeBelow_earlyBits (by omega)).symm.trans agree⟩
    · exact .inr ⟨⟨by omega, h⟩, (agreeBelow_earlyBits (by omega)).symm.trans (agree.mono (by omega))⟩
  have fourBits : (4 : ℝ) ^ dealt i ≤ 16 * 4 ^ (m / 2) :=
    (pow_le_pow_right₀ (by norm_num) (show dealt i ≤ m / 2 + 2 by omega)).trans (le_of_eq (by ring))
  have := d.service.sessionLaw.pr_nonneg Recent
  grw [density_eq, ← recent, ← late, ← mul_assoc, ← fourBits, either, mul_add]

/-! ## The referee's silence -/

/-- Rejection sampling turns the density `F'` into `T / U` times the density `F`, if both lie between `T` and `U`. It
accepts with the probability `T / U * F / F'`, which is at least `(T / U)²`. -/
private theorem rejection_sampling {T U F F' : ℝ} (nonneg : 0 ≤ T) (h : T ≤ F ∧ F ≤ U) (h' : T ≤ F' ∧ F' ≤ U) :
    F' * (T / U * F / F') = T / U * F ∧ (T / U) ^ 2 ≤ T / U * F / F' ∧ T / U * F / F' ≤ 1 := by
  rcases nonneg.eq_or_lt with rfl | pos
  · simp
  have hF : 0 < F' := pos.trans_le h'.1
  have hU : 0 < U := hF.trans_le h'.2
  refine ⟨by field_simp, ?_, ?_⟩
  · grw [← h.1, h'.2, sq, mul_div_assoc]
  · grw [h.2, ← h'.1, div_mul_cancel₀ T hU.ne', div_self pos.ne']

/-- If the referee is silent, then the bits are as uniform after his step as they were before it. -/
theorem density_mul_silence (hm : m < 2 * d.W) (z : Bits) :
    d.density (m + 1) z * d.silence m z = d.evenness m * d.density m z :=
  (rejection_sampling (sq_nonneg _) ⟨d.le_density hm (.inl rfl) z, d.density_le hm (.inl rfl) z⟩
    ⟨d.le_density hm (.inr rfl) z, d.density_le hm (.inr rfl) z⟩).1

theorem silence_bounds (hm : m < 2 * d.W) (z : Bits) : d.evenness m ^ 2 ≤ d.silence m z ∧ d.silence m z ≤ 1 :=
  (rejection_sampling (sq_nonneg _) ⟨d.le_density hm (.inl rfl) z, d.density_le hm (.inl rfl) z⟩
    ⟨d.le_density hm (.inr rfl) z, d.density_le hm (.inr rfl) z⟩).2

/-- When `n` phases remain, `τ` is one of the last two with conditional probability `O(1 / n)`. -/
theorem le_evenness {n : ℕ} (pos : 0 < n) (remain : m / 2 + n ≤ d.W) : 1 - 64 / (n : ℝ) ≤ d.evenness m := by
  have squares {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (le : b ≤ a) (near : a ≤ b + 2) (large : n ≤ a) :
      1 - 64 / n ≤ (b / c) ^ 2 / ((b / c) ^ 2 + 16 * ((a / c) ^ 2 - (b / c) ^ 2)) := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
    have gap : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    have small : a ^ 2 - b ^ 2 ≤ 4 * a := by nlinarith
    have hU : 0 < b ^ 2 + 16 * (a ^ 2 - b ^ 2) := by nlinarith
    rw [div_pow, div_pow, ← sub_div, ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ (by positivity), sub_le_comm,
      one_sub_div hU.ne', div_le_div_iff₀ hU hn]
    nlinarith [mul_le_mul small large hn.le (by linarith)]
  exact squares (Nat.cast_nonneg _) (Nat.cast_pos.2 d.W_pos) (Nat.cast_le.2 (by omega))
    (by exact_mod_cast (by omega : d.W - (m / 2 - 1) ≤ d.W - (m / 2 + 1) + 2)) (Nat.cast_le.2 (by omega))

/-- **Lemma 8.3(b).** When `n` phases remain, the referee speaks with probability at most `128 / n`. -/
theorem one_sub_silence_le {n : ℕ} (pos : 0 < n) (remain : m / 2 + n ≤ d.W) (z : Bits) :
    1 - d.silence m z ≤ 128 / n := by
  rw [show (128 : ℝ) / n = 2 * (64 / n) by ring]
  nlinarith [d.le_evenness pos remain, (d.silence_bounds (m := m) (by omega) z).1, sq_nonneg (1 - d.evenness m)]

end EvaluationWithoutOT.Dealer

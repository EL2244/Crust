import MerklePuzzles.Cost.Calls
import MerklePuzzles.Cost.Parameters

/-!
# A few more rules for note 000076's calculus of costs

Every cost has the form `n ^ (a + o(1))`, where the scale `n` is `N` or `2 ^ N`, and algorithms are built in an
arbitrary `Model`, of which circuits and programs are the two examples. These are the words that the proofs use.

* `Grows m a`: the number `m` is at most `n ^ (a + o(1))`. It is `Small` if `a = 0`, and `Poly` if there is some `a`.
* `Param m`: the model can compute `m` from `N`.
* `Local f`: each word of the value of `f` costs `n ^ o(1)`. The tactic `locality` proves this by following a formula.
* `Fast a f` and `Samples a f`: the deterministic, or randomized, map `f` has the cost `n ^ (a + o(1))`.
* `Computes good a f`: an algorithm of that cost computes `f` with negligible error at the `good` lengths, which are
  those at which the attacker succeeds.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

theorem clog_eq_log {q : ℕ} (base : 2 ≤ q) (m : ℕ) : Nat.clog q m = Nat.log q ((m - 1) * q) := by
  rcases le_or_gt m 1 with small | large
  · rw [Nat.clog_of_right_le_one small, Nat.sub_eq_zero_of_le small, zero_mul, Nat.log_zero_right]
  refine eq_of_forall_ge_iff fun i => ?_
  rw [Nat.clog_le_iff_le_pow base, ← Nat.lt_add_one_iff (n := i),
    Nat.log_lt_iff_lt_pow base (Nat.mul_ne_zero (by omega) (by omega)), pow_succ, Nat.mul_lt_mul_right (by omega)]
  omega

theorem pow_le_pow_rpow {x y : ℕ} {θ : ℝ} (le : (x : ℝ) ≤ (y : ℝ) ^ θ) (k : ℕ) :
    ((x ^ k : ℕ) : ℝ) ≤ ((y ^ k : ℕ) : ℝ) ^ θ := by
  push_cast
  grw [le, Real.rpow_pow_comm y.cast_nonneg]

variable [Scale] {m q : ℕ → ℕ} {a c w : ℝ}

theorem grows_of_le_rpow {f g : ℕ → ℕ} (h : Grows f a) (pos : 0 < w) (le : ∀ᶠ N in atTop, (g N : ℝ) ≤ (f N : ℝ) ^ w) :
    Grows g (w * a) := by
  refine ⟨mul_nonneg pos.le h.nonneg, fun b hb => ?_⟩
  filter_upwards [h.le (b / w) ((lt_div_iff₀' pos).2 hb), le] with N bound le
  calc (g N : ℝ) ≤ ((scale N : ℝ) ^ (b / w)) ^ w := le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) bound pos.le)
    _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ pos.ne']

theorem small_clog (base : ∀ N, 2 ≤ q N) (hq : Poly q) (hm : Poly m) : Small fun N => Nat.clog (q N) (m N) :=
  have ⟨_, _⟩ := hq
  have ⟨_, _⟩ := hm
  .of_le (fun N => Nat.log (q N) ((m N - 1) * q N)) fun N => (clog_eq_log (base N) _).le

theorem small_clog_two (hm : Poly m) : Small fun N => Nat.clog 2 (m N) :=
  small_clog (fun _ => le_rfl) (.infer fun _ => 2) hm

instance [Small m] [Small q] : Small fun N => max (m N) (q N) := .of_le (fun N => m N + q N) fun _ => by omega

variable [Model]

instance [Param m] [Param q] : Param fun N => max (m N) (q N) := .of_eq (fun N => q N + (m N - q N)) fun _ => by omega

theorem param_clog [Param q] [Param m] (base : ∀ N, 2 ≤ q N) : Param fun N => Nat.clog (q N) (m N) :=
  have : Param fun N => Nat.log (q N) ((m N - 1) * q N) := Param.log base
  .of_eq (h := this) _ fun N => (clog_eq_log (base N) _).symm

instance [Param m] : Param fun N => Nat.clog 2 (m N) := param_clog (q := fun _ => 2) fun _ => le_rfl

/-- Having answered many questions, we can tell whether some answer is yes. -/
theorem computes_any {X J : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (J N)] [∀ N, Numbered (J N)]
    [∀ N, Fintype (J N)] [Index J] [Count J c] {good : Filter ℕ} {answers : ∀ N, X N → J N → Bool}
    (h : Computes good a answers) {yes : ∀ N, X N → Bool} (spec : ∀ N x, yes N x = true ↔ ∃ j, answers N x j = true)
    (le : c ≤ a := by exponents) : Computes good a yes := by
  have := Count.nonneg J
  have total := (Fast.total.mono (b := a)).computes.comp (h.step fun _ _ answers j => (answers j).toNat)
  refine (total.step fun _ _ total => decide (total ≠ 0)).of_eq fun N x => ?_
  rw [Bool.eq_iff_iff, spec, decide_eq_true_eq, Ne, Finset.sum_eq_zero_iff]
  simp

end MaxCutOneWay

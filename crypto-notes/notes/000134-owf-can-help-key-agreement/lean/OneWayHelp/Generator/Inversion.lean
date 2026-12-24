import OneWayHelp.Generator.Forecasts
import Shared.Cryptography.OneWay.NextBits

/-!
# From a predictor to an inverter

The list `stream f` consists of random inner products, first with `f x` and then with `x`. Suppose that a predictor for
one position scores better than it could by being right whenever the position is not fresh. Then it does noticeably well
where the position is fresh, and the Goldreich–Levin decoder finds the string whose inner product stands there. The
string cannot be `f x`, of which the earlier bits say too little. So it is `x`. The inverter guesses the earlier inner
products with `x`, and can afford to because `f x` has many preimages.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Cryptography Hill Finset Function

variable {n k ν : ℕ} (f : Str n → Str n) (i : Fin (3 * n + 1))

/-- The bits before the position `i`, as far as they follow from `y = f x`. The others are taken from the guess `t`. -/
def guessedPrefix (R : Rows n n) (t : Str (3 * n + 1)) (y : Str n) : Str (3 * n + 1) :=
  entriesBefore i fun p => if p.val < n then R p ⬝ᵥ Sum.elim y fun _ => 0 else t p

theorem le_pr_guessedPrefix (R : Rows n n) (x : Str n) :
    1 / 2 ^ (i.val - n) ≤ (unif _).pr fun t => guessedPrefix i R t (f x) = entriesBefore i (Hill.stream f (R, x)) := by
  calc _ = (unif (Str (3 * n + 1))).pr fun t => ∀ p ∈ Ico ⟨n, by omega⟩ i, t p = Hill.stream f (R, x) p := by
        rw [unif_fun, Law.pr_pi_forall_mem (fun _ => unif F2) _ fun p b => b = Hill.stream f (R, x) p]
        simp [pr_unif_eq]
    _ ≤ _ := Law.pr_mono _ fun t right => funext fun p => ite_congr rfl (fun lt => by
        split_ifs with early
        · simp only [Hill.stream, hashed, ite_eq_left early]
        · exact right p (mem_Ico.2 ⟨not_lt.1 early, lt⟩)) fun _ => rfl

/-- To find the hashed string at a fresh position is to invert `f`. -/
theorem pr_finds_le (R : Rows n n) (A : Str (3 * n + 1) → Fin n ⊕ Fin n → F2) :
    ((unif (Str n)).pr fun x => Fresh f k i x ∧ A (entriesBefore i (Hill.stream f (R, x))) = hashed f i x) ≤
      1 / 2 ^ k + 2 ^ k * (unif _).ex fun t => (unif (Str n)).pr fun x =>
        (f fun j => A (guessedPrefix i R t (f x)) (.inr j)) = f x := by
  classical
  by_cases early : i.val < n
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..))
    refine (pr_entriesBefore_le _ i (fun x t => Fresh f k i x ∧ A t = hashed f i x) (ε := 1 / 2 ^ (i.val + k))
      fun t => ?_).trans_eq (by rw [pow_add]; field_simp)
    refine (Law.pr_mono _ fun x h => ?_).trans (pr_value_le f _ fun j => A t (.inl j))
    exact ⟨by have := h.1; omega, by simp [h.2, hashed, early]⟩
  refine le_add_of_nonneg_of_le (by positivity) ?_
  let B (t : Str (3 * n + 1)) (y : Str n) : Str n := fun j => A (guessedPrefix i R t y) (.inr j)
  let d : ℝ := 2 ^ (i.val - n) / 2 ^ k
  have guessed :
      ((unif (Str n)).pr fun x => Fresh f k i x ∧ A (entriesBefore i (Hill.stream f (R, x))) = hashed f i x) *
        (1 / 2 ^ (i.val - n)) ≤ (unif _).ex fun t => (unif (Str n)).pr fun x => d ≤ preimages f x ∧ B t (f x) = x := by
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine le_of_le_of_eq (b := (unif (Str n)).ex fun x => (unif _).pr fun t => d ≤ preimages f x ∧ B t (f x) = x)
      (Law.ex_mono _ fun x => ?_) (Law.ex_comm ..)
    split_ifs with h
    · have many : 2 ^ (i.val - n) ≤ preimages f x * 2 ^ k :=
        calc _ ≤ 2 ^ (Nat.log 2 (preimages f x) + k) := Nat.pow_le_pow_right two_pos (by have := h.1; omega)
          _ ≤ _ := (pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (preimages_pos f x).ne'))
      rw [one_mul]
      refine (le_pr_guessedPrefix f i R x).trans (Law.pr_mono _ fun t right => ⟨?_, ?_⟩)
      · exact (div_le_iff₀ (by positivity)).2 (by exact_mod_cast many)
      · simp only [B, right, h.2, hashed, ite_eq_right early, Sum.elim_inr]
    · exact (zero_mul _).trans_le (Law.pr_nonneg ..)
  have inverts := (unif _).ex_mono fun t => pr_finds_input_mul_le f (B t) d
  rw [Law.ex_mul_const] at inverts
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right guessed (by positivity : 0 ≤ d)).trans inverts) (by positivity : (0 : ℝ) ≤ 2 ^ k))
  simp only [d]
  field_simp

/-- The coins of the Goldreich–Levin decoder: `ν + 1` vectors, and guesses at their inner products. -/
abbrev DecoderCoins (n ν : ℕ) : Type := ((Fin n ⊕ Fin n → F2) × (Fin ν → Fin n ⊕ Fin n → F2)) × F2 × (Fin ν → F2)

/-- The inverter that is built from the predictor `P` for the position `i`. -/
def decode (P : Rows n n × Str (3 * n + 1) → F2) (c : Rows n n × DecoderCoins n ν × Str (3 * n + 1)) (y : Str n) :
    Str n :=
  fun j => glDecode (fun r => P (update c.1 i r, guessedPrefix i c.1 c.2.2 y)) c.2.1.1 c.2.1.2 (.inr j)

/-- The probability that the predictor is right, less the probability that it is wrong. -/
def correlation (P : Rows n n × Str (3 * n + 1) → F2) : ℝ :=
  (unif (Rows n n × Str n)).ex fun w => sign (P (w.1, entriesBefore i (Hill.stream f w))) * sign (Hill.stream f w i)

/-- **A predictor does no better than the stale positions and the inverter allow.** -/
theorem correlation_le (P : Rows n n × Str (3 * n + 1) → F2) {δ : ℝ} (hδ : 0 < δ) (enough : n ≤ δ ^ 2 * 2 ^ ν) :
    correlation f i P ≤ ((unif (Str n)).pr fun x => ¬Fresh f k i x) + 2 * δ + 4 * 2 ^ ν *
      (1 / 2 ^ k + 2 ^ k * (unif _).ex fun c => (unif (Str n)).pr fun x => f (decode (ν := ν) i P c (f x)) = f x) := by
  classical
  let Q (R : Rows n n) (z : Str (3 * n + 1)) (r : Fin n ⊕ Fin n → F2) : F2 := P (update R i r, z)
  have redraw : correlation f i P = (unif (Rows n n)).ex fun R => (unif (Str n)).ex fun x =>
      2 * agreement (Q R (entriesBefore i (Hill.stream f (R, x)))) (hashed f i x) - 1 := by
    rw [correlation, ex_unif_pair, ex_unif_update i]
    refine Law.ex_congr _ fun R => (Law.ex_comm ..).trans (Law.ex_congr _ fun x => ?_)
    have before (r) : entriesBefore i (Hill.stream f (update R i r, x)) = entriesBefore i (Hill.stream f (R, x)) :=
      funext fun p => ite_congr rfl (fun lt => by simp only [Hill.stream, update_of_ne (Fin.ne_of_lt lt)]) fun _ => rfl
    have here (r) : Hill.stream f (update R i r, x) i = r ⬝ᵥ hashed f i x := by simp only [Hill.stream, update_self]
    simp only [before, here, sign_mul_sign, Law.ex_ite, agreement, Q]
    ring
  have decoded (R : Rows n n) (x : Str n) :
      2 * agreement (Q R (entriesBefore i (Hill.stream f (R, x)))) (hashed f i x) - 1 ≤
        (if ¬Fresh f k i x then 1 else 0) + 2 * δ + 4 * 2 ^ ν * (unif (DecoderCoins n ν)).pr fun a =>
          Fresh f k i x ∧ glDecode (Q R (entriesBefore i (Hill.stream f (R, x)))) a.1 a.2 = hashed f i x := by
    generalize Q R (entriesBefore i (Hill.stream f (R, x))) = Q'
    have pos : (0 : ℝ) < 4 * 2 ^ ν := by positivity
    have one : agreement Q' (hashed f i x) ≤ 1 := Law.pr_le_one ..
    have nonneg := mul_nonneg pos.le ((unif (DecoderCoins n ν)).pr_nonneg fun a =>
      Fresh f k i x ∧ glDecode Q' a.1 a.2 = hashed f i x)
    by_cases fresh : Fresh f k i x
    · rw [ite_eq_right (not_not.2 fresh)]
      obtain poor | good := le_total (agreement Q' (hashed f i x) - 1 / 2) δ
      · linarith
      have found := (le_pr_glDecode (ν := ν) hδ (good.trans (le_abs_self _)) (by simp; linarith)).trans
        (Law.pr_mono _ fun a h => And.intro fresh h)
      linarith [(div_le_iff₀' pos).1 found]
    · rw [ite_eq_left fresh]
      linarith
  rw [redraw]
  refine (Law.ex_mono _ fun R => Law.ex_mono _ (decoded R)).trans ?_
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Law.ex_mono _ fun R => (Law.ex_comm ..).trans_le (Law.ex_mono (unif (DecoderCoins n ν)) fun a =>
    pr_finds_le (k := k) f i R fun z => glDecode (Q R z) a.1 a.2)).trans_eq ?_
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]
  refine congrArg (fun x : ℝ => 1 / 2 ^ k + 2 ^ k * x) (Eq.symm ?_)
  exact (ex_unif_pair _).trans (Law.ex_congr _ fun R => ex_unif_pair _)

end OneWayHelp.Generator

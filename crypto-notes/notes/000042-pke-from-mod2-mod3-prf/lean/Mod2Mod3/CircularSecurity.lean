import Mod2Mod3.Hints.Basic
import Mod2Mod3.Hints.OnStrings
import Mod2Mod3.Hints.SparseFunctions
import Mod2Mod3.Prediction.HardKey

/-! # Circular security from the mod-2/mod-3 function

If the function is hard to predict, then the hint problem is hard. For a sum of τ² signs this is `hintIsHard_of_sparse`, whose
reduction costs 2^O(τ). With m rows our function is a sum of m + 1 signs, so we take τ ≈ √m.

`UpExp f α` and `LowExp f α` say that f(n) is at most, or at least, n^(α + o(1)). -/

namespace Mod2Mod3
open Complexity Cryptography Filter Finset Function
open Pke (LowExp UpExp lowExp_floor_rpow upExp_floor_rpow)

/-- The function has small circuits, in the key and the input together. -/
theorem hasCirc_darkMatter (m n : ℕ) :
    HasCirc (uncurry fun k : Fin m × Fin n → F2 => darkMatter m n (.of (curry k))) (m * (2 * n + 82)) := by
  have row (i : Fin m) := (HasCirc.table fun b : F2 => if b ≠ 0 then (1 : F3) else 0).comp <|
    ringCirc_F2.dotProduct (s := 0) (t := 0) (f := fun (w : (Fin m × Fin n → F2) × Str n) j => w.1 (i, j))
      (IsProj.hasCirc (by fun_prop)) IsProj.id.snd.hasCirc
  exact ((ringCirc_F3.sum univ row).congr fun _ => natCast_card_filter ..).mono (le_of_eq (by simp; omega))

/-- Proposition 10.12 in terms of a number τ whose square exceeds both dimensions of the key. -/
theorem hintIsHard_of_hardToPredict : ∃ c, 0 < c ∧ ∀ {s : ℝ} {m : ℕ → ℕ}, s < 1 →
    HardToPredict (fun n => darkMatter (m n) n) (fun n => {unif (Str n)}) s →
    ∀ᶠ n : ℕ in atTop, ∀ τ y L : ℕ, m n < τ ^ 2 → n < τ ^ 2 → c * τ ≤ y → y ≤ L → c * L ≤ ⌊(n : ℝ) ^ s⌋₊ →
      Generic.HintIsHard y L := by
  obtain ⟨c, fromSparse⟩ := hintIsHard_of_sparse
  refine ⟨c + 1, c.succ_pos, fun {s m} s_lt ⟨q, hard⟩ => ?_⟩
  -- Every fixed power of m and n is below 2^τ.
  obtain ⟨τ₀, polynomial⟩ := eventually_atTop.1
    (show ∀ᶠ τ : ℕ in atTop, (τ ^ 2) ^ q + τ ^ 2 * (2 * τ ^ 2 + 82) ≤ 2 ^ τ by growth)
  filter_upwards [hard, eventually_ge_atTop (τ₀ ^ 2 + 1)] with n hard large τ y L rows columns y_ge y_le L_le
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have τ_gt : τ₀ < τ := lt_of_not_ge fun le => by have := Nat.pow_le_pow_left le 2; omega
  replace polynomial := polynomial τ τ_gt.le
  have size : m n * (2 * n + 82) ≤ τ ^ 2 * (2 * τ ^ 2 + 82) := Nat.mul_le_mul rows.le (by omega)
  have key_length : m n * n ≤ m n * (2 * n + 82) := Nat.mul_le_mul_left _ (by omega)
  have linear : τ ^ 2 * 7 ≤ τ ^ 2 * (2 * τ ^ 2 + 82) := Nat.mul_le_mul_left _ (by omega)
  have error : n ^ q ≤ (τ ^ 2) ^ q := Nat.pow_le_pow_left columns.le q
  have level : ⌊(n : ℝ) ^ s⌋₊ ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 (by omega)) s_lt.le)
  rw [add_mul, one_mul] at y_ge L_le
  obtain ⟨Ω, _, _, key, hardKey⟩ := exists_hard_key hard
  refine fromSparse (τ := τ) (F := fun k : Fin (m n) × Fin n → F2 => darkMatter (m n) n (.of (curry k)))
    (key := fun ω => uncurry (key ω)) (fun k => (sparse_darkMatter _).mono rows) (by omega)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) (by omega) ((hasCirc_darkMatter ..).mono (by omega))
    (by omega) y_le (by omega) (hardKey.mono (Nat.pow_le_pow_right two_pos (by omega)) ?_)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n ^ q ≤ 2 ^ τ))

/-- **Proposition 10.12.** -/
theorem hint_problem_is_hard : HintProblemIsHard := by
  obtain ⟨c, -, hints⟩ := hintIsHard_of_hardToPredict
  refine ⟨2 * c, fun s m s_lt tall hard => ?_⟩
  filter_upwards [hints s_lt hard, tall, eventually_ge_atTop 1] with n hints tall one y L y_ge y_le L_le
  have rows := Nat.lt_succ_sqrt' (m n)
  refine .of_strings (hints ((m n).sqrt + 1) y L rows (tall.trans_lt rows) ?_ y_le (Nat.le_floor ?_))
  · have root : ((m n).sqrt : ℝ) ≤ Real.sqrt (m n) := Real.nat_sqrt_le_real_sqrt
    have one : 1 ≤ Real.sqrt (m n) := Real.one_le_sqrt.2 (by exact_mod_cast one.trans tall)
    have : (c : ℝ) * ((m n).sqrt + 1) ≤ y := by push_cast at y_ge; nlinarith [Nat.cast_nonneg (α := ℝ) c]
    exact_mod_cast this
  · push_cast at L_le ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (Nat.cast_nonneg (α := ℝ) L)]

/-- With m ≤ n^μ rows, hardness at the exponent s gives circular security at every exponent γ < 2s/μ. -/
theorem circularSecurity_darkMatter {s μ γ : ℝ} {m : ℕ → ℕ} (s_lt : s < 1) (one_le : 1 ≤ μ) (one_lt : 1 < γ)
    (γ_lt : γ * μ < 2 * s) (rows : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ (n : ℝ) ^ μ)
    (hard : HardToPredict (fun n => darkMatter (m n) n) (fun n => {unif (Str n)}) s) : CircularSecurity γ := by
  obtain ⟨c, c_pos, hints⟩ := hintIsHard_of_hardToPredict
  have s_pos : 0 < s := by nlinarith
  -- For 2^y hidden bits take n = y^ρ. Then √m is far below y, and n^s is far above y^γ.
  obtain ⟨ρ, above, below⟩ := _root_.exists_between ((div_lt_div_iff₀ s_pos (by linarith : 0 < μ)).2 γ_lt)
  have ρ_pos : 0 < ρ := (div_pos (by linarith) s_pos).trans above
  rw [div_lt_iff₀ s_pos] at above
  rw [lt_div_iff₀ (by linarith)] at below
  have n_up := upExp_floor_rpow ρ_pos.le
  have n_low := lowExp_floor_rpow ρ_pos.le
  have τ_low := (LowExp.id.div_const one_pos c_pos).pow 2
  filter_upwards [(n_low.tendsto ρ_pos).eventually ((hints s_lt hard).and rows),
    ((upExp_floor_rpow (β := μ) (by linarith)).comp n_up (by linarith) ρ_pos.le).eventually_lt τ_low
      (by push_cast; linarith),
    n_up.eventually_lt τ_low (by push_cast; nlinarith),
    UpExp.id.eventually_le (lowExp_floor_rpow (by linarith)) one_lt,
    ((upExp_floor_rpow (β := γ) (by linarith)).const_mul c).eventually_le
      ((lowExp_floor_rpow s_pos.le).comp n_low s_pos ρ_pos) (by linarith)]
    with y ⟨hints, rows⟩ few_rows few_columns y_le level
  exact hints (y / c) y _ ((Nat.le_floor rows).trans_lt few_rows) few_columns (Nat.mul_div_le y c) y_le level

end Mod2Mod3

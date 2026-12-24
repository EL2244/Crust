import Mod2Mod3.Prediction.FromPseudorandom
import Mod2Mod3.Prediction.HardKey
import Shared.LinearAlgebra.GrowthTactic

/-! # The conjecture implies that prediction is hard

A weak pseudorandom function is unpredictable. The conjecture speaks only of some lengths, and we reach the others by adding
zero columns to the key. -/

namespace Mod2Mod3
open Complexity Cryptography Filter

/-- The key with e more columns, all zero. -/
def addColumns {m n : ℕ} (e : ℕ) (k : Matrix (Fin m) (Fin n) F2) : Matrix (Fin m) (Fin (n + e)) F2 :=
  .of fun i => Fin.append (k i) 0

theorem darkMatter_addColumns {m n e : ℕ} (k : Matrix (Fin m) (Fin n) F2) (x : Str n) (w : Str e) :
    darkMatter m (n + e) (addColumns e k) (Fin.append x w) = darkMatter m n k x := by
  simp [darkMatter, hammingNorm, addColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Zero columns do not make the function easier to predict, since the further input bits can be drawn as coins. -/
theorem MildlyUnpredictable.add_columns {m n Z : ℕ} {δ : ℝ} (h : MildlyUnpredictable (darkMatter m n) uniformInputs Z δ)
    (e : ℕ) : MildlyUnpredictable (fun k => darkMatter m (n + e) (addColumns e k)) uniformInputs Z δ := by
  intro ι _ few A size
  have each (w : (ι → Str e) × Str e) := h ι few
    (fun p => A (fun i => (Fin.append (p.1 i).1 (w.1 i), (p.1 i).2), Fin.append p.2 w.2)) (size.comp_proj (by fun_prop))
  refine ((unif _).const_le_ex each).trans (le_of_eq ?_)
  rw [Law.ex_comm]
  refine congrArg _ (funext fun k => ?_)
  let join : ((ι → Str e) × Str e) × (ι → Str n) × Str n ≃ (ι → Str n × Str e) × Str n × Str e :=
    { toFun := fun ω => (fun i => (ω.2.1 i, ω.1.1 i), ω.2.2, ω.1.2)
      invFun := fun ω => ((fun i => (ω.1 i).2, ω.2.2), fun i => (ω.1 i).1, ω.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  conv_rhs => rw [error, ← pr_unif_equiv (join.trans
    ((Equiv.piCongrRight fun _ => Fin.appendEquiv n e).prodCongr (Fin.appendEquiv n e))), pr_unif_prod]
  refine Law.ex_congr _ fun w => Law.pr_congr _ fun x => ?_
  show _ ↔ A (examplesAt _ fun i => Fin.append (x.1 i) (w.1 i), Fin.append x.2 w.2) ≠ darkMatter _ _ _ (Fin.append x.2 w.2)
  unfold examplesAt
  simp only [darkMatter_addColumns, uniformInputs]

/-- The conjecture, with any constants, makes the function hard to predict at every exponent below 1. -/
theorem hardToPredict_of_weakPRF {c : ℕ} {L : Set ℕ} {m n : ℕ → ℕ} {s : ℝ} (s_pos : 0 < s) (s_lt : s < 1)
    (dense : HasNoLongGaps L) (lengths : ∀ᶠ l : ℕ in atTop, l ∈ L → l ≤ c * n l ∧ n l ≤ c * l ∧ m l ≤ c * l)
    (secure : ∀ᶠ l : ℕ in atTop, l ∈ L → ∃ Z ≥ 2 ^ (l / c), WeakPRF (darkMatter (m l) (n l)) Z Z (1 / 2)) :
    ∃ m' : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, m' N ≤ N) ∧
      HardToPredict (fun N => darkMatter (m' N) N) (fun N => {unif (Str N)}) s := by
  obtain ⟨l₀, large⟩ := eventually_atTop.1 (lengths.and secure)
  have c_pos : 0 < c := by
    obtain ⟨y, ⟨l, mem, lower, -⟩, y_gt⟩ := (Eventually.and dense (eventually_gt_atTop l₀)).exists
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) ((large l (by omega)).1 mem).1)
  have room : ∀ᶠ N : ℕ in atTop, ⌊(N : ℝ) ^ s⌋₊ + 4 ≤ N / (2 * c) / c := by growth
  have all : ∀ᶠ N : ℕ in atTop, ∃ m', m' ≤ N ∧ ¬Predictable (darkMatter m' N) {unif _} (sizeBound s N) (1 / N ^ 1) := by
    filter_upwards [(Nat.tendsto_div_const_atTop (n := 2 * c) (by omega)).eventually (Eventually.and dense (eventually_ge_atTop l₀)),
      room, eventually_ge_atTop 16] with N ⟨⟨l, mem, lower, upper⟩, y_ge⟩ room N_ge
    -- Take a length l between N/2c and N/c.
    obtain ⟨long, short, rows⟩ := (large l (by omega)).1 mem
    obtain ⟨Z, Z_ge, prf⟩ := (large l (by omega)).2 mem
    have fits : c * l ≤ N := (Nat.mul_le_mul_left c upper).trans (le_trans (le_of_eq (by ring)) (Nat.mul_div_le N (2 * c)))
    replace room : sizeBound s N * 16 ≤ 2 ^ (l / c) :=
      (pow_add 2 _ 4).ge.trans (Nat.pow_le_pow_right two_pos (room.trans (Nat.div_le_div_right lower)))
    have inputs : 2 ^ (l / c) ≤ Fintype.card (Str (n l)) := by
      simpa using Nat.pow_le_pow_right two_pos (Nat.div_le_of_le_mul long)
    have one : 0 < sizeBound s N := Nat.two_pow_pos _
    have collision : (sizeBound s N : ℝ) / Fintype.card (Str (n l)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul]
      exact_mod_cast room.trans inputs
    have unpredictable := (mildlyUnpredictable_of_weakPRF prf (Z := sizeBound s N) (by rw [len_F3]; omega)).mono le_rfl (δ' := 1 / 10)
      (by rw [ZMod.card]; push_cast; linarith)
    have small : 1 / (N : ℝ) ^ 1 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by rw [pow_one]; exact_mod_cast N_ge)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (short.trans fits)
    exact ⟨m l, rows.trans fits, (unpredictable.add_columns e).not_predictable (by linarith)⟩
  obtain ⟨N₀, all⟩ := eventually_atTop.1 all
  choose! m' rows hard using all
  exact ⟨m', eventually_atTop.2 ⟨N₀, rows⟩, 1, eventually_atTop.2 ⟨N₀, hard⟩⟩

end Mod2Mod3

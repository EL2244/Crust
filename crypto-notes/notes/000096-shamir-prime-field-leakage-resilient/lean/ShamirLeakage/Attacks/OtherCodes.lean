import ShamirLeakage.Attacks.OtherCodes.Separation
import ShamirLeakage.Attacks.OtherCodes.Subcode
import ShamirLeakage.Statements

/-!
# A linear threshold scheme that one bit from each share breaks (Theorem A.1)

Each party receives `s + y_a - y_b + y_c - y_d`, for four out of `n / 60` hidden values, and leaks whether its share
lies in a half circle. For a random choice of these, any `t` coordinates are independent (`Forms`) and two opposite
secrets never leak the same bits (`Separation`). A subcode is then MDS (`Subcode`).
-/

namespace ShamirLeakage

open Finset

namespace OtherCodes

variable {n r t : ℕ}

/-- The secret followed by the shares, for all secrets and all hidden values. -/
def sparseCode (F : Type) [Field F] (a : Fin n → Fin 4 → Fin r) : LinearCode F (Fin (n + 1)) where
  carrier := {x | ∃ y : Fin r → F, ∀ i, x i.succ = x 0 + alternating (a i) y}
  zero_mem' := ⟨0, by simp [alternating]⟩
  add_mem' := fun ⟨y, h⟩ ⟨y', h'⟩ => ⟨y + y', fun i => by simp only [Pi.add_apply, h, h', alternating]; ring⟩
  smul_mem' := fun c _ ⟨y, h⟩ => ⟨c • y, fun i => by simp only [Pi.smul_apply, smul_eq_mul, h, alternating]; ring⟩

theorem Expands.interpolates {a : Fin n → Fin 4 → Fin r} (h : Expands a t) (F : Type) [Field F] :
    Interpolates (sparseCode F a) t := fun T hT x => by
  obtain ⟨y, hy⟩ := h.exists_alternating_eq (fun i => x i.succ - x 0) {i | i.succ ∈ T} <|
    hT ▸ card_le_card_of_injOn Fin.succ (fun i hi => by simpa using hi) (Fin.succ_injective n).injOn
  refine ⟨Fin.cons (x 0) fun i => x 0 + alternating (a i) y, ⟨y, by simp⟩, Fin.cases (by simp) fun i hi => ?_⟩
  simp [hy i (by simpa using hi)]

/-- Steps 1 and 2 succeed together with positive probability. -/
theorem exists_parties [NeZero r] (hn : 60 * r ≤ n) (ht : 2 * t ≤ r) (h : 432 * n * t ≤ r ^ 2) :
    ∃ c : Fin n → Party r, Expands (fun i => (c i).1) t ∧ ∀ y y', ∃ i, Separates (c i) y y' := by
  have first : (law fun (c : Fin n → Party r) i => (c i).1) = unif (Fin n → Fin 4 → Fin r) :=
    law_fst_of_bijective (Equiv.arrowProdEquivProdArrow _ _ _).bijective
  have step₁ := (pr_unif_comp first _).trans_le (pr_not_expands_le ht h)
  obtain ⟨c, -, hc⟩ := Law.exists_not_of_pr_lt_one _ <|
    ((Law.pr_or_le _ _ _).trans (add_le_add step₁ (pr_unseparated_le hn))).trans_lt (by norm_num)
  exact ⟨c, by simpa using hc⟩

end OtherCodes

open OtherCodes in
/-- **Theorem A.1.** -/
theorem other_codes_fail : OtherCodesFail := by
  intro n t pos small p _ hp
  replace small : 10 ^ 7 * t ≤ 6 * n := by exact_mod_cast (by linarith : (10 ^ 7 * t : ℝ) ≤ 6 * n)
  have : NeZero (n / 60) := ⟨by omega⟩
  have large : 100 ≤ p := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have grows (m : ℕ) : m ≤ (u + m).choose (u + 1) := by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih => rw [← add_assoc, Nat.choose_succ_succ']; have := Nat.choose_pos (u.le_add_right m); omega
    have := (grows 100).trans (Nat.choose_le_choose (u + 1) (show u + 100 ≤ n + 1 by omega))
    omega
  obtain ⟨c, expands, separates⟩ := exists_parties (n := n) (r := n / 60) (t := t) (by omega) (by omega) <|
    calc 432 * n * t ≤ 432 * (61 * (n / 60)) * t := by gcongr; omega
      _ = n / 60 * (432 * 61 * t) := by ring
      _ ≤ (n / 60) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨code, sub, mds⟩ := (expands.interpolates (ZMod p)).exists_mds_subcode (by rw [ZMod.card]; omega)
  refine ⟨code, fun i => halfCircle (c i), mds, fun x hx x' hx' secret secret' => ?_⟩
  obtain ⟨y, hy⟩ := sub hx
  obtain ⟨y', hy'⟩ := sub hx'
  obtain ⟨i, hi⟩ := separates (fun j => rough (y j)) fun j => rough (y' j)
  exact ⟨i, by rw [hy, hy', secret, secret']; exact hi.halfCircle_ne large⟩

end ShamirLeakage

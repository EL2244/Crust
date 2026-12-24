import Mathlib
import Foundations.Bits.Strings
import Foundations.Circuit.Local
import Foundations.Circuit.Select
import Foundations.Math.Growth
import Foundations.Prob.Plant
import Foundations.Prob.Rare
import Foundations.Prob.XorLemma
import Foundations.Extra

/-! Bounds by powers of two, in which all circuit sizes are measured, and a few other small lemmas. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers
open Pke Finset Function Classical

theorem pbm {a b x y : ℕ} (h : a ≤ 2 ^ x) (h' : b ≤ 2 ^ y) : a * b ≤ 2 ^ (x + y) := by rw [pow_add]; exact Nat.mul_le_mul h h'
theorem pbu {a x : ℕ} (y : ℕ) (h : a ≤ 2 ^ x) (l : x ≤ y := by omega) : a ≤ 2 ^ y := h.trans (Nat.pow_le_pow_right two_pos l)
theorem pbl {a τ : ℕ} (h : a ≤ τ) : a ≤ 2 ^ τ := h.trans Nat.lt_two_pow_self.le
theorem pbp {a τ : ℕ} (h : a ≤ τ) : 2 ^ a ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos h
theorem pbs {a c x : ℕ} (e : ℕ) (h : a ≤ c * 2 ^ x) (l : c ≤ 2 ^ e := by decide) : a ≤ 2 ^ (e + x) := h.trans (pbm l le_rfl)
theorem bk_succ (k : ℕ) : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by have := Nat.two_pow_pos k; rw [pow_succ]; omega
theorem gp_add {x y e : ℕ} (a : x ≤ 2 ^ e) (b : y ≤ 2 ^ e) : x + y ≤ 2 ^ (e + 1) := by rw [pow_succ]; omega
theorem gp_len (n : ℕ) : len (V n) = n := by rw [len_fun, Fintype.card_fin, len_F2, Nat.mul_one]
theorem gp_card (n : ℕ) : Fintype.card (V n) = 2 ^ n := by simp
theorem bk_log : UpExp Nat.log2 0 := upExp_log_two.of_le (.of_forall fun _ => Nat.log2_eq_log_two.le)
theorem dc_prod {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] : (∏ i, ((if P i then (1 : F2) else 0) + 1)) = 1 ↔ ¬∃ i, P i := by
  constructor
  · rintro q ⟨i, p⟩
    rw [Finset.prod_eq_zero (mem_univ i) (by rw [ite_eq_left p]; decide)] at q
    exact absurd q (by decide)
  · exact fun q => Finset.prod_eq_one fun i _ => by rw [ite_eq_right fun p => q ⟨i, p⟩, zero_add]
theorem lw_min {n : ℕ} {P : Fin n → Prop} (j : Fin n) (h : P j) : ∃ j, P j ∧ ∀ l < j, ¬P l :=
  (wellFounded_lt.has_min {j | P j} ⟨j, h⟩).imp fun _ m => ⟨m.1, fun l lt p => m.2 l p lt⟩

end BlockCiphers

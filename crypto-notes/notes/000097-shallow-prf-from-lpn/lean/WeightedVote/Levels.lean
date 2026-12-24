import WeightedVote.Definitions.Security
import Shared.Cryptography.Basic
import Shared.Complexity.Math.Log2

/-!
# Quasi-polynomial security

This level behaves like the polynomial and the sub-exponential one. In particular it survives a reduction with a
polynomial loss, so a theorem is proved once for all three.
-/

namespace WeightedVote
open Complexity Cryptography Filter Shared

variable {P : ℕ → ℕ → ℝ → Prop} {S : ℕ → ℕ}

/-- Every quasi-polynomial size is eventually below one of the sizes in the definition. -/
theorem exists_le_two_pow_log2_pow (hS : QuasiPolyBounded S) : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, S N ≤ 2 ^ N.log2 ^ c := by
  obtain ⟨e, he, le⟩ := quasiPolyBounded_iff.1 hS
  obtain ⟨c, hc⟩ := polylogBounded_iff_le_pow.1 he
  refine ⟨2 * c, (eventually_ge_atTop 4).mono fun N hN => (le N).trans (Nat.pow_le_pow_right two_pos ((hc N).trans ?_))⟩
  have two : 2 ≤ N.log2 := (Nat.le_log2 (by omega)).2 hN
  rw [pow_mul, ← Nat.log2_eq_log_two]
  exact Nat.pow_le_pow_left (by nlinarith) c

/-- Quasi-polynomial security holds against every quasi-polynomial size. -/
theorem QuasiPolynomially.atSize (h : QuasiPolynomially P) (hP : Monotonic P) (hS : QuasiPolyBounded S)
    (pos : ∀ᶠ N in atTop, 0 < S N) : AtSize S P :=
  let ⟨c, le⟩ := exists_le_two_pow_log2_pow hS
  (h c).of_le hP (pos.and le)

instance : Level.IsStandard QuasiPolynomially where
  of_reduces := by
    rintro P Q h ⟨c, r⟩ d
    obtain ⟨e, le⟩ := exists_le_two_pow_log2_pow (S := fun N => max (2 ^ N.log2 ^ d) N ^ c) (by fun_prop)
    filter_upwards [r, le, h e] with N r le h using r _ _ (Nat.two_pow_pos _) le h
  and h h' _ _ c := (h c).and (h' c)
  comp {_ k c} h hP large d := by
    have h := h.atSize (S := fun M => 2 ^ (M ^ c).log2 ^ d) hP (by fun_prop) (.of_forall fun _ => Nat.two_pow_pos _)
    filter_upwards [(tendsto_of_le_pow large).eventually h, large] with N h large
    exact hP.of_le h (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (log2_mono large) d))
  of_exponential h hP c := h.of_le hP <| (eventually_exists_log c 0).mono fun N ⟨l, _, le, small⟩ =>
    have log : N.log2 ≤ l := (log2_mono le).trans_eq Nat.log2_two_pow
    ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left log c).trans small)⟩
  polynomially h hP _ := h.atSize hP (by fun_prop) ((eventually_gt_atTop 0).mono fun _ => Nat.pow_pos)

end WeightedVote

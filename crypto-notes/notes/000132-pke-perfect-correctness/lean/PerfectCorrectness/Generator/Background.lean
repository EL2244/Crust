import PerfectCorrectness.Background.Strings
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Cryptography.Basic
import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.PublicKey.Voting

/-! # Small facts about digits, advice and polynomial bounds -/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Cryptography Finset

/-! ## Digits -/

/-- The `j`th digit of `x` in base `b`. This is Mathlib's `finFunctionFinEquiv.symm`, on plain numbers. -/
def digit (b x j : ℕ) : ℕ := x / b ^ j % b

theorem eq_of_digit_eq {b m x y : ℕ} (hx : x < b ^ m) (hy : y < b ^ m) (h : ∀ j : Fin m, digit b x j = digit b y j) : x = y :=
  Fin.mk.inj_iff.1 <| finFunctionFinEquiv.symm.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) <| funext fun j => Fin.ext (h j)

theorem sum_digits_lt {b m : ℕ} {v : Fin m → ℕ} (hv : ∀ j, v j < b) : ∑ j, v j * b ^ j.val < b ^ m :=
  (finFunctionFinEquiv fun j => ⟨v j, hv j⟩).2

theorem digit_sum {b m : ℕ} {v : Fin m → ℕ} (hv : ∀ j, v j < b) (i : Fin m) : digit b (∑ j, v j * b ^ j.val) i = v i :=
  congr(($(finFunctionFinEquiv.symm_apply_apply fun j => ⟨v j, hv j⟩) i).val)

/-! ## Running times and circuits -/

section
variable {α : Type} {e : α → Tree}

theorem btime_num {n : α → ℕ} {x : ∀ a, Str (n a)} (hn : PTime e n) (hx : PTime e x) : BTime e fun a => num (x a) := by
  unfold num
  polytime

theorem ptime_digit {b x j : α → ℕ} (hb : PTime e b) (pos : ∀ a, 0 < b a) (hx : BTime e x) (hj : PTime e j) :
    PTime e fun a => digit (b a) (x a) (j a) :=
  .modBinary (by polytime) hb pos

theorem ptime_bin {n x : α → ℕ} (hn : PTime e n) (hx : BTime e x) : PTime e fun a => bin (n a) (x a) := by
  have bits : PTime (ext e fun a => Fin (n a)) fun p => (x p.1).testBit p.2 := BTime.testBit (by ptime) (by ptime)
  exact .lam (by ptime) (.ite (.eq bits (.const true)) (.const 1) (.const 0))

end

/-- A polynomial in `ℓ` and `t` is at most a power of `t`, if `ℓ ≤ t`. -/
theorem le_pow_of_pbound {f : ℕ × ℕ → ℕ} (h : PBound enc f) : ∃ a, ∀ ℓ t, 2 ≤ t → ℓ ≤ t → f (ℓ, t) ≤ t ^ a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨4 * c, fun ℓ t two le => (hc _).trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  have : 2 ^ 3 * t ≤ t ^ 4 := Nat.mul_le_mul_right t (Nat.pow_le_pow_left two 3)
  change (enc ℓ).size + (enc t).size + 1 + 1 ≤ _
  rw [size_enc_nat, size_enc_nat]
  omega

/-- **Adleman's argument.** If a random circuit is right on each input with probability 3/4, then the majority of `O(ℓ)` such
circuits is right on all inputs. -/
theorem hasCirc_of_random {Ω : Type} {ℓ s : ℕ} {h : Str ℓ → F2} (μ : Law Ω) {C : Ω → Str ℓ → F2}
    (small : ∀ ω, HasCirc (C ω) s) (right : ∀ x, (μ.pr fun ω => C ω x ≠ h x) ≤ 1 / 4) :
    HasCirc h (8 * (ℓ + 1) * s + (8 * (ℓ + 1) + 2) ^ 3) := by
  have rare (x : Str ℓ) :
      ((μ.iid (Fin (8 * (ℓ + 1)))).pr fun ω => majority (fun i => C (ω i) x) ≠ h x) ≤ 1 / 2 ^ (ℓ + 1) := by
    refine (Voting.pr_wrong μ (C · x) (γ := 1 / 4) (by norm_num) ((right x).trans (by norm_num))).trans ?_
    rw [show (2 * Fintype.card (Fin (8 * (ℓ + 1))) * (1 / 4) ^ 2 : ℝ) = (ℓ + 1 : ℕ) * 1 by
      rw [Fintype.card_fin]; push_cast; ring, Real.exp_neg, Real.exp_nat_mul, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _)
  obtain ⟨ω, hω⟩ := Law.exists_forall_not _ <| (sum_le_sum fun x _ => rare x).trans_lt <| by
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_lt_one (by positivity)]
    exact_mod_cast Nat.pow_lt_pow_succ one_lt_two
  exact (hasCirc_majority_of (fun i => small (ω i)) (Fintype.card_fin _).le).congr fun x => (not_not.1 (hω x)).symm

end PerfectCorrectness.Generator

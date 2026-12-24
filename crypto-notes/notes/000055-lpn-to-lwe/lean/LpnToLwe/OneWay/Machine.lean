import LpnToLwe.OneWay.Compile
import LpnToLwe.OneWay.Simulation
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic

/-!
# A one-way function in linear space

Section 14.1. A machine that takes space `O(ℓ)` and time `T` gives a program with `O(ℓ)` registers and at most `T² ℓ³`
steps. The program runs the machine once for each output bit, so it does not reveal when the bit was printed.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Real

/-- It does not matter whether the input bits are Booleans or elements of `F₂`. -/
theorem oneWay_on_strings {ℓ S : ℕ} {ε : ℝ} {Y : Type} [Bits Y] {f : (Fin ℓ → Bool) → Y} (h : OneWay f S ε) :
    OneWay (fun σ : Str ℓ => f fun r => σ r = 1) S ε := fun A hA => by
  let e : F2 ≃ Bool := ⟨(· = 1), fun b => if b then 1 else 0, by decide, by decide⟩
  have same : IsProj fun (σ : Str ℓ) r => e (σ r) := fun j =>
    .inl ⟨⟨j.1, ()⟩, funext fun σ => (e.left_inv (σ j.1)).symm⟩
  have := h _ (same.comp_circ hA)
  rwa [← pr_unif_equiv (Equiv.piCongrRight fun _ => e)] at this

/-- The steps of the program: `T` output symbols of two bits, and a whole run of the machine for each bit. -/
private theorem steps_le {ℓ K : ℕ} (T : ℕ) (large : 4 * K ^ 2 + 42 ≤ ℓ) :
    len (Fin T → Option Bool) * ((T + 1) * (K * ℓ * (K * ℓ)) + 10 + 1) ≤ T ^ 2 * ℓ ^ 3 := by
  rw [len_fun, Fintype.card_fin, show len (Option Bool) = 2 from (Nat.card_sum (α := Unit) (β := Unit)).trans (by simp)]
  rcases T.eq_zero_or_pos with h | h
  · simp [h]
  have : 1 ≤ T * ℓ ^ 2 := Nat.mul_pos h (Nat.pow_pos (by omega))
  calc _ ≤ T * 2 * ((T + T) * (K * ℓ * (K * ℓ)) + 20 * (T * ℓ ^ 2) + T * ℓ ^ 2) := by gcongr <;> omega
    _ = T ^ 2 * (ℓ ^ 2 * (4 * K ^ 2 + 42)) := by ring
    _ ≤ _ := by rw [pow_succ ℓ 2]; gcongr

/-- If a machine computes a one-way function of `ℓ` bits in space `b ℓ` and time `T < 2 ^ ℓ`, then `ℓ` is a good length,
with `O(ℓ)` registers and `T² ℓ³` steps. -/
theorem goodLength_of_machine (M : TuringMachine) (b : ℕ) : ∃ B : ℕ, ∀ᶠ ℓ : ℕ in atTop,
    ∀ (f : (Fin ℓ → Bool) → List Bool) (T : ℕ) (h : ℝ), T < 2 ^ ℓ → 200 ≤ h →
      (∀ x, M.Outputs (List.ofFn x) (f x) T ∧ M.UsesSpace (List.ofFn x) (b * ℓ)) →
      OneWay (fun x (i : Fin T) => (f x)[i.val]?) ⌊(2 : ℝ) ^ h⌋₊ (1 / 2) →
      ∀ time : ℝ, (T ^ 2 * ℓ ^ 3 : ℕ) ≤ time → GoodLength ℓ h (B * ℓ) time := by
  obtain ⟨C, simulate⟩ := Simulation.computes_output M
  obtain ⟨K, hK⟩ : ∃ K, C * (b + 3) = K := ⟨_, rfl⟩
  refine ⟨3 * K + 12, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * K ^ 2 + 42)] with ℓ large f T h counter secure computes hard time htime
  have one : 1 ≤ ℓ := by omega
  have width : C * (b * ℓ + 2 * ℓ + 1) ≤ K * ℓ := by rw [← hK, mul_assoc]; gcongr; linarith only [one]
  have registers : ℓ + (3 * (K * ℓ) + 10) + 1 ≤ (3 * K + 12) * ℓ := by linarith only [one]
  refine goodLength_of_oneWay (S := 3 * (K * ℓ) + 10) (fun j => ?_) (oneWay_on_strings hard) secure
    (by exact_mod_cast registers) ((Nat.cast_le.2 (steps_le T large)).trans htime)
  have run := simulate ℓ (b * ℓ + 2 * ℓ) T j.1 (by omega) (counter.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    j.1.2.le (fun σ t k => ((computes _).2 t k).trans (Nat.le_add_right _ _)) (bit j.2)
  exact (run.le (by omega) (by gcongr _ * (?_ * ?_) + _)).congr fun σ =>
    congrArg (fun y : List Bool => bit j.2 y[j.1.val]?) (computes _).1.2

/-- **Section 14.1.** The machine of Theorem 1.3 gives `OneWay(Ω(ℓ), O(ℓ), 2 ^ o(ℓ))`. -/
theorem LinearSpaceOneWay.weak (h : LinearSpaceOneWay) : WeakLinearSpaceOneWay := by
  obtain ⟨M, f, a, b, T, ha, slow, computes, hard⟩ := h
  obtain ⟨B, good⟩ := goodLength_of_machine M b
  have small : Tendsto (fun ℓ : ℕ => logb 2 ℓ / ℓ) atTop (nhds 0) := by growth
  refine ⟨a, B, fun ℓ => logb 2 (T ℓ) / ℓ * 2 + logb 2 ℓ / ℓ * 3, ha,
    by simpa using (slow.mul_const 2).add (small.mul_const 3), ?_⟩
  filter_upwards [good, computes, hard, slow.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0,
    show ∀ᶠ ℓ : ℕ in atTop, 200 ≤ a * ℓ by growth] with ℓ good computes hard short hℓ secure
  have pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have time : T ℓ ≤ (2 : ℝ) ^ logb 2 (T ℓ) := by
    rcases (T ℓ).eq_zero_or_pos with h | h
    exacts [by simp [h], (two_rpow_logb (Nat.cast_pos.2 h)).ge]
  have counter : T ℓ < 2 ^ ℓ := by
    exact_mod_cast time.trans_lt (rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one pos).1 short))
  refine ⟨ℓ, le_rfl, by omega, good _ _ _ counter secure computes hard _ ?_⟩
  calc _ ≤ ((2 : ℝ) ^ logb 2 (T ℓ)) ^ 2 * ((2 : ℝ) ^ logb 2 ℓ) ^ 3 := by rw [two_rpow_logb pos]; push_cast; gcongr
    _ = _ := by
      simp only [← rpow_natCast, ← rpow_mul zero_le_two, ← rpow_add two_pos]
      congr 1; push_cast; field_simp

end LpnToLwe

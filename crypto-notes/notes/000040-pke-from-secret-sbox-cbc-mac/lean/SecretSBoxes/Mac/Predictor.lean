import SecretSBoxes.Mac.CutTheChain
import SecretSBoxes.Mac.HiddenSBox
import SecretSBoxes.Prediction

/-!
# A predictor would reveal the S-box (Section 2.3, Proposition 8.5(a))

Fix one `u`, and predict `S e + Q u` for every word `e`. If all the predictions are right, they are the table of `S` plus a
constant word. The paper takes a majority over several `u`, which tolerates a larger error; we do not need that.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Mac
open Complexity Filter

/-- If the S-box is hidden, some bit of the secret function is slightly hard to predict. -/
theorem some_bit_is_hard_to_predict {n w M Z Z' : ℕ} {μ : Law (SBox w)} {error : ℝ} (hides : Hides n M Z' μ)
    (room : w * (N w * Z) ≤ Z') (few : w * N w * error ≤ 1 / 4) :
    ∃ j : Fin w, HardToPredict (μ.map fun S (p : Point n w) => secondWord S p j) M Z error := by
  refine exists_hardToPredict μ (fun S => samples (secondWord (n := n) S) M) (fun j S p => secondWord S p j)
    (fun j examples i => ((examples i).1, (examples i).2 j)) (fun e : Word w => Equiv.addRight (e, 0))
    (fun _ => by fun_prop) (fun _ _ => rfl) (by rwa [card_word, Fintype.card_fin]) fun p A small => ?_
  rw [card_word, Fintype.card_fin] at small
  have read : IsProj fun (y : Fin w → Word w → F2) v j => y j (p.1 + v) := by fun_prop
  refine le_trans (Law.ex_mono _ fun S => Law.pr_mono _ fun examples right => ?_)
    (hides _ fun _ => (read.comp_circ small).mono room)
  refine ⟨0, tag S.symm p.2, fun v => ?_⟩
  have predicted : (fun j => A examples j (p.1 + v)) = S v + tag S.symm p.2 := by
    funext j
    simp [right, secondWord]
  rw [predicted, add_add_cancel_right]

/-- **The first requirement.** That bit is a sum of `N ^ (k + 1)` products of `k + 1` lookups, for `k` about `√r`. -/
theorem sum_is_unpredictable {n k : ℕ} (ρ : ℝ) (two_le : 2 ≤ k) (covers : n + 1 ≤ (k + 1) * k) :
    Implies ρ (SBoxIsHidden n) (UnpredictableSum (k + 1) (k + 1)) := by
  refine ⟨2, (eventually_ge_atTop 2).mono fun w large Z _ Z' room ⟨μ, hides⟩ => ?_⟩
  have short : w ≤ N w := Nat.lt_two_pow_self.le
  have few : w * N w * 4 ≤ N w ^ (k + 1) := calc
    _ ≤ N w * N w * N w := Nat.mul_le_mul (Nat.mul_le_mul_right _ short) (Nat.pow_le_pow_right two_pos large)
    _ = N w ^ 3 := by generalize N w = x; ring
    _ ≤ _ := Nat.pow_le_pow_right (N_pos w) (by omega)
  obtain ⟨j, hard⟩ := some_bit_is_hard_to_predict (Z := Z) (error := 1 / N w ^ (k + 1)) hides
    (le_trans (by rw [sq, mul_comm Z, mul_assoc]; exact Nat.mul_le_mul_right _ short) room)
    (by rw [mul_one_div, div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 (N_pos w)) _) four_pos, one_mul]; exact_mod_cast few)
  refine ⟨Point n w, inferInstance, inferInstance, inferInstance, piece k, _, piece_isProj k, fun f drawn => ?_, hard⟩
  obtain ⟨S, _, rfl⟩ := Law.mem_support_map.1 drawn
  exact secondWord_isSumOfProducts (by omega) covers S j

end SecretSBoxes.Mac

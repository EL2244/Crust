import SecretSBoxes.Cipher.HiddenSecret
import SecretSBoxes.Cipher.MultiplyOut
import SecretSBoxes.Prediction

/-!
# A predictor would reveal the changes that cancel (Proposition 9.5(a))

Fix one point, and predict the value after every change of two words of a sum. If all the predictions are right, then the
changes that cancel are those that leave the prediction the same.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Filter Fintype
variable {n w : ℕ}

/-- Add `d` to two words of one sum. -/
def shiftTwo (j : Others n) (d : Word w × Word w) : Point (Others n) w ≃ Point (Others n) w where
  toFun p := write Sum.isRight j (d + twoWords Sum.isRight j p) p
  invFun p := write Sum.isRight j (-d + twoWords Sum.isRight j p) p
  left_inv p := by simp only [twoWords_write, neg_add_cancel_left, write_write, write_twoWords]
  right_inv p := by simp only [twoWords_write, add_neg_cancel_left, write_write, write_twoWords]

/-- Each bit of each function, after each change of two words. -/
abbrev Predictions (n w : ℕ) : Type := MiddleBox n × Fin w → Others n × Word w × Word w → F2

/-- The predicted value at the point `p`, after writing `e` into it. -/
def predicted (p : Point (Others n) w) (l : MiddleBox n) (j : Others n) (e : Word w × Word w) (y : Predictions n w) : Word w :=
  fun t => y (l, t) (j, e - twoWords Sum.isRight j p)

/-- Answer each question with the first word that leaves the prediction the same. -/
def secretFrom (p : Point (Others n) w) (y : Predictions n w) (q : Question n w) : Word w :=
  pick (fun v => predicted p q.1 q.2.1 (v, 0) y = predicted p q.1 q.2.1 q.2.2 y) fun v => v

theorem secretFrom_eq (κ : FullKey n w) {p : Point (Others n) w} {y : Predictions n w}
    (right : ∀ l q, y l q = (κ.link l.1).eval (shiftTwo q.1 q.2 p) l.2) : secretFrom p y = κ.secret := funext fun q => by
  have value (l j e) : predicted p l j e y = (κ.link l).eval (write Sum.isRight j e p) := funext fun t =>
    (right _ _).trans (congrArg (fun e => (κ.link l).eval (write Sum.isRight j e p) t) (sub_add_cancel _ _))
  simp only [secretFrom, value, TwoSums.eval_write_eq_iff]
  exact pick_eq ⟨_, rfl⟩ fun _ same => same

theorem secretFrom_circuit (n : ℕ) : ∃ s : ℕ → ℕ, (∀ w (p : Point (Others n) w), HasCirc (secretFrom p) (s w)) ∧ PolyInN s := by
  have free {w} (p : Point (Others n) w) (l j e) : HasCirc (predicted p l j e) 0 :=
    wires _ (by unfold predicted; fun_prop)
  have all w (p : Point (Others n) w) := HasCirc.pi_const fun q : Question n w =>
    pick_circuit (fun v => .eq (free p q.1 q.2.1 (v, 0)) (free p q.1 q.2.1 q.2.2)) (fun v _ => v) fun _ => .const _
  exact ⟨_, all, by poly_in_N⟩

/-- If the secret is hidden, some bit of the function of some middle S-box is slightly hard to predict. -/
theorem some_bit_is_hard_to_predict {M Z Z' s : ℕ} {μ : Law (FullKey n w)} {error : ℝ} (hides : Hides M Z' μ)
    (reads : ∀ p : Point (Others n) w, HasCirc (secretFrom p) s)
    (room : s + card (MiddleBox n × Fin w) * (card (Others n × Word w × Word w) * Z) ≤ Z')
    (few : card (MiddleBox n × Fin w) * card (Others n × Word w × Word w) * error ≤ 1 / 4) :
    ∃ l : MiddleBox n × Fin w, HardToPredict (μ.map fun κ p => (κ.link l.1).eval p l.2) M Z error := by
  let oneBit (t : Fin w) (examples : Fin M → Point (Others n) w × Word w) i := ((examples i).1, (examples i).2 t)
  have free (l : MiddleBox n × Fin w) : IsProj fun data : Data (n + 2) w M => oneBit l.2 fun i => asExample l.1 (data i) :=
    IsProj.comp (g := oneBit l.2) (by unfold oneBit; fun_prop) (.pi fun i => (asExample_isProj l.1).comp (.apply i))
  have examples (l : MiddleBox n × Fin w) (κ : FullKey n w) :
      ((samples κ.cipher M).map fun data => oneBit l.2 fun i => asExample l.1 (data i)) =
        samples (fun p => (κ.link l.1).eval p l.2) M := by
    rw [← Law.map_map _ _ (oneBit l.2), samples_as_examples]
    exact law_map _ _
  refine exists_hardToPredict (L := MiddleBox n × Fin w) (Q := Others n × Word w × Word w) μ _ _ _
    (fun q => shiftTwo q.1 q.2) free examples few fun p A small => ?_
  exact le_trans (Law.ex_mono _ fun κ => Law.pr_mono _ fun _ => secretFrom_eq κ) (hides _ (((reads p).comp small).mono room))

/-- **The first requirement.** That bit is a sum of `N ^ t` products of `2 K - 1` lookups, for `t` about `2 log K`. -/
theorem sum_is_unpredictable {t : ℕ} (ρ : ℝ) (large : (2 * (n + 2)) ^ 2 ≤ 2 ^ t) :
    Implies ρ (SecretIsHidden n) (UnpredictableSum (2 * n + 3) t) := by
  obtain ⟨s, reads, _⟩ := secretFrom_circuit n
  obtain ⟨loss, bound⟩ : PolyInN fun w => s w + card (MiddleBox n × Fin w) * card (Others n × Word w × Word w) := by poly_in_N
  have others : card (Others n) = 2 * n + 1 := by rw [card_sum, card_fin, card_fin]; omega
  have four_le : 4 ≤ t := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left (by omega : 4 ≤ _) 2).trans large)
  refine ⟨loss, ?_⟩
  filter_upwards [eventually_ge_atTop 1, for_large_N (eventually_ge_atTop (card (MiddleBox n) * card (Others n) * 4))]
  intro w long many Z pos Z' room ⟨μ, hides⟩
  have few : card (MiddleBox n × Fin w) * card (Others n × Word w × Word w) * 4 ≤ N w ^ t := calc
    _ = card (MiddleBox n) * card (Others n) * 4 * w * (N w * N w) := by
      rw [card_prod (MiddleBox n), card_prod (Others n), card_prod (Word w), card_word, card_fin]
      ac_rfl
    _ ≤ N w * N w * (N w * N w) := Nat.mul_le_mul_right _ (Nat.mul_le_mul many Nat.lt_two_pow_self.le)
    _ = N w ^ 4 := by rw [← sq, ← sq, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (N_pos w) four_le
  have size (a b c : ℕ) : a + b * (c * Z) ≤ Z * (a + b * c) := by linarith only [Nat.le_mul_of_pos_left a pos]
  obtain ⟨l, hard⟩ := some_bit_is_hard_to_predict (error := 1 / N w ^ t) hides (reads w)
    ((size _ _ _).trans ((Nat.mul_le_mul_left Z (bound w long)).trans room))
    (by rw [mul_one_div, div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 (N_pos w)) _) four_pos, one_mul]; exact_mod_cast few)
  rw [show 2 * n + 3 = card (Bool ⊕ Others n) by rw [card_sum, card_bool, others]; omega]
  refine ⟨Point (Others n) w, inferInstance, inferInstance, inferInstance, piece t, _, piece_isProj t, fun f drawn => ?_, hard⟩
  obtain ⟨κ, _, rfl⟩ := Law.mem_support_map.1 drawn
  exact (κ.link l.1).isSumOfProducts (by rw [others]; exact large) l.2

end SecretSBoxes.Cipher

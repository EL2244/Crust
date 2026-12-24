import CipherToDecoding.LowerBound.Balanced

/-!
# An inner bit is unbiased if it is far enough from a set of low order

Each round has a fresh matrix and halves the order, in either direction. After `a` rounds a set of order `2 ^ a` has
order one, and one more matrix makes the sum of any inner bit over the set nearly unbiased.
-/

noncomputable section
namespace CipherToDecoding.LowerBound
open Complexity Finset Function Matrix

variable {E : Cipher} {I : Type} [Fintype I] {w : I → F2} {a : ℕ}

/-- The blocks `Y` are the blocks `X` after one of the matrices, or its inverse, on which `X` does not depend. -/
def AfterMatrix (X Y : E.Matrices → I → Block E.n) : Prop :=
  ∃ (r : Fin E.rounds) (φ : GL (ZMod E.n) F2 ≃ GL (ZMod E.n) F2) (k k' : Block E.n),
    (∀ L A, X (update L r A) = X L) ∧ ∀ L i, Y L i = (φ (L r)).val *ᵥ (X L i + k) + k'

namespace AfterMatrix
variable {X Y : E.Matrices → I → Block E.n} (h : AfterMatrix X Y)
include h

/-- The matrix can be drawn afresh. -/
theorem ex_eq : ∃ k k', ∀ F : (I → Block E.n) → ℝ, ((unif E.Matrices).ex fun L => F (Y L)) =
    (unif E.Matrices).ex fun L => (unif (GL (ZMod E.n) F2)).ex fun A => F fun i => A.val *ᵥ (X L i + k) + k' := by
  obtain ⟨r, φ, k, k', free, eq⟩ := h
  refine ⟨k, k', fun F => ?_⟩
  rw [unif_fun, Law.ex_pi_update _ r]
  refine Law.ex_congr _ fun L => Eq.trans ?_ (ex_unif_equiv φ _)
  refine Law.ex_congr _ fun A => congrArg F (funext fun i => ?_)
  rw [eq, free, update_self]

/-- Lemma 17.6(a), inside the cipher. -/
theorem pr_order (d : ℕ) : ((unif E.Matrices).pr fun L => ¬OrderLE w (fun i => sboxes (Y L i)) d) ≤
    4 * (2 ^ d * (7 / 8) ^ (E.n / 3)) + (unif E.Matrices).pr fun L => ¬OrderLE w (X L) (2 * d) := by
  classical
  obtain ⟨k, k', eq⟩ := h.ex_eq
  rw [Law.pr_eq, eq fun y => if ¬OrderLE w (fun i => sboxes (y i)) d then 1 else 0]
  simp only [← Law.pr_eq]
  exact Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun L low =>
    ((not_not.1 low).add_const k).pr_round k'

/-- Lemma 17.6(b), inside the cipher. -/
theorem abs_bias_le (even : ∑ i, w i = 0) {g : Block E.n → F2} (flip : HasFlip g) :
    |(unif E.Matrices).ex fun L => bitSign (∑ i, w i * g (Y L i))| ≤
      8 / 2 ^ E.n + (unif E.Matrices).pr fun L => ¬OrderLE w (X L) 1 := by
  obtain ⟨k, k', eq⟩ := h.ex_eq
  rw [eq fun y => bitSign (∑ i, w i * g (y i))]
  exact (Law.abs_ex_le _ _).trans <| Law.ex_le_add_pr _ (by positivity)
    (fun _ => Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le) fun L low =>
      ((not_not.1 low).add_const k).abs_bias_le (g := fun v => g (v + k')) even
        (flip.imp fun Δ flip v => (congrArg g (add_right_comm v Δ k')).trans (flip _))

end AfterMatrix

/-- The bias that remains after the rounds, for a set that starts with order `2 ^ a`. -/
def roundsBias (E : Cipher) (a : ℕ) : ℝ := 8 / 2 ^ E.n + E.rounds * (4 * (2 ^ 2 ^ a * (7 / 8) ^ (E.n / 3)))

/-- The argument for both directions. Matrices take `X j` to `Y j`, and the S-boxes take `Y j` to `X (j + 1)`. -/
theorem abs_bias_after_rounds (X Y : ℕ → E.Matrices → I → Block E.n) {m : ℕ} (matrix : ∀ j ≤ m, AfterMatrix (X j) (Y j))
    (layer : ∀ j L, X (j + 1) L = fun i => sboxes (Y j L i)) (start : ∀ L, OrderLE w (X 0 L) (2 ^ a)) (far : a ≤ m)
    (inside : m ≤ E.rounds) (even : ∑ i, w i = 0) {g : Block E.n → F2} (flip : HasFlip g) :
    |(unif E.Matrices).ex fun L => bitSign (∑ i, w i * g (Y m L i))| ≤ roundsBias E a := by
  have halving (j : ℕ) (hj : j ≤ m) : ((unif E.Matrices).pr fun L => ¬OrderLE w (X j L) (2 ^ (a - j))) ≤
      j * (4 * (2 ^ 2 ^ a * (7 / 8) ^ (E.n / 3))) := by
    induction j with
    | zero => rw [Law.pr_eq_zero _ fun L h => h (start L), Nat.cast_zero, zero_mul]
    | succ j ih =>
      simp only [layer]
      rw [Nat.cast_succ, add_one_mul, add_comm (j * _ : ℝ)]
      refine ((matrix j (by omega)).pr_order _).trans (add_le_add ?_ (le_trans (Law.pr_mono _ fun L => mt fun low =>
        OrderLE.mono low ((Nat.pow_le_pow_right two_pos (by omega)).trans_eq (pow_succ' 2 _))) (ih (by omega))))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))) (by positivity)) (by norm_num)
  have last := halving m le_rfl
  rw [Nat.sub_eq_zero_of_le far] at last
  exact ((matrix m le_rfl).abs_bias_le even flip).trans
    (add_le_add le_rfl (last.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 inside) (by positivity))))

/-- Forwards, from distinct plaintexts, whose order is at most the logarithm of their number. -/
theorem abs_bias_forwards (b : E.InnerBit) (late : a < b.round) {P : I → Block E.n} (distinct : Injective P)
    (few : Fintype.card I < 2 ^ 2 ^ a) (nonzero : w ≠ 0) (even : ∑ i, w i = 0) :
    |(law fun ω : E.Instance => b.value ω ∘ P).bias w| ≤ roundsBias E a := by
  rw [Law.bias, ex_law, ex_unif_pair]
  refine Law.abs_ex_le_const _ fun K => ?_
  have rounds (m : ℕ) (hm : m < E.rounds) (far : a ≤ m) {g : Block E.n → F2} (flip : HasFlip g) :=
    abs_bias_after_rounds (fun j L i => sboxes (E.state (K, L) (P i) j)) (fun j L i => E.state (K, L) (P i) (j + 1))
      (m := m) (fun j hj => ⟨⟨j, by omega⟩, .refl _, 0, E.roundKey (Fin.succ ⟨j, by omega⟩) K,
        fun L A => funext fun i => congrArg _ (E.state_congr K _ fun r hr => update_of_ne (Fin.ne_of_lt hr) _ _),
        fun L i => by rw [add_zero]; exact E.state_succ (K, L) _ ⟨j, by omega⟩⟩)
      (fun _ _ => rfl)
      (fun L => orderLE_of_injective (E.sboxes_involutive.injective.comp ((E.state_bijective (K, L) 0).1.comp distinct))
        nonzero (hammingNorm_le_card_fintype.trans_lt few))
      far hm.le even flip
  obtain ⟨⟨t, ht⟩, _ | _, form, ne⟩ := b <;> dsimp only at late
  · have := rounds (t - 1) (by omega) (by omega) (hasFlip_dotProduct_sboxes E ne)
    rw [Nat.sub_add_cancel (by omega)] at this
    simpa only [dotProduct, Function.comp_apply, Cipher.InnerBit.value, Bool.false_eq_true, ite_false] using this
  · simpa only [dotProduct, Function.comp_apply, Cipher.InnerBit.value, ite_true]
      using rounds t ht late.le (hasFlip_dotProduct ne)

/-- Computed from the ciphertext, a state depends only on the later matrices. -/
theorem state_decrypt_update (K C : Block E.n) (L : E.Matrices) (r : Fin E.rounds) (A : GL (ZMod E.n) F2) {j : ℕ}
    (later : r + j < E.rounds) : E.state (K, update L r A) (E.decrypt (K, update L r A) C) (E.rounds - j) =
      E.state (K, L) (E.decrypt (K, L) C) (E.rounds - j) := by
  induction j with
  | zero => exact (E.state_decrypt _ C).trans (E.state_decrypt (K, L) C).symm
  | succ j ih =>
    have back (ω P) := E.state_eq_of_succ ω P ⟨E.rounds - (j + 1), by omega⟩
    dsimp only at back
    rw [back, back (K, L)]
    simp only [show E.rounds - (j + 1) + 1 = E.rounds - j by omega, ih (by omega)]
    rw [update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))]

/-- Backwards, from ciphertexts that have low order after the last step is undone. -/
theorem abs_bias_backwards (b : E.InnerBit) (early : b.round + a + 2 ≤ E.rounds) (C : I → Block E.n)
    (even : ∑ i, w i = 0) :
    |(law fun ω : E.Instance => b.value ω ∘ E.decrypt ω ∘ C).bias w| ≤
      roundsBias E a + (unif (Block E.n)).pr fun k => ¬OrderLE w (fun i => chiInv (C i + k)) (2 ^ a) := by
  rw [Law.bias, ex_law, ex_unif_pair, ← pr_unif_equiv E.finalKey]
  refine (Law.abs_ex_le _ _).trans <| Law.ex_le_add_pr _ (by unfold roundsBias; positivity)
    (fun _ => Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le) fun K low => ?_
  let X (j : ℕ) (L : E.Matrices) (i : I) := E.state (K, L) (E.decrypt (K, L) (C i)) (E.rounds - j)
  have rounds (m : ℕ) (hm : m < E.rounds) (far : a ≤ m) {g : Block E.n → F2} (flip : HasFlip g) :=
    abs_bias_after_rounds X (fun j L i => sboxes (X (j + 1) L i)) (m := m)
      (fun j hj => ⟨⟨E.rounds - (j + 1), by omega⟩, .inv _, E.roundKey (Fin.succ ⟨E.rounds - (j + 1), by omega⟩) K, 0,
        fun L A => funext fun i => state_decrypt_update K _ L _ A (by dsimp only; omega), fun L i => by
          have back := E.state_eq_of_succ (K, L) (E.decrypt (K, L) (C i)) ⟨E.rounds - (j + 1), by omega⟩
          dsimp only [X] at back ⊢
          rw [back, E.sboxes_involutive, add_zero]
          simp only [show E.rounds - (j + 1) + 1 = E.rounds - j by omega, Equiv.inv_apply]⟩)
      (fun _ _ => funext fun _ => (E.sboxes_involutive _).symm)
      (fun L => by simpa only [X, Nat.sub_zero, E.state_decrypt] using not_not.1 low) far hm.le even flip
  obtain ⟨⟨t, ht⟩, _ | _, form, ne⟩ := b <;> dsimp only at early
  · have := rounds (E.rounds - (t + 1)) (by omega) (by omega) (hasFlip_dotProduct ne)
    simp only [X, show E.rounds - (E.rounds - (t + 1) + 1) = t by omega] at this
    exact this
  · have := rounds (E.rounds - (t + 2)) (by omega) (by omega) (hasFlip_dotProduct_sboxes E ne)
    simp only [X, E.sboxes_involutive _, show E.rounds - (E.rounds - (t + 2) + 1) = t + 1 by omega] at this
    exact this

end CipherToDecoding.LowerBound

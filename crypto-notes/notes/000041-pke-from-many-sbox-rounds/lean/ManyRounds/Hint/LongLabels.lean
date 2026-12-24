import BlockCiphers.LargeSBoxes.CircularSecurity.Stretch
import ManyRounds.Hint.Dialogue
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits

/-! # From a hard planted distribution to a hard hint problem

This joins Facts 6.6 and 6.8, which are proved in the companion projects. A hard-core bit turns a string that is hard to
find into one bit that is very hard to guess, and a generator lengthens the labels. -/

noncomputable section
namespace ManyRounds
open Pke Classical

theorem HasGenerators.keyed {n E y g L : ℕ} (h : HasGenerators n E) (short : n ^ 2 ≤ 2 ^ g) (level : L + 6 * y ≤ E) :
    BlockCiphers.LargeSBoxes.KeyedGenerator n (2 ^ y) (2 ^ (y + g)) (2 ^ (L + 6 * y)) (1 / 2 ^ (L + 2 * y)) := by
  obtain ⟨G, size, secure⟩ := h (2 ^ y) (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨V 0, inferInstance, inferInstance, inferInstance, V n, inferInstance, inferInstance, id, fun p => G p.2,
    by simp, (size.comp_proj (by fun_prop)).mono (by rw [pow_add]; gcongr), ?_⟩
  have := Indist.shift_advice (Ξ := V 0) (X := G) (Y := fun x : V (2 ^ y) => x) secure (Φ := fun w x => (w, x))
    fun _ => IsProj.isShift (by fun_prop)
  exact this.mono (Nat.pow_le_pow_right two_pos level)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem hint_hard_of_lock : ∃ c, ∀ v n T τ y L E, v ≤ 2 ^ τ → n ≤ 2 ^ τ → T ≤ 2 ^ τ → L + 3 * y ≤ 2 ^ τ →
    c * (τ + 1) ≤ y → L + 6 * y ≤ E → AnyPredicate.Lock v (Fin n ⊕ Fin n) T (2 ^ (7 * L + 22 * y)) → HasGenerators n E →
    ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ L) := by
  obtain ⟨c, hardCore⟩ := AnyPredicate.xorLockSt
  refine ⟨c + 4, fun v n T τ y L E hv hn hT hL room level lock generators => ?_⟩
  rw [show (c + 4) * (τ + 1) = c * τ + c + 4 * τ + 4 by ring] at room
  obtain ⟨r, v', f, i₀, hr, hv', hf, hard⟩ := hardCore v n T τ (L + 3 * y) _ hv hn hL hT (by omega) lock
  have up : 2 ^ (c * τ + c) ≤ 2 ^ (c * τ + c + τ) := Nat.pow_le_pow_right two_pos (by omega)
  exact BlockCiphers.LargeSBoxes.longStringsStep n (τ * 2) (c * τ + c + τ) y L
    (hn.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega)
    (generators.keyed (by rw [pow_mul]; exact Nat.pow_le_pow_left hn 2) level)
    ⟨r, v', f, i₀, hr.trans up, hv'.trans up, hf.mono up, hard⟩

end ManyRounds

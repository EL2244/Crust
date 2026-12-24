import Mod2Mod3.Prediction.OneBit
import Mod2Mod3.Scheme.XorOfCopies

/-! # A generator for longer labels

Our labels are shorter than the secret. They are lengthened by a pseudorandom generator, which we build from the same
function: the seed lists many independent keys, and an output bit is the XOR of one bit of their values at public inputs. -/

namespace Mod2Mod3
open Pke Function
open BlockCiphers.LargeSBoxes (KeyedGenerator)
open BlockCiphers.Standard (hasCirc_iff)

/-- **Lemma 10.9.** `KeyedGenerator m M T Z ε` is Definition 10.8: a map of size T takes a seed of m bits, with any
distribution, and a uniform public string to M bits that are (Z, ε)-pseudorandom given the public string. -/
theorem exists_generator : ∃ c, ∀ {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] {n T y Λ : ℕ}
    {F : (ι → F2) → V n → F3} {key : Ω → ι → F2}, 2 ≤ T → Fintype.card ι ≤ T → n ≤ T → Complexity.HasCirc (uncurry F) T →
    y ≤ Λ → Λ ≤ T → T ^ c ≤ 2 ^ Λ → MildlyUnpredictable (fun ω => F (key ω)) uniformInputs (2 ^ (c * Λ)) (1 / T) →
    ∃ m ≤ T ^ c, KeyedGenerator m (2 ^ y) (2 ^ y * T ^ c) (2 ^ Λ) (1 / 2 ^ Λ) := by
  obtain ⟨c, -, xor⟩ := xor_is_pseudorandom
  refine ⟨c + 3 + 2, fun {ι Ω _ _ _ n T y Λ F key} two short_key short size y_le Λ_le room hard => ?_⟩
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have Λ_pos : 0 < Λ := Nat.pos_of_ne_zero fun zero => by
    have := (Nat.le_self_pow (by omega : c + 3 + 2 ≠ 0) T).trans room
    rw [zero] at this
    omega
  obtain ⟨j, bit_is_hard⟩ := (hard.mono (Z' := 2 * 2 ^ (c * Λ) + 24) (δ' := 2 * (1 / (2 * T : ℕ)))
    (by
      have := Nat.two_pow_pos (c * Λ)
      have := Nat.pow_le_pow_right two_pos (show c * Λ + 5 ≤ (c + 3 + 2) * Λ by nlinarith)
      rw [pow_add] at this
      omega)
    (le_of_eq (by push_cast; field_simp))).exists_bit_F3
  replace size := hasCirc_iff.2 ((Complexity.IsProj.id.bit j).comp_circ size)
  -- Take ν = T^(c + 3) copies.
  have enough : 2 * T * (c * Λ) ≤ T ^ (c + 3) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right T two)
      (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two c)) Λ_le)).trans_eq (by ring)
  rw [pow_add] at room ⊢
  generalize T ^ (c + 3) = ν at *
  have square : T + 1 ≤ T ^ 2 := by monomial_bound two
  have pseudorandom := xor (Fin (2 ^ y)) (by omega) Λ_pos (by simpa using Nat.pow_le_pow_right two_pos y_le) enough
    ((Nat.le_mul_of_pos_right ν (by omega)).trans room) bit_is_hard
  let e : Fin (ν * Fintype.card ι) ≃ Fin ν × ι := Fintype.equivOfCardEq (by simp)
  refine ⟨ν * Fintype.card ι, Nat.mul_le_mul_left ν (by omega), Fin ν → Fin (2 ^ y) → V n, inferInstance, inferInstance,
    inferInstance, Fin ν → Ω, inferInstance, inferInstance, fun ω q => key (ω (e q).1) (e q).2,
    fun w p => ∑ h, Complexity.bit j (F (fun i => w.2 (e.symm (h, i))) (w.1 h p)), ?_, ?_, ?_⟩
  · simp only [len_fun, len_F2, Fintype.card_fin]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  · refine (HasCirc.pi_const fun p => HasCirc.sum _ fun h _ => size.comp_proj
      (f := fun w : (Fin ν → Fin (2 ^ y) → V n) × V (ν * Fintype.card ι) => (fun i => w.2 (e.symm (h, i)), w.1 h p))
      (by fun_prop)).mono ?_
    simp only [Finset.card_univ, len_F2, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ square)
  · simpa only [Equiv.apply_symm_apply] using pseudorandom

end Mod2Mod3

import Mod2Mod3.Prediction.HardKey
import Mod2Mod3.Scheme.DarkMatterIsLayered
import Mod2Mod3.Scheme.LongKeys

/-! # A hard function of low depth

The sums of products are made from a function that has low depth and one output bit, and that is mildly unpredictable for a
random key. The minimax theorem gives the random key, and one of the two bits of our function is then hard to predict. -/

namespace Mod2Mod3
open Complexity Cryptography Filter Function
open Pke (lowExp_floor_rpow upExp_floor_rpow)

/-- One bit of the function is layered, and it is mildly unpredictable for the hard key. -/
theorem hardLayeredFunction_darkMatter : ∃ r c, ∀ {s s' : ℝ} {m : ℕ → ℕ}, 0 ≤ s' → s' < s → (∀ᶠ n : ℕ in atTop, m n ≤ n ^ 2) →
    HardToPredict (fun n => darkMatter (m n) n) (fun n => {unif (Str n)}) s →
    ∃ q, ∀ᶠ n : ℕ in atTop, HardLayeredFunction r c q s' n := by
  obtain ⟨r, c, layered⟩ := layered_darkMatter
  refine ⟨r, c, fun {s s' m} nonneg lt rows ⟨q, hard⟩ => ⟨q + 1, ?_⟩⟩
  filter_upwards [layered, rows, hard, eventually_ge_atTop 2,
    ((upExp_floor_rpow nonneg).add_const nonneg 5).eventually_le (lowExp_floor_rpow (nonneg.trans lt.le)) lt]
    with n layered rows hard two room
  have two : (2 : ℝ) ≤ n := by exact_mod_cast two
  have pos : (0 : ℝ) < n ^ q := pow_pos (by linarith) q
  obtain ⟨short, layered⟩ := layered (m n) rows
  obtain ⟨Ω, _, _, key, hardKey⟩ := exists_hard_key hard
  obtain ⟨j, hardBit⟩ := (hardKey.mono (Z' := 2 * sizeBound s' n + 24) (δ' := 2 * (1 / n ^ (q + 1)))
    (by
      have : 0 < sizeBound s' n := Nat.two_pow_pos _
      have : sizeBound s' n * 32 ≤ sizeBound s n := (pow_add 2 _ 5).ge.trans (Nat.pow_le_pow_right two_pos room)
      omega)
    (by
      rw [mul_one_div, pow_succ, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith)).exists_bit_F3
  exact ⟨Fin (m n) × Fin n, inferInstance, n, fun k x => bit j (darkMatter (m n) n (.of (curry k)) x), Ω, ‹_›, ‹_›,
    fun ω => uncurry (key ω), by simpa using short, le_rfl, layered j, hardBit⟩

end Mod2Mod3

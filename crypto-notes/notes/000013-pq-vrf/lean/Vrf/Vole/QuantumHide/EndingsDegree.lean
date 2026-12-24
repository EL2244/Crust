import Vrf.Vole.Statement.EndingsDegree
import Vrf.Vole.QuantumHide.Endings
/-! # The simulator rarely gives up, to degree 15 -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype
theorem onceStuckHigh : OnceStuckHigh := fun F μ b d n hb hb' hd hd' hc h1 h2 h3 => by
  have hi : 2 ^ (b - 64) / d ≤ 2 ^ 64 := (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  have e : Nat.card {c : F.G.Chal // μ.takes c ∧ True} = 2 ^ b - 1 := by
    rw [show (fun c => μ.takes c ∧ True) = fun c : F.G.Chal => ¬ c = 0 by cases μ <;> first | exact (n rfl).elim | simp [Ending.takes],
      ← hc, Nat.card_eq_fintype_card, card_subtype_compl, card_subtype_eq]
  have v : portion (μ.Valid fun _ => True) = ((2 ^ (b - 64) / d : ℕ) : ℝ) / 2 ^ 64 * ((2 ^ b - 1) / 2 ^ b) := by
    rw [endValid F.S F.X μ _ (by show F.z.num ≤ F.z.den; rw [h2, h3, pow_add]; exact Nat.mul_le_mul_right _ hi), portion,
      show F.X.num = _ from h2, show F.X.den = _ from h3]
    erw [e, hc]
    generalize 2 ^ (b - 64) / d = k
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rw [pow_add]; field_simp
  rw [endStuck.1, v, h1]
  have lo : 2 ^ 46 / 15 ≤ 2 ^ (b - 64) / d := Nat.div_le_div (Nat.pow_le_pow_right two_pos (by omega)) hd' hd.ne'
  generalize 2 ^ (b - 64) / d = n at lo hi
  have pos : (0 : ℝ) < 2 ^ b := by positivity
  have s0 : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ 110 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hb)
  have s1 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  rw [sub_div, div_self pos.ne']
  generalize (1 : ℝ) / 2 ^ b = s at s0 s1
  have lo' : (4691249611844 : ℝ) ≤ n := by exact_mod_cast lo
  have hi' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  apply pow_small <;> nlinarith
end Vrf.Vole

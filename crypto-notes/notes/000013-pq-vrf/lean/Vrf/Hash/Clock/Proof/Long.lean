import Vrf.Hash.Clock.Statement.Long
import Vrf.Hash.Clock.Proof.Count
import Vrf.Hash.Clock.Proof.Bytes
import Vrf.Hash.Clock.Proof.Many.Final
import Vrf.Hash.Clock.Proof.Hung
import Vrf.Hash.Clock.Proof.Listed
/-! The figures of 13 chains of 1,024 values: sizes, the count of digit strings, the chance that no counter fits, and the bounds. -/
noncomputable section
namespace Vrf.Hash.Clock.Long
open Classical Common Function Finset Vrf.Ahead Runs

theorem numbers : Numbers := by
  refine ⟨rfl, rfl, rfl, fun g => ⟨(by norm_num : 2 ^ 10 * 1024 = 2 ^ 20), rfl, rfl, ?_, ?_⟩⟩ <;>
    simp only [Shape.checks, Shape.clash, longs, Chains.long, Chains.top, Chains.sum, Chains.L] <;> norm_num
theorem sizes : Sizes :=
  ⟨fun σ h => Clock.sizes.1 _ σ h, rfl, rfl, fun g b => by
    simp only [Shape.hungSize, longs, eights, Chains.size, Chains.long, Chains.bytes]; omega⟩
/-- The number of digit strings that fit. -/
def fits : ℕ := 503570339519811284696439807844220928
theorem card_fits : #{d | Chains.long.Fits d} = fits :=
  (count_fits .long (2 ^ 131) (by decide +kernel) (by decide)).trans (by decide +kernel)
theorem count : Count := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]; rfl
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact card_fits
theorem miss_real (n : ℕ) : (miss .long ^ n).toReal = (((2 ^ 130 - fits : ℕ) : ℝ) / (2 ^ 130 : ℕ)) ^ n :=
  miss_toReal card_fits (by decide) n
theorem miss_1 : 1 - 1 / 2702 < (miss .long ^ 1).toReal ∧ (miss .long ^ 1).toReal < 1 - 1 / 2703 := by
  rw [miss_real, fits]; norm_num
theorem miss_13 : 2 ^ (-4.4 : ℝ) < (miss .long ^ 2 ^ 13).toReal := by
  rw [miss_real, show (-4.4 : ℝ) = -((22 : ℕ) / (5 : ℕ)) by norm_num]
  exact lt_power (by decide) (by decide) (by decide +kernel)
theorem miss_21 : (miss .long ^ 2 ^ 21).toReal < 2 ^ (-1100 : ℝ) := by
  have a : (miss .long ^ 2 ^ 13).toReal < 2 ^ (-((13 : ℕ) / (3 : ℕ)) : ℝ) := by
    rw [miss_real]; exact power_lt (by decide) (by decide) (by decide +kernel)
  rw [show 2 ^ 21 = 2 ^ 13 * 256 by norm_num, pow_mul, ENNReal.toReal_pow]
  refine (pow_lt_pow_left₀ a ENNReal.toReal_nonneg (by decide)).trans_le ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem fails : Fails := fun s X Msg e k r t m v β => by
  have c : miss s.c = miss .long := by
    generalize s.c = c at v β
    obtain ⟨_, _, _, _, _⟩ := c
    subst v β; rfl
  rw [least_none, c]
  exact ⟨fun h => h ▸ miss_1, fun h => h ▸ miss_21, fun h => h ▸ miss_13⟩
theorem checks_le (g : Fin 14) : ((longs g).checks : ℝ) ≤ 7688 := by
  have := g.2; exact_mod_cast (by rw [(numbers.2.2.2 g).2.2.2.1]; omega : (longs g).checks ≤ 7688)
theorem checks_eq : ((longs 13).checks : ℝ) = 7688 := by exact_mod_cast (rfl : (longs 13).checks = 7688)
theorem one : One := fun X Msg Pk Aux _ _ e other pk h => by
  have c := (numbers.2.2.2 13).2.2.2.2.le
  refine ⟨fun A q a => (counted_of fromRule _ X Msg Pk Aux e other pk h A q a).1.trans ?_,
    fun A q d c' a l => ((superposed_of fromRule _ X Msg Pk Aux e other pk h A q d c' a).2 l).1.trans ?_⟩
  · rw [checks_eq]; exact add_le_add (le_of_eq (by ring)) c
  · rw [checks_eq]; exact add_le_add le_rfl c
theorem crowded : Crowded := fun n X Msg Pk Aux _ _ e other pk p l s h =>
  have l' : n ≤ 2 ^ 64 := l.trans (by norm_num)
  ⟨fun A q a => checks_eq ▸ (manyCounted _ n X Msg Pk Aux e other pk p l' s h A q a).2 l,
    fun A q d c a k => checks_eq ▸ (manySuperposed _ n X Msg Pk Aux e other pk p l' s h A q d c a).2 k l⟩
theorem under : Under := fun g X Msg Pk Aux _ _ e t other pk j h h' => by
  have c := checks_le g
  have k := hungFigures_of hung _ X Msg Pk Aux e t other pk j h h'
  exact ⟨fun A q a => (k.1 A q a).trans (by gcongr), fun A q d c' a l => (k.2 A q d c' a l).trans (by gcongr)⟩
end Vrf.Hash.Clock.Long

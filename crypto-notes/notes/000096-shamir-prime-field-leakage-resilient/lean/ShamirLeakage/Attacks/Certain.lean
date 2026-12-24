import ShamirLeakage.Attacks.Relations

/-!
# Two attacks that succeed with certainty (Sections 2.1 and 6)

Both leak something about each summand of the linear relation `∑ λ_i x_i = s`. In characteristic two it is a bit that
respects addition. Modulo a prime it is the summand's place on the circle, so precisely that the `t` errors add up to
at most a quarter turn.
-/

namespace ShamirLeakage

open Finset

/-- Two distributions are at distance one if the view never takes the same value on both. -/
theorem Attacks.statDist_map_eq_one {α β : Type} {μ ν : Law α} {view : α → β}
    (h : ∀ x ∈ μ.support, ∀ x' ∈ ν.support, view x ≠ view x') : statDist (μ.map view) (ν.map view) = 1 := by
  have test := close_statDist (μ.map view) (ν.map view) fun v => ∃ x ∈ μ.support, view x = v
  rw [Law.pr_map, Law.pr_map, μ.pr_eq_one_iff.2 fun x hx => ⟨x, hx, rfl⟩,
    ν.pr_eq_zero_iff.2 fun x' hx' ⟨x, hx, same⟩ => h x hx x' hx' same] at test
  exact (statDist_le_one _ _).antisymm (by simpa using test)

open Attacks

theorem binary_fields_fail : BinaryFieldsFail := by
  intro F _ _ _ n t pos le z hz bit
  obtain ⟨T, rfl⟩ := exists_parties le
  have binary : ∀ b b' : ZMod 2, decide (b = 1) = decide (b' = 1) → b = b' := by decide
  refine ⟨fun i x _ => bit (weight z T i * x) = 1, fun s s' differ =>
    statDist_map_eq_one fun x hx x' hx' same => differ ?_⟩
  rw [← sum_weight_mul hz pos hx, ← sum_weight_mul hz pos hx', map_sum, map_sum]
  exact sum_congr rfl fun i _ => binary _ _ (congrFun₂ same i 0)

/-- With `m` bits one can name which of `2 ^ m` equal arcs an element lies in. -/
theorem Attacks.exists_arc_bits (p m : ℕ) [NeZero p] :
    ∃ arc : ZMod p → Fin m → Bool, ∀ y y', arc y = arc y' → 2 ^ m * |(y.val - y'.val : ℤ)| ≤ p := by
  let binary : Fin (2 ^ m) ≃ (Fin m → Bool) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun y => binary ⟨y.val * 2 ^ m / p, Nat.div_lt_of_lt_mul (by gcongr; exact y.val_lt)⟩, fun y y' same => ?_⟩
  have close {u v : ℕ} (h : u / p = v / p) : (u : ℤ) ≤ v + p := by
    have := h ▸ Nat.div_add_mod u p
    have := Nat.div_add_mod v p
    have := Nat.mod_lt u (NeZero.pos p)
    omega
  replace same := Fin.mk.inj (binary.injective same)
  have above := close same
  have below := close same.symm
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at above below
  obtain h | h := abs_choice (y.val - y'.val : ℤ) <;> rw [h] <;> linarith

theorem logarithm_is_sharp : LogarithmIsSharp := by
  intro n t m p prime pos le enough z hz
  obtain ⟨T, rfl⟩ := exists_parties le
  obtain ⟨arc, close⟩ := exists_arc_bits p m
  refine ⟨fun i x => arc (weight z T i * x), (p / 2 : ℕ), 0, statDist_map_eq_one fun x hx x' hx' same => ?_⟩
  let error : ℤ := ∑ i ∈ T, ((weight z T i * x i).val - (weight z T i * x' i).val : ℤ)
  have half_turn : (p : ℤ) ∣ (p / 2 : ℕ) - error := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 <| by
    rw [Int.cast_natCast]
    simp [error, sum_weight_mul hz pos hx, sum_weight_mul hz pos hx']
  have quarter_turn : 4 * |error| ≤ p := le_of_mul_le_mul_left (a := (#T : ℤ)) (a0 := by omega) <|
    calc #T * (4 * |error|) = 4 * #T * |error| := by ring
      _ ≤ 2 ^ m * ∑ i ∈ T, |((weight z T i * x i).val - (weight z T i * x' i).val : ℤ)| :=
        mul_le_mul (by exact_mod_cast enough) (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
      _ ≤ #T * p := by
        rw [mul_sum, ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun i _ => close _ _ (congrFun same i)
  have two_le := prime.out.two_le
  rw [Int.abs_eq_natAbs] at quarter_turn
  have := Int.le_of_dvd (by omega) half_turn
  omega

end ShamirLeakage

import Shared.LinearAlgebra.Logb
import ThreeQueryLCC.Constructions.Quadratic
import ThreeQueryLCC.Constructions.Repeat
import ThreeQueryLCC.Statements

/-!
# The bounds are attained (Proposition 12.2)

Take about `1 / ρ` quadratic codes of length about `ρ n`, place them end to end, and repeat the positions to reach the
length `n`. Even if all the errors fall in one of the codes, they are only a constant fraction of it.
-/

namespace ThreeQueryLCC

open Real

namespace Constructions

variable {F : Type} [Field F] {n b : ℕ} {ρ ε : ℝ}

/-- `C` has checks that are spread widely enough to make it a `(3, ρ, ε)`-LCC. -/
def Withstands {A : Type} (ρ ε : ℝ) (C : Set (Fin n → A)) : Prop := ∃ M > 0, HasChecks 3 M C ∧ 3 * (ρ * n) ≤ ε * M

theorem Withstands.isLCC {A : Type} [DecidableEq A] [Nonempty A] {C : Set (Fin n → A)} (h : Withstands ρ ε C) :
    IsLCC 3 ρ ε C :=
  let ⟨_, hM, checks, bound⟩ := h
  checks.isLCC hM fun _ => by simpa using bound

/-- The sum of `t` codes of length `bʳ`, with every position repeated at least nine times. -/
theorem HasQuadraticCodes.exists_sum (codes : HasQuadraticCodes F b) (hb : 0 < b) {t r : ℕ} (ht : 0 < t) (hρ : 0 < ρ)
    (few : t * ρ ≤ 3 / 10 * ε) (fits : 9 * (t * b ^ r) ≤ n) :
    ∃ C : LinearCode F (Fin n), Withstands ρ ε (C : Set (Fin n → F)) ∧ C.dim = t * r ^ 2 := by
  obtain ⟨ι, _, C, length, dim, checks⟩ := codes r
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [length]; positivity)
  have block : 0 < t * b ^ r := by positivity
  obtain ⟨R, nine, below, above⟩ : ∃ R, 9 ≤ R ∧ t * b ^ r * R ≤ n ∧ n < t * b ^ r * (R + 1) :=
    ⟨_, (Nat.le_div_iff_mul_le block).2 fits, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ block⟩
  obtain ⟨C', dim', checks⟩ := checks.exists_repeat ht (show 0 < R by omega) (length ▸ below)
  refine ⟨C', ⟨_, by positivity, checks, ?_⟩, dim ▸ dim'⟩
  have close : 9 * (n : ℝ) ≤ 10 * (t * b ^ r * R) := by norm_cast; nlinarith
  push_cast
  linarith [mul_le_mul_of_nonneg_left close hρ.le,
    mul_le_mul_of_nonneg_right few (show (0 : ℝ) ≤ b ^ r * R by positivity)]

/-- **Proposition 12.2,** for every failure probability between `1 / 4` and `1 / 3`. -/
theorem exists_large_code (F : Type) [Field F] [Fintype F] : ∃ c > (0 : ℝ), ∀ (n : ℕ) (ρ ε : ℝ),
    ρ ≤ 3 / 10 * ε → 1 / 4 ≤ ε → ε ≤ 1 / 3 → 1 / c ≤ ρ * n →
    ∃ C : LinearCode F (Fin n), Withstands ρ ε (C : Set (Fin n → F)) ∧ c / ρ * log₂ (ρ * n) ^ 2 ≤ C.dim := by
  obtain ⟨b, one_lt, codes⟩ := exists_quadraticCodes F
  have hb : (1 : ℝ) < b := mod_cast one_lt
  refine ⟨1 / (120 * b ^ 2), by positivity, fun n ρ ε small quarter third large => ?_⟩
  have large : b ≤ ρ * n := by rw [one_div_one_div] at large; nlinarith
  have hρ : 0 < ρ := pos_of_mul_pos_left (by linarith) n.cast_nonneg
  obtain ⟨r, below, above⟩ := exists_nat_pow_near (hb.le.trans large) hb
  obtain ⟨t, ht, few, many⟩ : ∃ t : ℕ, 0 < t ∧ t * ρ ≤ 3 / 10 * ε ∧ 3 / 10 * ε < (t + 1) * ρ :=
    ⟨⌊3 / 10 * ε / ρ⌋₊, Nat.floor_pos.2 ((one_le_div hρ).2 small),
      (le_div_iff₀ hρ).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ hρ).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨C, withstands, dim⟩ := codes.exists_sum (n := n) (r := r) (by omega) ht hρ few (by
    rw [← Nat.cast_le (α := ℝ)]; push_cast
    linarith [mul_le_mul_of_nonneg_left below t.cast_nonneg, n.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right (show t * ρ ≤ 1 / 10 by linarith) n.cast_nonneg])
  have hr : (1 : ℝ) ≤ r :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (by rintro rfl; exact large.not_gt (by simpa using above)))
  have logarithm : log₂ (ρ * n) ≤ 2 * r * b := calc
    _ ≤ log₂ (b ^ (r + 1)) := logb_le_logb_of_le one_lt_two (by linarith) above.le
    _ = (r + 1) * log₂ b := by rw [logb_pow, Nat.cast_succ]
    _ ≤ _ := mul_le_mul (by linarith) (logb_two_le_self b.cast_nonneg) (logb_nonneg one_lt_two hb.le) (by linarith)
  have nonneg : 0 ≤ log₂ (ρ * n) := logb_nonneg one_lt_two (hb.le.trans large)
  have copies : 1 / (30 * ρ) ≤ t := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.one_le_cast (α := ℝ) |>.2 ht]
  refine ⟨C, withstands, ?_⟩
  calc _ ≤ 1 / (120 * b ^ 2) / ρ * (2 * r * b) ^ 2 := by gcongr
    _ = 1 / (30 * ρ) * r ^ 2 := by field_simp; ring
    _ ≤ C.dim := by rw [dim]; push_cast; gcongr

end Constructions

open Constructions

/-- **Proposition 12.2.** -/
theorem finiteFieldBoundIsTight : FiniteFieldBoundIsTight := fun F _ _ _ => by
  obtain ⟨c, hc, codes⟩ := exists_large_code F
  refine ⟨c, hc, fun n ρ ε range large => ?_⟩
  obtain ⟨small, quarter, third⟩ : ρ ≤ 3 / 10 * ε ∧ 1 / 4 ≤ ε ∧ ε ≤ 1 / 3 := by
    rcases range with ⟨_, _⟩ | ⟨_, _⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨C, withstands, dim⟩ := codes n ρ ε small quarter third large
  exact ⟨C, withstands.isLCC, dim⟩

/-- A binary code is a code over any alphabet. -/
theorem threeQueryBoundIsTight : ThreeQueryBoundIsTight := fun A _ _ _ ρ hρ small => by
  obtain ⟨c, hc, codes⟩ := exists_large_code (ZMod 2)
  obtain ⟨f⟩ : Nonempty (ZMod 2 ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact Fintype.one_lt_card)
  refine ⟨c / ρ / 4, by positivity, ⌈max (1 / c / ρ) (1 / ρ ^ 2)⌉₊, fun n hn => ?_⟩
  rw [ge_iff_le, Nat.ceil_le, max_le_iff, div_le_iff₀ hρ, div_le_iff₀ (pow_pos hρ 2)] at hn
  obtain ⟨C, ⟨M, hM, checks, bound⟩, dim⟩ := codes n ρ (1 / 4) (by linarith) le_rfl (by norm_num) (by linarith [hn.1])
  refine ⟨_, Withstands.isLCC ⟨M, hM, checks.embed f, bound⟩, ?_⟩
  have pos : (0 : ℝ) < n := pos_of_mul_pos_left (one_pos.trans_le hn.2) (sq_nonneg ρ)
  have nonneg : 0 ≤ log₂ n := logb_nonneg one_lt_two (Nat.one_le_cast.2 (Nat.cast_pos.1 pos))
  have logarithm : log₂ n ≤ 2 * log₂ (ρ * n) :=
    (logb_le_logb_of_le (y := (ρ * n) ^ 2) one_lt_two pos (by nlinarith [hn.2])).trans_eq (logb_pow ..)
  have size : Nat.card ((f ∘ ·) '' (C : Set (Fin n → ZMod 2))) = 2 ^ C.dim := by
    rw [Nat.card_image_of_injective f.injective.comp_left]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)).trans (by simp)
  calc (c / ρ / 4 * log₂ n ^ 2 : ℝ) ≤ c / ρ / 4 * (2 * log₂ (ρ * n)) ^ 2 := by gcongr
    _ ≤ (C.dim : ℝ) := by linarith
    _ = _ := by rw [bits, size, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]

end ThreeQueryLCC

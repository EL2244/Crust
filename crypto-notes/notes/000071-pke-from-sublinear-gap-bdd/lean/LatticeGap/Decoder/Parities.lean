import LatticeGap.Simulation.Query
/-!
# Decoding from parities (Lemma 9.2)

Once the lowest `r` binary digits of the solution are known, we subtract them from the target and divide by `2 ^ r`. The
result is again a normalized instance, and the parities of its solution are the next digits. The offset is halved each
time, so after enough rounds the rest of the solution is found by rounding. (The paper stops earlier and finishes with
the nearest-plane algorithm.)
-/
noncomputable section
namespace LatticeGap
open Complexity Matrix

variable {n : ℕ} {G : Gram n} {t : Fin n → Binary ℚ} {y : Fin n → ℤ}

/-- The binary digits of the coordinates of `y` at the position `r`. -/
def digit (y : Fin n → ℤ) (r : ℕ) : Fin n → F2 := ofInt fun a => y a / 2 ^ r

/-- The vector that has the given digits. -/
def ofDigits (digits : List (Fin n → F2)) (a : Fin n) : ℤ :=
  ∑ r ∈ Finset.range digits.length, 2 ^ r * ((digits.getD r (fun _ => 0) a).val : ℤ)

theorem ofDigits_digit (y : Fin n → ℤ) (r : ℕ) (a : Fin n) :
    ofDigits ((List.range r).map (digit y)) a = y a - 2 ^ r * (y a / 2 ^ r) := by
  have term (s : ℕ) (hs : s ∈ Finset.range r) :
      2 ^ s * ((((List.range r).map (digit y)).getD s (fun _ => 0) a).val : ℤ) =
        2 ^ s * (y a / 2 ^ s) - 2 ^ (s + 1) * (y a / 2 ^ (s + 1)) := by
    have : ((List.range r).map (digit y)).getD s (fun _ => 0) a = ((y a / 2 ^ s : ℤ) : ZMod 2) := by
      simp [Finset.mem_range.1 hs, digit]
    rw [this, ZMod.val_intCast, Int.emod_def, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
    push_cast
    ring
  rw [ofDigits, List.length_map, List.length_range, Finset.sum_congr rfl term,
    Finset.sum_range_sub' fun s => 2 ^ s * (y a / 2 ^ s)]
  simp

/-- What is left of the target when the known digits have been taken off. -/
def remaining (t : Fin n → Binary ℚ) (digits : List (Fin n → F2)) (a : Fin n) : Binary ℚ :=
  ⟨((t a).val - ofDigits digits a) / 2 ^ digits.length⟩

theorem offset_remaining (t : Fin n → Binary ℚ) (y : Fin n → ℤ) (r : ℕ) :
    offset (remaining t ((List.range r).map (digit y))) (fun a => y a / 2 ^ r) = (2 ^ r : ℝ)⁻¹ • offset t y := by
  ext a
  simp only [offset, remaining, ofDigits_digit, List.length_map, List.length_range, Pi.smul_apply, smul_eq_mul]
  generalize y a / 2 ^ r = z
  push_cast
  field_simp
  ring

theorem IsNormalized.remaining (h : IsNormalized G t y) (r : ℕ) :
    IsNormalized G (remaining t ((List.range r).map (digit y))) fun a => y a / 2 ^ r := by
  refine ⟨h.sparse, ?_⟩
  have small : (2 ^ r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have shrink {z : ℝ} (hz : z ≤ 1) : (2 ^ r : ℝ)⁻¹ * z ≤ 1 := (mul_le_of_le_one_right (by positivity) hz).trans small
  rw [offset_remaining, quad, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact shrink (shrink h.near)

/-- The number of digits after which every coordinate of the offset is less than one half. -/
def digitsNeeded (G : Gram n) : ℕ := (∑ a, ⌈G.rat⁻¹ a a⌉.toNat + 1).log2 + 1

/-- A coordinate of the offset is its inner product with a vector of the dual basis, and so it is bounded. -/
theorem IsNormalized.two_mul_abs_offset_lt (h : IsNormalized G t y) (a : Fin n) :
    2 * |offset t y a| < 2 ^ digitsNeeded G := by
  set x := offset t y
  let g (b : Fin n) : ℝ := (G.rat⁻¹ b a : ℚ)
  have dual : G.real *ᵥ g = Pi.single a 1 := funext fun b => by
    have := congrArg (fun M : Matrix _ _ ℚ => (M b a : ℝ)) (G.rat.mul_nonsing_inv G.isUnit_det_rat)
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, apply_ite, mulVec, dotProduct, Gram.real, g] using this
  have symm : g ⬝ᵥ G.real *ᵥ x = x ⬝ᵥ G.real *ᵥ g := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show G.realᵀ = G.real from G.posDef.1]
  have square (c : ℝ) : 0 ≤ quad G.real x + 2 * c * x a + c ^ 2 * g a := by
    have := quad_nonneg G.posDef (x + c • g)
    simp only [quad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      symm, dual, dotProduct_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [quad]
    linarith
  have bound : g a + 1 < 2 ^ digitsNeeded G := by
    have h₁ : G.rat⁻¹ a a ≤ (⌈G.rat⁻¹ a a⌉.toNat : ℤ) := Int.ceil_le.1 (Int.self_le_toNat _)
    have h₂ : ⌈G.rat⁻¹ a a⌉.toNat + 1 < 2 ^ digitsNeeded G := (Nat.succ_le_succ (Finset.single_le_sum
      (f := fun a => ⌈G.rat⁻¹ a a⌉.toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))).trans_lt Nat.lt_log2_self
    generalize ⌈G.rat⁻¹ a a⌉.toNat = m at h₁ h₂
    have h₁ : ((G.rat⁻¹ a a : ℚ) : ℝ) ≤ m := mod_cast h₁
    have h₂ : (m + 1 : ℝ) < 2 ^ digitsNeeded G := mod_cast h₂
    exact (add_le_add h₁ le_rfl).trans_lt h₂
  rcases abs_choice (x a) with eq | eq <;> linarith [square 1, square (-1), h.near]

/-- The solution, given its lowest digits. -/
def complete (t : Fin n → Binary ℚ) (digits : List (Fin n → F2)) (a : Fin n) : ℤ :=
  ofDigits digits a + 2 ^ digits.length * ⌊(remaining t digits a).val + 1 / 2⌋

theorem IsNormalized.complete_eq (h : IsNormalized G t y) :
    complete t ((List.range (digitsNeeded G)).map (digit y)) = y := funext fun a => by
  have small := h.two_mul_abs_offset_lt a
  generalize digitsNeeded G = r at small ⊢
  have near : |offset (LatticeGap.remaining t ((List.range r).map (digit y))) (fun a => y a / 2 ^ r) a| < 1 / 2 := by
    rw [offset_remaining, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity),
      inv_mul_lt_iff₀ (by positivity)]
    linarith
  have rounds : ⌊(LatticeGap.remaining t ((List.range r).map (digit y)) a).val + 1 / 2⌋ = y a / 2 ^ r := by
    rw [offset, abs_lt] at near
    generalize y a / 2 ^ r = z at near ⊢
    rw [Int.floor_eq_iff, ← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)]
    push_cast
    constructor <;> linarith [near.1, near.2]
  rw [complete, rounds, ofDigits_digit]
  simp

end LatticeGap

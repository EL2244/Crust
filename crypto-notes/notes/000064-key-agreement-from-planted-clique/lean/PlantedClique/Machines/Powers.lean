import PlantedClique.Machines.Matrices
import Shared.LinearAlgebra.OperatorNormBounds
import Shared.Probability.Matrix.GoldenThompson

/-!
# Computing a power of a real matrix

The machine rounds the matrix to a multiple of an integer matrix, and takes the power of that one exactly. The rounding
error grows at most exponentially with the exponent, so polynomially many digits are enough.
-/

noncomputable section

namespace PlantedClique

open Complexity Finset Matrix

/-! ## Sizes and errors -/

section

variable {I : Type} [Fintype I]

/-- A bound on the operator norm that a machine can compute. -/
private theorem opNorm_le_sum (A : Matrix I I ℝ) : A.opNorm ≤ ∑ i, ∑ j, |A i j| :=
  opNorm_le_of_row_col_sums (by positivity)
    (fun i => single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (mem_univ i))
    fun j => sum_le_sum fun i _ => single_le_sum (f := fun j => |A i j|) (fun _ _ => by positivity) (mem_univ j)

variable [DecidableEq I]

private theorem cast_pow_apply (R : Type) [CommRing R] (Z : Matrix I I ℤ) (k : ℕ) (i j : I) :
    ((Z ^ k) i j : R) = (Z.map Int.cast ^ k) i j :=
  congrFun₂ (Z.map_pow (Int.castRingHom R) k) i j

private theorem abs_int_pow_apply_le (Z : Matrix I I ℤ) (k : ℕ) (i j : I) :
    |(Z ^ k) i j| ≤ ((∑ i, ∑ j, (Z i j).natAbs) ^ k : ℕ) := by
  rify
  grw [cast_pow_apply, ← Real.norm_eq_abs, norm_apply_le_opNorm, opNorm_pow_le, opNorm_le_sum]
  rfl

end

/-- Rounding `q` down to a multiple of `δ` adds at most `δ` to its error. -/
private theorem abs_round_sub_le {q δ : ℚ} {x : ℝ} (pos : 0 < δ) (near : |q - x| ≤ δ) : |δ * ⌊q / δ⌋ - x| ≤ 2 * δ := by
  have low := Int.sub_floor_div_mul_nonneg q pos
  have high := Int.sub_floor_div_mul_lt q pos
  rify at low high
  grind

/-! ## The machine -/

universe u

variable {α : Type u} {e : α → Tree} {I : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  {i j : ∀ a, I a} {A : ∀ a, Matrix (I a) (I a) ℝ} {k : α → ℕ}

/-- An integer between `-b` and `b` can be recovered from its residue modulo `2 b + 1`. -/
private theorem btime_of_residue {z : α → ℤ} {b : α → ℕ} (hb : BTime e b) (bound : ∀ a, |z a| ≤ b a)
    (residue : BTime e fun a => (z a : ZMod (2 * b a + 1))) : BTime e z := by
  have modulus : BTime e fun a => 2 * b a + 1 := by polytime
  refine .of_sub (modulus.addZMod residue (modulus.natCastZMod hb)).zmodVal hb fun a => ?_
  have := abs_le.1 (bound a)
  rw [← Int.cast_natCast (R := ZMod _) (b a), ← Int.cast_add, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega),
    add_sub_cancel_right]

/-- A power of an integer matrix is computed modulo a number that exceeds the range of its entries. -/
private theorem btime_matrix_pow {Z : ∀ a, Matrix (I a) (I a) ℤ} (hI : Listed e I)
    (hZ : BTime (ext (ext e I) (I ·.1)) fun p => Z p.1.1 p.1.2 p.2) (hk : PTime e k) (hi : PTime e i)
    (hj : PTime e j) : BTime e fun a => (Z a ^ k a) (i a) (j a) := by
  obtain ⟨b, hb, bound⟩ : ∃ b : α → ℕ, BTime e b ∧ ∀ a, |(Z a ^ k a) (i a) (j a)| ≤ b a :=
    ⟨fun a => (∑ i, ∑ j, (Z a i j).natAbs) ^ k a, by polytime, fun a => abs_int_pow_apply_le ..⟩
  let _ (a) := Binary.code (ZMod (2 * b a + 1))
  have modulus : BTime e fun a => 2 * b a + 1 := by polytime
  have reduced := PTime.matrixOf (f := fun a i j => (Z a i j : ZMod (2 * b a + 1)))
    (.lam hI (.lam (hI.pull _ ptree_ext) (BTime.intCastZMod modulus.weaken.weaken hZ)))
  have power := PTime.matrixPow (.binaryCode modulus) (.binaryCode modulus) reduced hk
  exact btime_of_residue hb bound (BTime.congr (PTime.app _ j (.app _ i power.rows hi) hj) fun a => cast_pow_apply ..)

/-- Within any distance `δ` of `A` there is a matrix whose powers a machine can compute. It comes from rounding each
entry to a grid that is so fine that the errors in a row or a column add up to at most `δ`. -/
private theorem exists_rounded (hI : Listed e I) (hA : RealTime (ext (ext e I) (I ·.1)) fun ⟨⟨a, u⟩, v⟩ => A a u v)
    (hk : PTime e k) (hi : PTime e i) (hj : PTime e j) : ∃ B : ∀ a, ℚ → Matrix (I a) (I a) ℝ,
      (RealTime (ext e fun _ => Binary ℚ) fun p => (B p.1 p.2.val ^ k p.1) (i p.1) (j p.1)) ∧
        ∀ a (δ : ℚ), 0 < δ → (B a δ - A a).opNorm ≤ δ := by
  obtain ⟨q, hq, near⟩ := hA
  let mesh (a : α) (δ : ℚ) : ℚ := δ / (2 * Fintype.card (I a) : ℕ)
  let Z (a : α) (δ : ℚ) : Matrix (I a) (I a) ℤ := fun u v => ⌊q ⟨⟨a, u⟩, v⟩ (mesh a δ) / mesh a δ⌋
  refine ⟨fun a δ => (mesh a δ : ℝ) • (Z a δ).map Int.cast, ?_, fun a δ pos => ?_⟩
  · simp only [smul_pow, Matrix.smul_apply, ← cast_pow_apply]
    exact .mul (by polytime) <| .intCast <|
      btime_matrix_pow (hI.pull _ ptree_ext) (by dsimp only [Z, mesh]; polytime) hk.weaken hi.weaken hj.weaken
  · have entry (u v : I a) : |mesh a δ * Z a δ u v - A a u v| ≤ δ / Fintype.card (I a) := by
      have : Nonempty (I a) := ⟨u⟩
      have fine : 0 < mesh a δ := by positivity
      exact (abs_round_sub_le fine (near ⟨⟨a, u⟩, v⟩ _ fine)).trans_eq (by push_cast [mesh]; field_simp)
    have total : ∑ _ : I a, (δ / Fintype.card (I a) : ℝ) ≤ δ := by
      grw [sum_const, card_univ, nsmul_eq_mul, mul_div_left_comm, div_self_le_one, mul_one]
    exact opNorm_le_of_row_col_sums (by positivity) (fun u => (sum_le_sum fun v _ => entry u v).trans total)
      fun v => (sum_le_sum fun u _ => entry u v).trans total

/-- A machine can compute a power of a real matrix, if it has the exponent in unary. -/
@[ptime] theorem RealTime.matrix_pow (hI : Listed e I)
    (hA : RealTime (ext (ext e I) (I ·.1)) fun ⟨⟨a, u⟩, v⟩ => A a u v) (hk : PTime e k) (hi : PTime e i)
    (hj : PTime e j) : RealTime e fun a => (A a ^ k a) (i a) (j a) := by
  dsimp only at hA
  obtain ⟨T, hT, large, bound⟩ := exists_bound (e := e) (x := fun a => ∑ u, ∑ v, |A a u v|) (by polytime)
  obtain ⟨B, hB, near⟩ := exists_rounded hI hA hk hi hj
  -- Both matrices have a norm of at most `T + 1`, so the power multiplies their distance by at most `k (T + 1) ^ k`.
  let δ (a : α) (ε : ℚ) : ℚ := min 1 (ε / ((k a + 1) * (T a + 1) ^ k a))
  refine of_near (fun a ε => (B a (δ a ε) ^ k a) (i a) (j a)) (by polytime) fun a ε pos => ?_
  replace large := large a
  replace near := near a (δ a ε) (by positivity)
  have given : (A a).opNorm ≤ T a := (opNorm_le_sum _).trans (le_of_abs_le (bound a))
  have small : (δ a ε : ℝ) ≤ 1 := by simp [δ]
  have rounded : (B a (δ a ε)).opNorm ≤ T a + 1 := by linarith [opNorm_sub_opNorm_le (B a (δ a ε)) (A a)]
  have fine : (k a + 1) * (T a + 1) ^ k a * δ a ε ≤ ε := (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  calc _ ≤ (B a (δ a ε) ^ k a - A a ^ k a).opNorm := norm_apply_le_opNorm (B a (δ a ε) ^ k a - A a ^ k a) _ _
    _ ≤ k a * (T a + 1 : ℝ) ^ k a * δ a ε :=
        GoldenThompson.opNorm_pow_sub_pow (by simp [large.le]) rounded (by linarith) near _
    _ ≤ (k a + 1) * (T a + 1 : ℝ) ^ k a * δ a ε := by gcongr; linarith
    _ ≤ ε := mod_cast fine

end PlantedClique

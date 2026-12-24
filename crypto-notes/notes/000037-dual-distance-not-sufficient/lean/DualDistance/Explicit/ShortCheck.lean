import DualDistance.Explicit.Family

/-!
# The dual distance of the explicit system is not linear

The second half of Remark 5.3, which explains why Theorem 1.2 needs another construction. The three involutions
`σ_d(0, 1)` generate a group that meets every star in an even number of elements, and so is a parity check. Its matrices
have only four entries that vary, and the coefficients of these are bits. So it has at most `2 ^ (4 m)` elements.
-/

noncomputable section
namespace DualDistance.Explicit
open Complexity Finset Matrix Polynomial

variable {F : Type} {r m : ℕ} [Field F] [Fintype F] [SquareField F r]

/-! ## The three involutions -/

/-- The point `(0, 1)` of the curve. -/
def involution : Curve F r := ⟨0, 1, by simp [OnCurve, CharTwo.add_self_eq_zero]⟩

theorem involution_mul_self : (involution * involution : Curve F r) = 1 := by
  ext <;> simp [involution, CharTwo.add_self_eq_zero]

theorem involution_ne_one : (involution : Curve F r) ≠ 1 := fun h => one_ne_zero (congrArg Curve.w h)

variable (F r m) in
/-- The products of the three involutions `σ_d(0, 1)`. -/
def shortCheck : Submonoid (group F r m) := .closure (.range fun d => move F r m d involution)

/-! ## Their products are few -/

variable (F m) in
/-- A polynomial in `z` whose coefficients are bits. -/
def ofBits : F2[X] →+* Truncated F m := (AdjoinRoot.mk _).comp (mapRingHom (ZMod.castHom dvd_rfl F))

theorem ofBits_X : ofBits F m X = Truncated.z F m := by simp [ofBits]

theorem ofBits_X_mul_congr {f g : F2[X]} (h : ∀ i < m, f.coeff i = g.coeff i) :
    ofBits F m (X * f) = ofBits F m (X * g) := by
  refine Truncated.coeffs.injective (funext fun i => ?_)
  simp only [ofBits, RingHom.comp_apply, Truncated.coeffs_mk]
  induction i using Fin.cases <;> simp [h]

/-- The matrix that has `I + z B` in its lower right corner, and is the identity elsewhere. -/
def corner (B : Matrix (Fin 2) (Fin 2) F2[X]) : Matrix (Fin 3) (Fin 3) F2[X] :=
  !![1, 0, 0; 0, 1 + X * B 0 0, X * B 0 1; 0, X * B 1 0, 1 + X * B 1 1]

theorem corner_mul (B B' : Matrix (Fin 2) (Fin 2) F2[X]) :
    corner B * corner B' = corner (B + B' + (X : F2[X]) • (B * B')) := by
  simp [corner, Matrix.mul_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem exists_corner {g : group F r m} (hg : g ∈ shortCheck F r m) : ∃ B, matrix g = (corner B).map (ofBits F m) := by
  induction hg using Submonoid.closure_induction with
  | one => exact ⟨0, by simp [corner, ← Matrix.ext_iff, Fin.forall_fin_succ]⟩
  | mul g h _ _ hg hh =>
    obtain ⟨⟨B, hB⟩, B', hB'⟩ := hg, hh
    exact ⟨_, by rw [map_mul, hB, hB', ← Matrix.map_mul, corner_mul]⟩
  | mem _ h =>
    obtain ⟨d, rfl⟩ := h
    have (i : Fin 2) : ∃ b, AdjoinRoot.of _ (direction d i) = ofBits F m b := by
      obtain h | h : direction d i = (0 : F) ∨ direction d i = (1 : F) := by
        fin_cases d <;> fin_cases i <;> simp [direction]
      exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
    choose b hb using this
    refine ⟨!![b 1 * b 0, b 1 * b 1; b 0 * b 0, b 0 * b 1], ?_⟩
    rw [matrix_move, σ_eq, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, corner, involution, upper, column, row, hb, ofBits_X, SquareField.zero_pow F]

open Classical in
theorem card_shortCheck_le : #{g | g ∈ shortCheck F r m} ≤ 2 ^ (4 * m) := by
  choose! B hB using fun g => exists_corner (F := F) (m := m) (g := g)
  calc _ ≤ #(univ : Finset (Fin 2 × Fin 2 × Fin m → F2)) :=
        card_le_card_of_injOn (fun g a => (B g a.1 a.2.1).coeff a.2.2) (fun _ _ => mem_univ _) fun g hg h hh eq => ?_
    _ = _ := by simp [← mul_assoc]
  have same (i j) : ofBits F m (X * B g i j) = ofBits F m (X * B h i j) :=
    ofBits_X_mul_congr fun k hk => congrFun eq (i, j, ⟨k, hk⟩)
  apply matrix_injective
  rw [hB g (by simpa using hg), hB h (by simpa using hh), ← Matrix.ext_iff]
  simp [Fin.forall_fin_succ, corner, same, -map_mul]

/-! ## The parity check -/

/-- **Remark 5.3.** There is a parity check of at most `2 ^ (4 m)` equations. -/
theorem exists_short_check (S : Unrolled F r m) : ∃ v ≠ 0, v ᵥ* S.A = 0 ∧ hammingNorm v ≤ 2 ^ (4 * m) := by
  classical
  let v (e : Fin S.M) : F2 := if S.equation e ∈ shortCheck F r m then 1 else 0
  refine ⟨v, Function.ne_iff.2 ⟨S.equation.symm 1, by simp [v]⟩, funext fun x => ?_,
    (card_equiv S.equation (by simp [v])).trans_le card_shortCheck_le⟩
  obtain ⟨d, g, rfl⟩ := S.exists_var x
  have stays {h} (mem : h ∈ shortCheck F r m) : h * move F r m d involution ∈ shortCheck F r m :=
    mul_mem mem (Submonoid.subset_closure ⟨d, rfl⟩)
  have pairs (h) : h * move F r m d involution ∈ shortCheck F r m ↔ h ∈ shortCheck F r m :=
    ⟨fun mem => by simpa only [mul_assoc, ← map_mul, involution_mul_self, map_one, mul_one] using stays mem, stays⟩
  calc _ = ∑ e ∈ S.star (S.var d g), v e := by
        have bit : ∀ a b : F2, a * b = if b = 1 then a else 0 := by decide
        simp only [System.star, sum_filter, vecMul, dotProduct, bit]
    _ = 0 := by
      rw [S.sum_star]
      refine sum_ninvolution (· * involution) (fun p => ?_) (fun p _ => by simpa using involution_ne_one)
        (fun _ => mem_univ _) fun p => by simp [mul_assoc, involution_mul_self]
      simp only [v, Equiv.apply_symm_apply, map_mul, ← mul_assoc, pairs]
      exact CharTwo.add_self_eq_zero _

/-- **Remark 5.3.** The systems grow faster than this check, so their dual distance is not `Ω(N)`. -/
theorem not_linearDualDistance (hr : 8 ≤ r) (S : ∀ n, Unrolled F r (depth n)) :
    ¬ LinearDualDistance fun n => (S n).toSystem := by
  rintro ⟨δ, hδ, far⟩
  obtain ⟨C, linear⟩ := (sparse S).linear_size
  obtain ⟨k, hk⟩ := exists_nat_ge δ⁻¹
  set n := C * k
  have small : (S n).N ≤ k * 2 ^ (4 * depth n) := by
    obtain ⟨v, ne, check, short⟩ := exists_short_check (S n)
    have : δ * (S n).N ≤ (2 ^ (4 * depth n) : ℕ) :=
      le_of_not_ge fun h => ne (System.dualDistanceAtLeast_iff.1 (far n) v check ((Nat.cast_le.2 short).trans h))
    exact_mod_cast ((le_inv_mul_iff₀ hδ).2 this).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  refine (pow_lt_M (S n) (two_le_depth n)).not_ge ?_
  have cube := Nat.pow_le_pow_left hr 3
  calc (S n).M ≤ C * (k * 2 ^ (4 * depth n)) := (linear n).2.trans (Nat.mul_le_mul_left C small)
    _ = n * 256 ^ (Nat.log 2 n + 1) := by rw [depth, ← mul_assoc, ← mul_assoc, pow_mul]; rfl
    _ ≤ 2 ^ (Nat.log 2 n + 1) * 256 ^ (Nat.log 2 n + 1) :=
      Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self one_lt_two n).le
    _ ≤ _ := by rw [← mul_pow, depth_div_two]; exact Nat.pow_le_pow_left (by omega) _

end DualDistance.Explicit

import OneHardCode.ToBits.IndependentNoise

/-!
# Any number of samples (Stage 4)

The transpose of the code with independent noise amplifies block decoding once more, now with a fresh secret for each new row.
A row is wrong if the noise meets one of the few active blocks, and then all its bits are uniform.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {J R R' N M Q : Type} [Fintype J] [Fintype R] [Fintype R'] [Fintype N] [Fintype M] [Fintype Q] {g u : ℕ} {p ε : ℝ}

/-- The noise on the active blocks is uniform if one of them is noisy, and otherwise zero. -/
theorem law_total_noise (p0 : 0 ≤ p) (p1 : p ≤ 1) {W : J → Matrix R Q F2} (S : Finset J) (active : ∀ j ∈ S, OneToOne (W j))
    (φ : (Q → F2) → ℝ) : (((noisy p (.pure 0)).iid J).ex fun ξ => φ (∑ j ∈ S, ξ j ᵥ* W j)) =
      (1 - (1 - p) ^ S.card) * (unif _).ex φ + (1 - p) ^ S.card * φ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S new ih =>
    obtain ⟨L, inverse⟩ := oneToOne_iff_inverse.1 (active j (by simp))
    have uniform (c) := ex_unif_comp (law_onto (f := fun x : R → F2 => x ᵥ* W j + c)
      (fun y => ⟨(y - c) ᵥ* L, by simp [vecMul_vecMul, inverse]⟩) (by affine [add_vecMul])) φ
    have rest (ξ : J → R → F2) (x) : ∑ k ∈ S, update ξ j x k ᵥ* W k = ∑ k ∈ S, ξ k ᵥ* W k :=
      Finset.sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_of_not_mem hk new)]
    rw [Law.iid, Law.ex_pi_update _ j]
    simp only [Finset.sum_insert new, update_self, rest, ex_noisy p0 p1, uniform, Law.ex_pure, zero_vecMul, zero_add, Law.ex_add,
      Law.ex_const, Law.ex_const_mul, ih fun k hk => active k (by simp [hk]), Finset.card_insert_of_notMem new]
    ring

theorem iid_transpose {α : Type} (μ : Law α) : (μ.iid M).iid J = ((μ.iid J).iid M).map fun c j m => c m j :=
  Law.eq_map_of_mass_equiv (Equiv.piComm fun (_ : M) (_ : J) => α) fun c => by
    simp only [Law.iid, Law.mass_pi]
    exact Finset.prod_comm

/-- Many noisy codewords of one code, written as the rows of a matrix, are a noisy code for the columns. -/
theorem IndependentNoise.transposed (code : IndependentNoise J R N p ε) :
    NoisyCode (card M * ε) ((unif (M → N → F2)).prod (((noisy p (.pure (0 : R → F2))).iid M).iid J)) (fun _ => (0 : F2))
      (fun x => Matrix.of x.1) fun x j => Matrix.of (x.2 j) := by
  have many := (Fresh.pseudorandom code).iid (σ := fun A => A)
    (Y := fun (A : J → Matrix R N F2) (c : (N → F2) × (J → R → F2)) j => A j *ᵥ c.1 + c.2 j) M
  rw [Law.iid, Law.pi_prod, ← unif_pi] at many
  refine pseudorandom_unit_iff.2
    ((many.near_unif.image (fun y j => Matrix.of fun m => y m j) fun Y => ⟨fun m j => Y j m, rfl⟩).congr ?_ rfl)
  have entries (A : J → Matrix R N F2) (s : M → N → F2) (ξ : M → J → R → F2) :
      (fun j => Matrix.of fun m => A j *ᵥ s m + ξ m j) = fun j => Matrix.of s * (A j)ᵀ + Matrix.of fun m => ξ m j := by
    ext
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [iid_transpose (M := M) (J := J), ← law_onto (f := fun (A : J → Matrix R N F2) j => (A j)ᵀ) fun H => ⟨fun j => (H j)ᵀ, rfl⟩]
  reorder using exact entries _ _ _

/-- The noise on the active blocks of `W` turns an exact sample into a noisy one. -/
theorem noisy_sample_eq (p0 : 0 ≤ p) (p1 : p ≤ 1) {W : J → Matrix R Q F2} (clean : ∀ j, ZeroOrActive (W j)) (Z : J × R → Q → F2) :
    noisy (1 - (1 - p) ^ (activeBlocks W).card) (law fun v => (v, codeword Z v)) =
      ((unif (J × R → F2)).prod ((noisy p (.pure 0)).iid J)).map fun x => (x.1, codeword Z x.1 + ∑ j, x.2 j ᵥ* W j) := by
  refine Law.ext' fun φ => ?_
  have active (ξ : J → R → F2) : ∑ j, ξ j ᵥ* W j = ∑ j ∈ activeBlocks W, ξ j ᵥ* W j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ h => by simp [show W j = 0 by simpa [activeBlocks] using h]).symm
  have total (v) := law_total_noise p0 p1 (activeBlocks W) (fun j h => (clean j).resolve_left (by simpa [activeBlocks] using h))
    fun y => φ (v, codeword Z v + y)
  have shift (v) := ex_unif_comp (law_add_left (codeword Z v)) fun y => φ (v, y)
  have q0 := sub_nonneg.2 p1
  rw [ex_noisy (sub_nonneg.2 (pow_le_one₀ q0 (by linarith))) (sub_le_self _ (by positivity))]
  simp only [Law.ex_map, Law.ex_prod, active, total, shift, Law.ex_add, Law.ex_const_mul, add_zero, ex_law, ex_unif_pair φ,
    sub_sub_cancel]

/-- The rows of a matrix that is given in blocks. -/
def blockRows (H : J → Matrix M R F2) (m : M) (x : J × R) : F2 := H x.1 m x.2

/-- Read the rows of a matrix and of its syndrome as samples, and add `Z` to their secret. -/
def toSamples (Z : J × R → Q → F2) (x : (J → Matrix M R F2) × Matrix M Q F2) (m : M) : (J × R → F2) × (Q → F2) :=
  (blockRows x.1 m, codeword Z (blockRows x.1 m) + x.2 m)

theorem law_toSamples (p0 : 0 ≤ p) (p1 : p ≤ 1) {W : J → Matrix R Q F2} (clean : ∀ j, ZeroOrActive (W j)) (Z : J × R → Q → F2) :
    ((((noisy p (.pure (0 : R → F2))).iid M).iid J).bind fun ξ =>
        law fun H => toSamples Z (H, dot H W + dot (fun j => Matrix.of (ξ j)) W)) =
      (noisy (1 - (1 - p) ^ (activeBlocks W).card) (law fun v => (v, codeword (Z + fun x => W x.1 x.2) v))).iid M := by
  have entries (H : J → Matrix M R F2) (ξ : J → M → R → F2) : toSamples Z (H, dot H W + dot (fun j => Matrix.of (ξ j)) W) =
      fun m => (blockRows H m, codeword (Z + fun x => W x.1 x.2) (blockRows H m) + ∑ j, ξ j m ᵥ* W j) := by
    refine funext fun m => congrArg (Prod.mk _) (funext fun c => ?_)
    simp only [codeword_def, blockRows, dot, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Finset.sum_apply, Matrix.sum_apply,
      Matrix.mul_apply, of_apply, vecMul, dotProduct, smul_eq_mul, mul_add, Fintype.sum_prod_type, Finset.sum_add_distrib, add_assoc]
  have uniform : law (blockRows (J := J) (M := M) (R := R)) = unif _ :=
    law_onto (fun v => ⟨fun j => .of fun m r => v m (j, r), rfl⟩) ((AffineIn.refl _).additive _ fun _ _ => rfl)
  rw [iid_transpose (M := M) (J := J), noisy_sample_eq p0 p1 clean]
  generalize (noisy p (.pure (0 : R → F2))).iid J = ν
  simp only [entries, Law.iid, Law.pi_map, Law.pi_prod, ← unif_pi]
  rw [← uniform]
  reorder

/-- **Stage 4.** Samples with long values are hard, in any number. -/
theorem IndependentNoise.samples (code : IndependentNoise J R N p ε) (hard : HardErrors R' J R Q u ε) {q : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (rate : u * p ≤ q) (q1 : q ≤ 1)
    (room : 2 * (card N + (u * card R + card Q + g)) ≤ card R') (small : 1 / 2 ^ g ≤ ε) :
    NoisySamples M (J × R) (Q → F2) q (2 * (card M * ε) + 3 * (2 * (u + 1) * √ε + ε)) := by
  -- With a fixed number `k` of active blocks, the noise rate does not depend on the secret.
  obtain ⟨k, hk, μ, typical, hard⟩ := hard.exact_count (R' := Fin (card N + (u * card R + card Q + g))) (by simpa using room)
  have r1 : 1 - (1 - p) ^ k ≤ q := by
    have := one_add_mul_le_pow (a := -p) (by linarith) k
    rw [← sub_eq_add_neg] at this
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) p0]
  refine NoisySamples.more_noise ?_ (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) r1 q1
  have tall := hard.amplify (ρ := unif (M → N → F2)) (κ := (noisy p (.pure (0 : R → F2))).iid M) (σ := fun _ => (0 : F2))
    (G := Matrix.of) (noise := fun _ c => .of c) (g := g) (fun W hW => (typical hW).1.2) (fun _ => .const _) code.transposed
    (by simp) (small.trans (le_add_of_nonneg_left (by positivity)))
  have samples (Z : J × R → Q → F2) := Near.image tall (toSamples Z)
    (fun y => ⟨(fun j => .of fun m r => (y m).1 (j, r), .of fun m => (y m).2 - codeword Z (y m).1),
      funext fun m => Prod.ext rfl (add_sub_cancel (codeword Z (y m).1) _)⟩) (by unfold toSamples blockRows; affine)
  refine (Near.bind (unif (J × R → Q → F2)) fun Z _ => samples Z).congr (Eq.trans (each% μ fun W hW => ?_) (μ.bind_const _))
    (Law.bind_const _ _)
  conv_rhs => rw [← law_add_right fun x : J × R => W x.1 x.2, law_bind, ← (typical hW).2]
  refine Law.bind_congr _ fun Z => Eq.trans ?_ (law_toSamples p0 p1 (typical hW).1.1 Z)
  reorder

end OneHardCode

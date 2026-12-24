import RandomWiring.Comparison.OnePath

/-!
# The nodes of a double path (Steps 1, 2 and 4 of Lemma 11.2)

The inputs of each node are a function `z B u` of the value `B` of the formula and the word `u` at the entry port. The
off-path inputs may depend only on `B`, and they are chosen so that the off-path outputs do not show `B` if `u = 0`.
-/

noncomputable section
namespace RandomWiring
open Complexity Equiv Equiv.Perm Finset

variable {F : Type} [Words F] {a : ℕ} {S : Perm F} {M : Matrix (Fin a) (Fin a) F}

/-- The word `u` enters the node only at the inputs in `J`, and for `u = 0` the bit `B` leaves it only at the outputs in
`I`. -/
structure Confined (M : Matrix (Fin a) (Fin a) F) (J I : Set (Fin a)) (z : F2 → F → Fin a → F) : Prop where
  input : ∀ j, j ∉ J → ∀ B u, z B u j = z B 0 j
  output : ∀ i, i ∉ I → ∀ B, M.mulVec (z B 0) i = M.mulVec (z 0 0) i

/-- **The source.** The bit `B` adds a codeword that vanishes at the entry port `e` and at the off-path outputs. -/
theorem exists_source (admissible : Admissible S M) (e : Fin a) (output : Fin 2 → Fin a) (ne : output 0 ≠ output 1)
    (key : Fin 2 → F) : ∃ z, Confined M {e} (Set.range output) z ∧ (∀ B u, z B u e = u) ∧
      ∀ p, ∃ P : Pair F, P.InClass (sign S) ∧ ∀ B u, S (M.mulVec (z B u) (output p) + key p) = P B u := by
  have three_le := admissible.three_le
  obtain ⟨quiet, hquiet⟩ : ∃ quiet : Finset (Port a), quiet = disjSum {e} {output 0, output 1}ᶜ := ⟨_, rfl⟩
  have card : quiet.card + 1 = a := by
    rw [hquiet, card_disjSum, card_compl, card_pair ne, card_singleton, Fintype.card_fin]
    omega
  have loud : ∀ p, .inr (output p) ∉ quiet := by simp [hquiet, Fin.forall_fin_two]
  obtain ⟨X, one, zero⟩ := admissible.mds.exists_unit_codeword (.inr (output 0)) (I := quiet) (by omega) (loud 0)
  have shows (p) : M.mulVec X (output p) ≠ 0 := fun vanishes => by
    have trivial := admissible.mds.eq_zero_of_vanishes (s := insert (.inr (output p)) quiet) (z := X)
      (by rw [card_insert_of_notMem (loud p), card]) (by rw [forall_mem_insert]; exact ⟨vanishes, zero⟩)
    simp [trivial] at one
  have outputs (b u : F) (i) : M.mulVec (Pi.single e u + b • X) i = M i e * u + b * M.mulVec X i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, mul_comm]
  refine ⟨fun B u => Pi.single e u + (B.cast : F) • X,
    ⟨fun j (other : j ≠ e) B u => by simp [other], fun i other B => ?_⟩, fun B u => ?_, fun p => ?_⟩
  · have silent : M.mulVec X i = 0 := zero (.inr i) <| by
      simpa [hquiet] using And.intro (fun same : i = output 0 => other ⟨0, same.symm⟩)
        fun same : i = output 1 => other ⟨1, same.symm⟩
    simp only [outputs, silent, mul_zero]
  · simp [show X e = 0 from zero (.inl e) (by simp [hquiet])]
  · obtain ⟨P, inClass, words⟩ := Pair.exists_affine admissible (fun _ => 1) (fun _ => Perm.sign_one) rfl
      (admissible.mds.ne_zero (output p) e) (fun B => B.cast * M.mulVec X (output p) + key p) (by simpa using shows p)
    exact ⟨S • P, by simpa using (Pair.inClass_smul (g := S)).2 inClass, by simp [words, outputs, add_assoc]⟩

/-- **A node in between.** Its off-path inputs translate the words, and they cancel the difference at `u = 0` at every
output but `i`. This is the cause of the shear. -/
theorem exists_inner (admissible : Admissible S M) {i j : Fin a} {P Q : Pair F} (passes : Passes S M i j P Q)
    (key : F) :
    ∃ z, Confined M {j} {i} z ∧ (∀ B u, z B u j = P B u) ∧ ∀ B u, S (M.mulVec (z B u) i + key) = Q B u := by
  obtain ⟨d, rfl⟩ := passes
  have mds := admissible.mds
  obtain ⟨j', other⟩ := Fintype.exists_ne_of_one_lt_card (by have := admissible.three_le; simp; omega) j
  let δ (B : F2) : F := P 0 0 + P B 0
  let z (B : F2) (u : F) : Fin a → F :=
    Pi.single j (P B u + δ B) + Pi.single j' ((M i j')⁻¹ * (M i j * d + key)) + (δ B * (M⁻¹ j i)⁻¹) • (M⁻¹ · i)
  have outputs (B u k) : M.mulVec (z B u) k = M k j * (P B u + δ B) + M k j' * ((M i j')⁻¹ * (M i j * d + key)) +
      δ B * (M⁻¹ j i)⁻¹ * if k = i then 1 else 0 := by
    simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      op_smul_eq_mul, Matrix.col_apply, mds.mulVec_inv_column]
  refine ⟨z, ⟨fun k (ne : k ≠ j) B u => by simp [z, ne], fun k (ne : k ≠ i) B => ?_⟩, fun B u => ?_, fun B u => ?_⟩
  · simp only [outputs, ite_eq_right ne, δ]
    grind
  · simp [z, other.symm, mds.inv_ne_zero j i, CharTwo.add_cancel_right]
  · simp only [outputs, passNode, Pi.smul_apply, smul_eq_mul, Perm.mul_apply, Pair.shear_apply, coe_addRight,
      scaling_apply (mds.ne_zero i j), shearFactor, ite_true, mul_inv, δ, mul_inv_cancel_left₀ (mds.ne_zero i j')]
    congr 1
    grind [mds.ne_zero i j]

/-- **The sink.** The two paths bring multiples of the same permutation of `u`, which cancel at the exit port `e` and at
no other output. The permutations for the two values of `B` agree only at `u = 0`. -/
theorem exists_sink (admissible : Admissible S M) (e : Fin a) (input : Fin 2 → Fin a) (ne : input 0 ≠ input 1)
    (ε : ℤˣ) :
    ∃ z, Confined M (Set.range input) {e} z ∧ (∀ B u, M.mulVec (z B u) e = M.mulVec (z B 0) e) ∧
      (∀ i, i ≠ e → ∀ u, M.mulVec (z 1 u) i = M.mulVec (z 0 u) i → u = 0) ∧
      ∀ p, ∃ P : Pair F, P.InClass ε ∧ ∀ B u, z B u (input p) = P B u := by
  have mds := admissible.mds
  obtain ⟨π₀, hπ₀⟩ := sign_surjective F ε
  obtain ⟨θ, -, outside⟩ := exists_mem_notMem_of_card_lt_card (s := {0, 1}) (t := univ)
    (card_le_two.trans_lt (lt_of_lt_of_le (by decide) admissible.eight_le))
  rw [mem_insert, mem_singleton, not_or] at outside
  obtain ⟨π, signs, agree, differ⟩ : ∃ π : F2 → Perm F, (∀ B, sign (π B) = ε) ∧ (∀ B, π B 0 = π 0 0) ∧
      ∀ u, π 1 u = π 0 u → u = 0 := by
    refine ⟨Pair.of π₀ (π₀ * scaling θ), fun B => ?_, fun B => ?_, fun u same => ?_⟩
    · rcases F2.eq_zero_or_one B with rfl | rfl <;> simp [hπ₀, sign_scaling]
    · rcases F2.eq_zero_or_one B with rfl | rfl <;> simp [scaling_apply outside.1]
    · have fixed : θ * u = 1 * u := by simpa [scaling_apply outside.1] using same
      exact by_contra fun nonzero => outside.2 (mul_right_cancel₀ nonzero fixed)
  let z (B : F2) (u : F) : Fin a → F := Pi.single (input 0) ((M e (input 0))⁻¹ * π B u) +
    Pi.single (input 1) ((M e (input 1))⁻¹ * π B u) + (B.cast : F) • (M⁻¹ · e)
  let γ (i : Fin a) : F := M i (input 0) / M e (input 0) + M i (input 1) / M e (input 1)
  have outputs (B u i) : M.mulVec (z B u) i = γ i * π B u + B.cast * if i = e then 1 else 0 := by
    simp only [z, γ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, op_smul_eq_mul, Matrix.col_apply, mds.mulVec_inv_column, div_eq_mul_inv, add_mul, mul_assoc]
  have cancels : γ e = 0 := by simp only [γ, div_self (mds.ne_zero _ _), CharTwo.add_self_eq_zero]
  have remains (i) (other : i ≠ e) : γ i ≠ 0 := fun zero =>
    mds.minor_two other ne ((div_eq_div_iff (mds.ne_zero _ _) (mds.ne_zero _ _)).1 (CharTwo.add_eq_zero.1 zero))
  refine ⟨z, ⟨fun j other B u => ?_, fun i (other : i ≠ e) B => ?_⟩, fun B u => ?_,
    fun i other u same => ?_, fun p => ?_⟩
  · have off (p) : j ≠ input p := fun same => other ⟨p, same.symm⟩
    simp [z, off]
  · simp only [outputs, ite_eq_right other, mul_zero, agree B]
  · simp only [outputs, cancels, zero_mul]
  · simp only [outputs, ite_eq_right other, mul_zero, add_zero] at same
    exact differ u (mul_left_cancel₀ (remains i other) same)
  · obtain ⟨P, inClass, words⟩ := Pair.exists_affine admissible π signs (agree 1).symm
      (inv_ne_zero (mds.ne_zero e (input p))) (fun B => B.cast * M⁻¹ (input p) e)
      (by simpa using (mds.inv_ne_zero (input p) e).symm)
    refine ⟨P, inClass, fun B u => ?_⟩
    rw [words]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp [z, ne, ne.symm]

end RandomWiring

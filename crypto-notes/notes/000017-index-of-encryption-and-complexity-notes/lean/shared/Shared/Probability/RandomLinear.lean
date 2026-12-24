import Shared.Probability.Basic

/-! # Linear functions of uniform vectors and matrices over a finite field -/

noncomputable section

open Matrix

variable {F m n : Type*} [Field F] [Fintype F]

/-- The inner product of a nonzero vector with a uniform vector is uniform. -/
theorem law_dotProduct [Fintype n] {v : n → F} (hv : v ≠ 0) : (law fun w => v ⬝ᵥ w) = unif F := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact law_of_surjective (AddMonoidHom.mk' (v ⬝ᵥ ·) (dotProduct_add v))
    fun b => ⟨Pi.single i ((v i)⁻¹ * b), (dotProduct_single ..).trans (mul_inv_cancel_left₀ hi b)⟩

theorem law_dotProduct_left [Fintype n] {v : n → F} (hv : v ≠ 0) : (law fun w => w ⬝ᵥ v) = unif F :=
  (law_congr fun w => dotProduct_comm w v).trans (law_dotProduct hv)

/-- A nontrivial linear combination of uniform vectors is uniform. -/
theorem law_sum_smul {V : Type*} [AddCommGroup V] [Module F V] [Finite V] [Fintype n] {c : n → F} (hc : c ≠ 0) :
    (law fun B : n → V => ∑ q, c q • B q) = unif V := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  refine law_of_surjective (AddMonoidHom.mk' (fun B : n → V => ∑ q, c q • B q) fun B B' => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]) fun z => ⟨Pi.single i ((c i)⁻¹ • z), ?_⟩
  exact (Finset.sum_eq_single i (fun q _ h => by simp [h]) (by simp)).trans
    (by rw [Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hi, one_smul])

/-- A uniform matrix sends a nonzero vector to a uniform vector. -/
theorem law_mulVec [Finite m] [Fintype n] {v : n → F} (hv : v ≠ 0) :
    (law fun A : Matrix m n F => A *ᵥ v) = unif (m → F) :=
  (law_pi_eq_pi fun (_ : m) (w : n → F) => w ⬝ᵥ v).trans (by rw [law_dotProduct_left hv, unif_fun])

theorem law_vecMul [Fintype m] [Finite n] {v : m → F} (hv : v ≠ 0) :
    (law fun A : Matrix m n F => v ᵥ* A) = unif (n → F) :=
  (law_congr fun A : m → n → F => funext fun j => by simp [vecMul, dotProduct, Finset.sum_apply]).trans
    (law_sum_smul (V := n → F) hv)

/-- A family of functions is universal if the difference of any two values is uniform. -/
theorem isUniversalHash_of_law_sub {K α G : Type*} [Finite K] [Nonempty K] [AddGroup G] [Finite G] {h : K → α → G}
    (H : ∀ x y, x ≠ y → (law fun k => h k x - h k y) = unif G) : (law h).IsUniversalHash := fun x y ne => by
  rw [← mass_unif' (0 : G), ← H x y ne]
  exact (unif K).pr_mono fun k => sub_eq_zero.2

/-- Multiplication by a uniform matrix is a universal hash function. -/
theorem isUniversalHash_mulVec [Finite m] [Fintype n] : (law fun (A : Matrix m n F) v => A *ᵥ v).IsUniversalHash :=
  isUniversalHash_of_law_sub fun x y ne => by simpa only [mulVec_sub] using law_mulVec (m := m) (sub_ne_zero.2 ne)

theorem isUniversalHash_vecMul [Fintype m] [Finite n] : (law fun (A : Matrix m n F) v => v ᵥ* A).IsUniversalHash :=
  isUniversalHash_of_law_sub fun x y ne => by simpa only [sub_vecMul] using law_vecMul (n := n) (sub_ne_zero.2 ne)

theorem isUniversalHash_dotProduct [Fintype n] : (law fun (r v : n → F) => r ⬝ᵥ v).IsUniversalHash :=
  isUniversalHash_of_law_sub fun x y ne => by simpa only [dotProduct_sub] using law_dotProduct_left (sub_ne_zero.2 ne)

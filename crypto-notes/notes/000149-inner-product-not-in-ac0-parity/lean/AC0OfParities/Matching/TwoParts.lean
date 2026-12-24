import AC0OfParities.Matching.Switch
import Shared.LinearAlgebra.RankBlocks

/-!
# Two parts

Switches for two functions on disjoint variables give a switch for their sum (Figure 2, and Steps 2 and 3 of the proof of
Lemma 3.1). It is the differential `∂₁ + J₁ ∂₂` of the tensor product. The way back switches the first part if it has a
partner, and otherwise the second. Only what is left over in both parts is left over: this is the Künneth formula.
-/

noncomputable section

namespace AC0OfParities

open Submodule Matrix Kronecker

variable {Ω Ω₁ Ω₂ : Type} (e : Ω ≃ Ω₁ × Ω₂) {D : ℕ}

/-! ## Tensor products -/

/-- The product of a function of the first part and a function of the second. -/
def times (x : Ω₁ → ℝ) (y : Ω₂ → ℝ) : Ω → ℝ := fun z => x (e z).1 * y (e z).2

/-- The same product, as a bilinear map. -/
def timesₗ (R : Type) [CommRing R] [Algebra R ℝ] : (Ω₁ → ℝ) →ₗ[R] (Ω₂ → ℝ) →ₗ[R] Ω → ℝ :=
  (LinearMap.mul R _).compl₁₂ (.funLeft R ℝ fun z => (e z).1) (.funLeft R ℝ fun z => (e z).2)

theorem timesₗ_apply (R : Type) [CommRing R] [Algebra R ℝ] (x y) : timesₗ e R x y = times e x y := rfl

/-- `A` acts on the first part and `B` on the second. -/
def tensor (A : Matrix Ω₁ Ω₁ ℝ) (B : Matrix Ω₂ Ω₂ ℝ) : Matrix Ω Ω ℝ := (A ⊗ₖ B).submatrix e e

section
variable (A A' : Matrix Ω₁ Ω₁ ℝ) (B B' : Matrix Ω₂ Ω₂ ℝ)

theorem tensor_apply (z z' : Ω) : tensor e A B z z' = A (e z).1 (e z').1 * B (e z).2 (e z').2 := rfl

theorem diagonal_times [DecidableEq Ω] [DecidableEq Ω₁] [DecidableEq Ω₂] (x y) :
    diagonal (times e x y) = tensor e (diagonal x) (diagonal y) := by
  rw [tensor, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  rfl

variable [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

theorem tensor_mul : tensor e A B * tensor e A' B' = tensor e (A * A') (B * B') := by
  rw [tensor, tensor, tensor, submatrix_mul_equiv, mul_kronecker_mul]

theorem tensor_mulVec (x y) : tensor e A B *ᵥ times e x y = times e (A *ᵥ x) (B *ᵥ y) := by
  funext z
  simp only [mulVec, dotProduct, times, tensor_apply, ← e.symm.sum_comp, Equiv.apply_symm_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

variable [Fintype Ω] [DecidableEq Ω] [DecidableEq Ω₁] [DecidableEq Ω₂]
  {M₁ : Submodule (𝓡 D) (Ω₁ → ℝ)} {M₂ : Submodule (𝓡 D) (Ω₂ → ℝ)}

/-- The products of the members of two lattices span a lattice. -/
theorem isLattice_times (h₁ : M₁.IsLattice ℝ) (h₂ : M₂.IsLattice ℝ) : (map₂ (timesₗ e (𝓡 D)) M₁ M₂).IsLattice ℝ := by
  have products : map₂ (timesₗ e ℝ) ⊤ ⊤ ≤ span ℝ (map₂ (timesₗ e (𝓡 D)) M₁ M₂) := by
    rw [← h₁.span_eq_top, ← h₂.span_eq_top, map₂_span_span]
    exact span_mono (Set.image2_subset_iff.2 fun _ hx _ hy => apply_mem_map₂ (timesₗ e (𝓡 D)) hx hy)
  refine ⟨h₁.fg.map₂ _ h₂.fg, eq_top_of_indicators fun a => products ?_⟩
  convert apply_mem_map₂ (timesₗ e ℝ) (mem_top (x := Pi.single (e a).1 1)) (mem_top (x := Pi.single (e a).2 1)) using 1
  funext z
  simp only [timesₗ_apply, times, Pi.single_apply, ← e.injective.eq_iff, Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]

variable [Fintype Ω₁] [Fintype Ω₂]

theorem tensor_mem {A B} (hA : A ∈ integralOn M₁) (hB : B ∈ integralOn M₂) :
    tensor e A B ∈ integralOn (map₂ (timesₗ e (𝓡 D)) M₁ M₂) := by
  rw [map₂_eq_span_image2]
  refine mem_integralOn_span ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact subset_span ⟨_, hA x hx, _, hB y hy, (tensor_mulVec e A B x y).symm⟩

/-! ## The switch for two parts -/

namespace Switch

section
variable {c q : ℝ} {Λ Λ' : Set (Ω → ℝ)} {f : Ω → ZMod 2} (s : Switch D c Λ f q)

theorem leftover_eq : s.leftover = 1 - (s.d * s.σ + s.σ * s.d) := eq_sub_of_add_eq' s.homotopy

theorem leftover_mem : s.leftover ∈ integralOn s.M :=
  s.leftover_eq ▸ sub_mem (one_mem _) (add_mem (mul_mem s.d_mem s.σ_mem) (mul_mem s.σ_mem s.d_mem))

theorem d_mul_leftover : s.d * s.leftover = s.leftover * s.d := by
  have : s.d * (s.d * s.σ) = 0 := by rw [← mul_assoc, s.d_mul_d, zero_mul]
  simp [leftover_eq, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, s.d_mul_d, this]

theorem leftover_mul_J : s.leftover * J f = J f * s.leftover := by
  have twice {S T} (hS : Flips f S) (hT : Flips f T) : S * T * J f = J f * (S * T) := by
    rw [mul_assoc, hT, mul_neg, ← mul_assoc, hS, neg_mul, neg_neg, mul_assoc]
  simp only [leftover_eq, mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, twice s.d_flips s.σ_flips,
    twice s.σ_flips s.d_flips]

/-- It is enough that a switch nearly commutes with generators. -/
def ofSpan (sub : Λ' ⊆ span (𝓡 D) Λ) : Switch D c Λ' f q :=
  { s with
    nearly_commutes := fun p hp => by
      replace hp : p ∈ span (𝓡 D) Λ := sub hp
      induction hp using span_induction with
      | mem p hp => exact s.nearly_commutes p hp
      | zero => simp [show diagonal (0 : Ω → ℝ) = 0 from diagonal_zero]
      | add p p' _ _ h h' =>
        rw [show diagonal (p + p') = _ from (diagonal_add p p').symm, mul_add, add_mul, add_sub_add_comm, smul_add]
        exact ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
      | smul r p _ h =>
        rw [show diagonal (r • p) = _ from diagonal_smul (r : ℝ) p, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]
        exact ⟨smul_mem_integralOn r.2 h.1, smul_mem_integralOn r.2 h.2⟩ }

end

variable {c q₁ q₂ : ℝ} {Λ₁ : Set (Ω₁ → ℝ)} {Λ₂ : Set (Ω₂ → ℝ)} {f : Ω → ZMod 2} {f₁ : Ω₁ → ZMod 2} {f₂ : Ω₂ → ZMod 2}

/-- **The fractions that are left over multiply.** -/
def twoParts (s₁ : Switch D c Λ₁ f₁ q₁) (s₂ : Switch D c Λ₂ f₂ q₂) (hf : ∀ z, f z = f₁ (e z).1 + f₂ (e z).2) :
    Switch D c (Set.image2 (times e) Λ₁ Λ₂) f (q₁ * q₂) :=
  have hJ : J f = tensor e (J f₁) (J f₂) :=
    .trans (congrArg diagonal (funext fun z => (congrArg bitSign (hf z)).trans (bitSign_add _ _)))
      (diagonal_times e (asSign f₁) (asSign f₂))
  { M := map₂ (timesₗ e (𝓡 D)) s₁.M s₂.M
    isLattice := isLattice_times e s₁.isLattice s₂.isLattice
    d := tensor e s₁.d 1 + tensor e (J f₁) s₂.d
    σ := tensor e s₁.σ 1 + tensor e (J f₁ * s₁.leftover) s₂.σ
    leftover := tensor e s₁.leftover s₂.leftover
    d_mul_d := by
      simp only [add_mul, mul_add, tensor_mul, d_mul_d, show s₁.d * J f₁ = _ from s₁.d_flips]
      ext
      simp [tensor_apply]
    homotopy := by
      have one : (1 : Matrix Ω Ω ℝ) = tensor e (s₁.d * s₁.σ + s₁.σ * s₁.d + s₁.leftover) 1 := by simp [s₁.homotopy, tensor]
      have cross : s₁.d * (J f₁ * s₁.leftover) = -(J f₁ * s₁.leftover * s₁.d) := by
        rw [← mul_assoc, s₁.d_flips, neg_mul, mul_assoc, d_mul_leftover, mul_assoc]
      have left : J f₁ * (J f₁ * s₁.leftover) = s₁.leftover := by rw [← mul_assoc, J_mul_J, one_mul]
      have right : J f₁ * s₁.leftover * J f₁ = s₁.leftover := by rw [mul_assoc, leftover_mul_J, left]
      simp only [one, add_mul, mul_add, tensor_mul, one_mul, mul_one, cross, left, right, show s₁.σ * J f₁ = _ from s₁.σ_flips,
        s₂.leftover_eq]
      ext
      simp only [tensor_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
      ring
    rank_leftover := by
      rw [tensor, rank_submatrix, rank_kronecker, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, s₁.rank_leftover, s₂.rank_leftover]
    d_flips := by
      simp only [Flips, hJ, add_mul, mul_add, tensor_mul, show s₁.d * J f₁ = _ from s₁.d_flips,
        show s₂.d * J f₂ = _ from s₂.d_flips]
      ext
      simp [tensor_apply, add_comm]
    σ_flips := by
      simp only [Flips, hJ, add_mul, mul_add, tensor_mul, show s₁.σ * J f₁ = _ from s₁.σ_flips,
        show s₂.σ * J f₂ = _ from s₂.σ_flips, mul_assoc, leftover_mul_J]
      ext
      simp [tensor_apply, add_comm]
    d_mem := add_mem (tensor_mem e s₁.d_mem (one_mem _)) (tensor_mem e s₁.J_mem s₂.d_mem)
    σ_mem := add_mem (tensor_mem e s₁.σ_mem (one_mem _)) (tensor_mem e (mul_mem s₁.J_mem s₁.leftover_mem) s₂.σ_mem)
    bit_mem := by
      convert add_mem (tensor_mem e s₁.bit_mem (one_mem _)) (tensor_mem e s₁.J_mem s₂.bit_mem) using 1
      rw [← diagonal_one, J, ← diagonal_times, ← diagonal_times, diagonal_add]
      refine congrArg diagonal (funext fun z => ?_)
      simp only [asBit, asSign, times, hf]
      obtain h₁ | h₁ := bit_cases (f₁ (e z).1) <;> obtain h₂ | h₂ := bit_cases (f₂ (e z).2) <;>
        simp [h₁, h₂, show (1 + 1 : ZMod 2) = 0 from rfl]
    nearly_commutes := by
      rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      obtain ⟨mem₁, commutator₁⟩ := s₁.nearly_commutes p₁ hp₁
      obtain ⟨mem₂, commutator₂⟩ := s₂.nearly_commutes p₂ hp₂
      rw [diagonal_times]
      refine ⟨tensor_mem e mem₁ mem₂, ?_⟩
      convert add_mem (tensor_mem e commutator₁ mem₂) (tensor_mem e (mul_mem s₁.J_mem mem₁) commutator₂) using 1
      simp only [add_mul, mul_add, tensor_mul, one_mul, mul_one, J, (commute_diagonal p₁ _).eq]
      ext
      simp only [tensor_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring }

end Switch

end AC0OfParities

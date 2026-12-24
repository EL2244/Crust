import RandomizedEncodings.Junk.Vote
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Rank

/-!
# Computing a predicate modulo junk

A local matrix computes the bit `v` if it acts as multiplication by `v`, apart from junk that lies in a fixed subspace.
We describe that subspace as the kernel of a matrix `Φ`, through which the decoder reads. The junk of several predicates
adds up, and so does the junk of the factors of a product.
-/

noncomputable section

namespace RandomizedEncodings.Junk

open Complexity Finset Matrix Module
open scoped Pointwise

variable {Y ι ι' σ A A' : Type} [Fintype ι] [Fintype ι']

/-- Some local matrix computes `v` modulo the kernel of `Φ`. -/
def Computes [DecidableEq σ] (address : ι → Y → A) (Φ : Matrix σ ι F2) (v : Y → F2) : Prop :=
  ∃ H : Y → Matrix ι σ F2, IsLocal address H ∧ ∀ y, Φ * H y = v y • 1

/-- All predicates in `S` are computed modulo one junk space, which has at most a fraction `δ` of the dimension. -/
def ComputesWithJunk (address : ι → Y → A) (δ : ℝ) (S : Set (Y → F2)) : Prop :=
  ∃ (m : ℕ) (Φ : Matrix (Fin m) ι F2) (Ψ : Matrix ι (Fin m) F2),
    Φ * Ψ = 1 ∧ (1 - δ) * Fintype.card ι ≤ m ∧ ∀ v ∈ S, Computes address Φ v

namespace ComputesWithJunk

variable {address : ι → Y → A} {address' : ι' → Y → A'} {δ δ' : ℝ} {S S' : Set (Y → F2)}

/-- The rows of `Φ` may be indexed by any type. -/
theorem of_matrix [Fintype σ] [DecidableEq σ] {Φ : Matrix σ ι F2} {Ψ : Matrix ι σ F2} (hΦ : Φ * Ψ = 1)
    (hcard : (1 - δ) * Fintype.card ι ≤ Fintype.card σ) (h : ∀ v ∈ S, Computes address Φ v) :
    ComputesWithJunk address δ S := by
  let e := (Fintype.equivFin σ).symm
  refine ⟨_, Φ.submatrix e id, Ψ.submatrix id e, submatrix_mul_submatrix_eq_one hΦ e.injective, hcard, fun v hv => ?_⟩
  obtain ⟨H, hH, hv⟩ := h v hv
  refine ⟨fun y => (H y).submatrix id e, fun i j => hH i (e j), fun y => ?_⟩
  ext i j
  change (Φ * H y) (e i) (e j) = _
  simp [hv, Matrix.one_apply]

theorem mono (h : ComputesWithJunk address δ S) (hδ : δ ≤ δ') (hS : S' ⊆ S) : ComputesWithJunk address δ' S' :=
  let ⟨m, Φ, Ψ, hΦ, hm, h⟩ := h
  ⟨m, Φ, Ψ, hΦ, le_trans (by gcongr) hm, fun v hv => h v (hS hv)⟩

theorem reindex (h : ComputesWithJunk address δ S) (e : ι' ≃ ι)
    (he : ∀ i, (address (e i)).FactorsThrough (address' i)) : ComputesWithJunk address' δ S := by
  obtain ⟨m, Φ, Ψ, hΦ, hm, h⟩ := h
  refine ⟨m, Φ.submatrix id e, Ψ.submatrix e id, (submatrix_mul_equiv Φ Ψ id e id).trans hΦ,
    by rwa [Fintype.card_congr e], fun v hv => ?_⟩
  obtain ⟨H, hH, hv⟩ := h v hv
  exact ⟨fun y => (H y).submatrix e id, fun i j _ _ h => hH (e i) j (he i h),
    fun y => (submatrix_mul_equiv Φ (H y) id e id).trans (hv y)⟩

/-- The constant `1` needs no junk. -/
theorem insert_one (h : ComputesWithJunk address δ S) : ComputesWithJunk address δ (insert 1 S) := by
  obtain ⟨m, Φ, Ψ, hΦ, hm, h⟩ := h
  refine ⟨m, Φ, Ψ, hΦ, hm, ?_⟩
  rintro v (rfl | hv)
  exacts [⟨fun _ => Ψ, .const Ψ, fun _ => by simp [hΦ]⟩, h v hv]

/-- The union bound: the sum of the junk spaces serves for all the predicates. -/
theorem range {N : Type} [Fintype N] {v : N → Y → F2} (h : ∀ i, ComputesWithJunk address δ {v i}) :
    ComputesWithJunk address (Fintype.card N * δ) (Set.range v) := by
  choose m Φ Ψ hΦ hm h using h
  let junk : Submodule F2 (ι → F2) := ⨆ i, LinearMap.ker (Φ i).mulVecLin
  have each_small (i : N) : (finrank F2 (LinearMap.ker (Φ i).mulVecLin) : ℝ) ≤ δ * Fintype.card ι := by
    have dim := (Φ i).rank_add_finrank_ker
    rw [rank_eq_card_height_iff_exists_right_inverse.2 ⟨_, hΦ i⟩, Fintype.card_fin] at dim
    have : (m i : ℝ) + finrank F2 (LinearMap.ker (Φ i).mulVecLin) = Fintype.card ι := by exact_mod_cast dim
    linarith [hm i]
  have small : (finrank F2 junk : ℝ) ≤ Fintype.card N * (δ * Fintype.card ι) :=
    calc (finrank F2 junk : ℝ) ≤ ∑ i, (finrank F2 (LinearMap.ker (Φ i).mulVecLin) : ℝ) := by
          exact_mod_cast Submodule.finrank_iSup_le fun i => LinearMap.ker (Φ i).mulVecLin
      _ ≤ _ := (sum_le_sum fun i _ => each_small i).trans (by simp)
  obtain ⟨b, independent, spans⟩ := junk.perp.exists_linearIndependent_span_eq rfl
  obtain ⟨Ψ', hΨ'⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (independent.rank_matrix (M := of b))
  refine ⟨_, of b, Ψ', hΨ', ?_, ?_⟩
  · have : (finrank F2 junk : ℝ) + finrank F2 junk.perp = Fintype.card ι := by
      exact_mod_cast junk.finrank_add_finrank_perp
    linarith
  · rintro _ ⟨i, rfl⟩
    obtain ⟨H, hH, hv⟩ := h i _ rfl
    have kills : LinearMap.ker (Φ i).mulVecLin ≤ LinearMap.ker (of b).mulVecLin := fun w hw =>
      LinearMap.mem_ker.2 (funext fun j => Submodule.mem_perp'.1 (spans.le (Submodule.subset_span ⟨j, rfl⟩)) w
        (le_iSup (fun i => LinearMap.ker (Φ i).mulVecLin) i hw))
    obtain ⟨G, hG⟩ := ker_mulVecLin_le_iff.1 kills
    refine ⟨fun y => H y * (Φ i * Ψ'), hH.mul_const _, fun y => ?_⟩
    rw [← hΨ', hG, Matrix.mul_assoc G, ← Matrix.mul_assoc (Φ i), hv]
    simp [Matrix.mul_assoc]

/-- Tensor products compute products. -/
theorem products (h : ComputesWithJunk address δ S) (hδ : δ ≤ 1) (d : ℕ) :
    ComputesWithJunk (fun (x : Fin d → ι) y l => address (x l) y) (d * δ) (S ^ d) := by
  obtain ⟨m, Φ, Ψ, hΦ, hm, h⟩ := h
  refine of_matrix (Φ := tensor fun _ : Fin d => Φ) (Ψ := tensor fun _ => Ψ)
    (by rw [tensor_mul, hΦ, tensor_one]) ?_ ?_
  · have bernoulli : 1 - d * δ ≤ (1 - δ) ^ d := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -δ) (by linarith) d
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc (1 - d * δ) * (Fintype.card ι : ℝ) ^ d ≤ ((1 - δ) * Fintype.card ι) ^ d := by rw [mul_pow]; gcongr
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hm d
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := Set.mem_pow_iff_prod.1 hf
    choose H hH hv using fun l => h _ (hv l)
    exact ⟨fun y => tensor fun l => H l y, IsLocal.tensor hH,
      fun y => by simp only [tensor_mul, hv, tensor_smul, tensor_one, Finset.prod_apply]⟩

end ComputesWithJunk

end RandomizedEncodings.Junk

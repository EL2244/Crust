import Shared.Quantum.Permutation.Symmetry
import Shared.Quantum.Permutation.Transpositions

/-! # Operators that commute with relabeling

Fix an input `x`. Every operator in Kim's estimate commutes with the relabelings of inputs and outputs that fix `x`. Those
that define the embedding do more: they commute with all such operators, and so with each other. They can therefore be
treated as numbers, which is the part that Schur's lemma plays in Kim's proof. -/

noncomputable section
namespace Shared.Quantum.Kim
open Matrix Finset IdealOracle Equiv
variable {X : Type}

theorem answer_injective : (permutation X).answer.Injective := fun _ _ h => Equiv.ext fun x => congrFun h (false, x)

/-- Renames the inputs by `σ` and the outputs by `τ`. -/
def relabeling (σ τ : Perm X) : Symmetry (permutation X) where
  oracle := ⟨fun φ => τ * φ * σ⁻¹, fun φ => τ⁻¹ * φ * σ, fun φ => by simp [mul_assoc], fun φ => by simp [mul_assoc]⟩
  entry := Equiv.prodCongr σ τ
  has φ e := by show τ (φ (σ.symm (σ e.1))) = τ e.2 ↔ φ e.1 = e.2; rw [σ.symm_apply_apply, τ.injective.eq_iff]

theorem relabeling_maps {σ : Perm X} {x : X} (h : σ x = x) (τ : Perm X) : (relabeling σ τ).Maps (false, x) (false, x) :=
  ⟨τ, fun _ => Prod.ext h.symm rfl⟩

/-- Exchanges inputs and outputs. -/
def inversion (X : Type) : Symmetry (permutation X) where
  oracle := ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩
  entry := Equiv.prodComm X X
  has φ _ := φ.symm_apply_eq.trans eq_comm

theorem inversion_maps (x : X) : (inversion X).Maps (false, x) (true, x) := ⟨Equiv.refl X, fun _ => rfl⟩

variable [Fintype X] [DecidableEq X] {x : X} {M B : Op (Perm X)}

/-- `M` commutes with the relabelings that fix the input `x`. -/
def Invariant (x : X) (M : Op (Perm X)) : Prop :=
  ∀ σ τ : Perm X, σ x = x → M.submatrix (relabeling σ τ).oracle (relabeling σ τ).oracle = M

/-- `M` is Hermitian and invariant, and it commutes with every invariant operator. -/
structure Central (x : X) (M : Op (Perm X)) : Prop where
  isHermitian : M.IsHermitian
  invariant : Invariant x M
  comm : ∀ B, Invariant x B → M * B = B * M

/-- An operator that commutes with relabeling the outputs is a combination of relabelings of the inputs. -/
theorem Invariant.mul_comm (hM : Invariant x M)
    (hB : ∀ σ, M 1 σ ≠ 0 → B.submatrix (relabeling σ 1).oracle (relabeling σ 1).oracle = B) : M * B = B * M := by
  have left (φ σ : Perm X) : M φ (φ * σ) = M 1 σ := by
    simpa [relabeling] using congrFun (congrFun (hM 1 φ rfl) 1) σ
  ext φ φ'
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.mulLeft φ) fun π => M φ π * B π φ',
    ← Equiv.sum_comp ((Equiv.inv (Perm X)).trans (Equiv.mulLeft φ')) fun π => B φ π * M π φ']
  refine sum_congr rfl fun σ _ => ?_
  show M φ (φ * σ) * B (φ * σ) φ' = B φ (φ' * σ⁻¹) * M (φ' * σ⁻¹) φ'
  rw [left, show M (φ' * σ⁻¹) φ' = M 1 σ by simpa using left (φ' * σ⁻¹) σ]
  by_cases h : M 1 σ = 0
  · simp [h]
  · rw [show B φ (φ' * σ⁻¹) = B (φ * σ) φ' by simpa [relabeling] using congrFun (congrFun (hB σ h) (φ * σ)) φ', _root_.mul_comm]

theorem central_of_all (hermitian : M.IsHermitian)
    (h : ∀ σ τ : Perm X, M.submatrix (relabeling σ τ).oracle (relabeling σ τ).oracle = M) : Central x M :=
  ⟨hermitian, fun σ τ _ => h σ τ, fun _ hB => (hB.mul_comm fun σ _ => h σ 1).symm⟩

theorem central_of_answer (hermitian : M.IsHermitian) (h : Invariant x M)
    (answer : M * proj (fun φ : Perm X => φ x = x) = proj (fun φ : Perm X => φ x = x) * M) : Central x M :=
  ⟨hermitian, h, fun _ hB => h.mul_comm fun σ hσ => hB σ 1 ((mul_proj_eq_proj_mul.1 answer 1 σ hσ).2 rfl)⟩

/-! ## The operators of the embedding -/

theorem central_above (t : ℕ) : Central x (above (permutation X) (fun _ => True) t) :=
  central_of_all conjTranspose_above fun σ τ => (relabeling σ τ).above (fun _ => Iff.rfl) t

theorem central_gram : Central x ((leading (permutation X) fun _ => True)ᴴ * leading (permutation X) fun _ => True) :=
  central_of_all (isHermitian_conjTranspose_mul_self _) fun σ τ => (relabeling σ τ).gram fun _ => Iff.rfl

theorem central_above_at (t : ℕ) : Central x (above (permutation X) ((permutation X).Defined (false, x)) t) :=
  central_of_answer conjTranspose_above (fun σ τ h => (relabeling σ τ).above (relabeling_maps h τ).defined t)
    (above_mul_answer (O := permutation X) (false, x) x t)

theorem central_gram_at : Central x ((leading (permutation X) ((permutation X).Defined (false, x)))ᴴ *
    leading (permutation X) ((permutation X).Defined (false, x))) :=
  central_of_answer (isHermitian_conjTranspose_mul_self _) (fun σ τ h => (relabeling σ τ).gram (relabeling_maps h τ).defined)
    (gram_mul_comm (conjTranspose_proj _) (conjTranspose_proj _) (leading_mul_answer (O := permutation X) (false, x) x))

theorem invariant_defect (t : ℕ) : Invariant x ((defect (permutation X) (false, x) t)ᴴ * defect (permutation X) (false, x) t) :=
  fun σ τ h => by rw [← gram_submatrix _ (relabeling σ τ).database, (relabeling_maps h τ).defect]

/-! ## The sum of the transpositions at `x`

It is the sum of all transpositions minus the sum of those that fix `x`. -/

open Classical in
/-- Adds up the amplitudes of the permutations that differ from `φ` by exchanging two inputs in `S`. -/
def transpositions (S : X → Prop) : Op (Perm X) :=
  of fun φ φ' => ∑ a, ∑ b, if S a ∧ S b ∧ φ' = φ * swap a b then 1 else 0

theorem isHermitian_transpositions (S : X → Prop) : (transpositions S).IsHermitian := by
  ext φ φ'
  have (a b : X) : φ = φ' * swap a b ↔ φ' = φ * swap a b := by constructor <;> (intro h; simp [h, mul_assoc])
  simp only [conjTranspose_apply, transpositions, of_apply, star_sum, apply_ite star, star_one, star_zero]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hc : S a ∧ S b ∧ φ' = φ * swap a b
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, (this a b).2 hc.2.2⟩]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1, (this a b).1 h.2.2⟩]

theorem transpositions_submatrix {S : X → Prop} {σ : Perm X} (h : ∀ a, S (σ a) ↔ S a) (τ : Perm X) :
    (transpositions S).submatrix (relabeling σ τ).oracle (relabeling σ τ).oracle = transpositions S := by
  ext φ φ'
  simp only [submatrix_apply, transpositions, of_apply]
  symm
  refine Fintype.sum_equiv σ _ _ fun a => Fintype.sum_equiv σ _ _ fun b => ?_
  have : (relabeling σ τ).oracle φ * swap (σ a) (σ b) = (relabeling σ τ).oracle (φ * swap a b) := by
    simp [relabeling, swap_apply_apply, mul_assoc]
  have same : S (σ a) ∧ S (σ b) ∧ (relabeling σ τ).oracle φ' = (relabeling σ τ).oracle φ * swap (σ a) (σ b) ↔
      S a ∧ S b ∧ φ' = φ * swap a b := by rw [h, h, this, (relabeling σ τ).oracle.injective.eq_iff]
  by_cases hc : S a ∧ S b ∧ φ' = φ * swap a b
  · rw [ite_eq_left hc, ite_eq_left (same.2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt same.1 hc)]

open Classical in
theorem transpositions_mulVec (S : X → Prop) [DecidablePred S] (ψ : Ket (Perm X)) (φ : Perm X) :
    (transpositions S *ᵥ ψ) φ = ∑ a with S a, ∑ b with S b, ψ (φ * swap a b) := by
  simp only [mulVec, dotProduct, transpositions, of_apply, sum_mul, sum_filter]
  refine sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans ?_)
  by_cases ha : S a
  · rw [ite_eq_left ha]
    exact sum_congr rfl fun b _ => by by_cases hb : S b <;> simp [ha, hb]
  · simp [ha]

theorem exists_swap_eigenvalue {ψ : Ket (Perm X)} (h : ∀ M, Central x M → ∃ a : ℝ, M *ᵥ ψ = a • ψ) :
    ∃ c : ℝ, ∀ φ, ∑ y, ψ (φ * swap x y) = c * ψ φ := by
  obtain ⟨a, ha⟩ := h _ (central_of_all (isHermitian_transpositions fun _ => True) fun _ => transpositions_submatrix fun _ => Iff.rfl)
  obtain ⟨b, hb⟩ := h _ (central_of_answer (isHermitian_transpositions (· ≠ x))
    (fun σ τ h => transpositions_submatrix (fun _ => σ.injective.ne_iff' h) τ) (mul_proj_eq_proj_mul.2 fun φ φ' h => by
      obtain ⟨a, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨b, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨ha, hb, e⟩ : a ≠ x ∧ b ≠ x ∧ φ' = φ * swap a b := by_contra fun h' => h (ite_eq_right h')
      rw [e, Perm.mul_apply, swap_apply_of_ne_of_ne ha.symm hb.symm]))
  refine ⟨(a - b + 1) / 2, fun φ => ?_⟩
  have ha := congrFun ha φ
  have hb := congrFun hb φ
  rw [transpositions_mulVec, real_smul_eq, Pi.smul_apply, smul_eq_mul] at ha hb
  simp only [filter_ne', sum_erase_eq_sub (mem_univ x), sum_sub_distrib, Equiv.swap_comm _ x] at hb
  rw [filter_true_of_mem fun _ _ => trivial] at ha
  rw [show φ * swap x x = φ by ext; simp] at hb
  push_cast
  linear_combination (ha - hb) / 2

end Shared.Quantum.Kim

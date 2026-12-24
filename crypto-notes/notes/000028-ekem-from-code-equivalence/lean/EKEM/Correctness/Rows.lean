import EKEM.Scheme.Laws
import EKEM.Scheme.Words
import Shared.Probability.Basic

/-! # The chance that given words are codewords (Lemma 10.2)

Adding a fixed matrix to `T` does not change its distribution. Matrices of rank two let us change one row of the code
and keep the rows that we know, so that row has many equally likely values. -/

noncomputable section
namespace EKEM
open Matrix Module Finset

variable {S T : Matrix (Fin R) (Fin R) F} {U : Submodule F Word} {v : Word}

theorem natCard_eq (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] : Nat.card V = 37 ^ finrank F V := by
  rw [natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, card_F]

theorem pr_exists_le_natCard {α ι : Type} [Finite ι] (μ : Law α) {E : ι → α → Prop} {p : ℝ} (h : ∀ i, μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i, E i a) ≤ Nat.card ι * p := by
  have := Fintype.ofFinite ι
  exact Nat.card_eq_fintype_card (α := ι) ▸ μ.pr_exists_le_card_mul_const h

theorem pr_admissible_pos : 0 < (unif (Matrix (Fin R) (Fin R) F)).pr Admissible := pr_unif_pos ⟨0, by simp [Admissible]⟩

theorem mem_support_uniformMatrix : T ∈ uniformMatrix.support ↔ Admissible T :=
  (Law.mem_support_cond pr_admissible_pos).trans (and_iff_right (mem_support_unif T))

theorem pr_matrix_add (hS : Admissible S) (E : Matrix (Fin R) (Fin R) F → Prop) :
    (uniformMatrix.pr fun T => E (T + S)) = uniformMatrix.pr E := by
  have same (T) : Admissible (T + S) ↔ Admissible T := by
    simp only [Admissible, transpose_add, hS.1, neg_add, add_left_inj, Matrix.add_apply, hS.2, add_zero]
  rw [uniformMatrix, Law.pr_cond pr_admissible_pos, Law.pr_cond pr_admissible_pos,
    ← pr_unif_comp (law_add_right S) fun T => Admissible T ∧ E T]
  simp only [same]

/-- The matrices `aᵀ b - bᵀ a` with `b ∈ B` keep the words of `U`, and add `b` to the row of `v`. -/
theorem pow_mul_pr_mem_le (a : Fin R → F) (B : Submodule F (Fin R → F)) (hUa : ∀ u ∈ U, xPart u ⬝ᵥ a = 0)
    (hva : xPart v ⬝ᵥ a = 1) (hB : ∀ b ∈ B, ∀ u ∈ U ⊔ F ∙ v, xPart u ⬝ᵥ b = 0)
    (corner : ∀ b ∈ B, ∀ i j : Fin w, a (i.natAdd _) * b (j.natAdd _) = 0) :
    37 ^ finrank F B * (uniformMatrix.pr fun T => U ≤ matrixCode T ∧ v ∈ matrixCode T) ≤
      uniformMatrix.pr fun T => U ≤ matrixCode T := by
  classical
  have each (b) (hb : b ∈ univ.filter (· ∈ B)) :
      (uniformMatrix.pr fun T => zPart v - xPart v ᵥ* T = b ∧ U ≤ matrixCode T) =
        uniformMatrix.pr fun T => U ≤ matrixCode T ∧ v ∈ matrixCode T := by
    have hb := (mem_filter.1 hb).2
    have admissible : Admissible (vecMulVec a b - vecMulVec b a) :=
      ⟨by simp [transpose_vecMulVec], fun i j => by
        rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply, mul_comm (b _), corner b hb, corner b hb, sub_self]⟩
    rw [← pr_matrix_add admissible fun T => U ≤ matrixCode T ∧ v ∈ matrixCode T]
    refine Law.pr_congr _ fun T => and_comm.trans (and_congr ?_ ?_)
    · refine forall₂_congr fun u hu => ?_
      simp [mem_matrixCode, vecMul_add, vecMul_sub, vecMul_vecMulVec, hUa u hu, hB b hb u (Submodule.mem_sup_left hu)]
    · simp [mem_matrixCode, vecMul_add, vecMul_sub, vecMul_vecMulVec, hva, sub_eq_iff_eq_add',
        hB b hb v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))]
  have card : #(univ.filter (· ∈ B)) = 37 ^ finrank F B := by
    rw [← natCard_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [uniformMatrix.pr_eq_sum_fiber (fun T => U ≤ matrixCode T) fun T => zPart v - xPart v ᵥ* T]
  refine le_trans (le_of_eq ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset (· ∈ B) _) fun _ _ _ => Law.pr_nonneg _ _)
  rw [sum_congr rfl each, sum_const, card, nsmul_eq_mul]
  norm_num

/-- One more codeword. -/
theorem pr_mem_le (hU : ∀ u ∈ U, (block₂ u).1 = 0) (hv : (block₂ v).1 = 0) (new : v ∉ U) :
    (uniformMatrix.pr fun T => U ⊔ (F ∙ v) ≤ matrixCode T) ≤
      37 ^ (finrank F U + 1) / 37 ^ R * uniformMatrix.pr fun T => U ≤ matrixCode T := by
  let x := isLinear_xPart.mk' _
  simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem]
  by_cases old : xPart v ∈ U.map x
  · obtain ⟨u, hu, (same : xPart u = xPart v)⟩ := old
    refine (Law.pr_eq_zero _ fun T h => ?_).trans_le (mul_nonneg (by positivity) (Law.pr_nonneg _ _))
    exact new (eq_of_parts same (by rw [mem_matrixCode.1 (h.1 hu), same, mem_matrixCode.1 h.2]) ▸ hu)
  obtain ⟨a, ha, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one old
  have cut {u : Word} (hu : (block₂ u).1 = 0) : xPart u ⬝ᵥ Fin.append (a ∘ Fin.castAdd w) 0 = xPart u ⬝ᵥ a := by
    rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add (b := w) (a := half + w)]
    simp [hu]
  have key := pow_mul_pr_mem_le (U := U) (v := v) _ ((U ⊔ F ∙ v).map x).perp
    (fun u hu => (cut (hU u hu)).trans (Submodule.mem_perp.1 ha _ ⟨u, hu, rfl⟩)) ((cut hv).trans one)
    (fun b hb u hu => Submodule.mem_perp.1 hb _ ⟨u, hu, rfl⟩) (by simp)
  have dim : R ≤ finrank F U + 1 + finrank F ((U ⊔ F ∙ v).map x).perp := by
    have := Submodule.finrank_add_finrank_perp ((U ⊔ F ∙ v).map x)
    have le := Submodule.finrank_map_le x (U ⊔ F ∙ v)
    rw [Submodule.finrank_sup_span_singleton new] at le
    rw [Fintype.card_fin] at this
    omega
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) dim) (Law.pr_nonneg _ _)).trans ?_
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **Lemma 10.2.** -/
theorem pr_le_matrixCode {d : ℕ} (hU : ∀ u ∈ U, (block₂ u).1 = 0) (dim : finrank F U = d) :
    (uniformMatrix.pr fun T => U ≤ matrixCode T) ≤ 37 ^ (d + 1).choose 2 / 37 ^ (d * R) := by
  induction d generalizing U with
  | zero => simpa using Law.pr_le_one _ _
  | succ d ih =>
    obtain ⟨V, le, hV⟩ := U.exists_le_finrank_eq (d := d) (by omega)
    obtain ⟨v, hv, new⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le (by rintro rfl; omega))
    have hV' := fun u hu => hU u (le hu)
    calc _ ≤ uniformMatrix.pr fun T => V ⊔ (F ∙ v) ≤ matrixCode T :=
          Law.pr_mono _ fun T => (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 hv)).trans
      _ ≤ 37 ^ (d + 1) / 37 ^ R * (37 ^ (d + 1).choose 2 / 37 ^ (d * R)) :=
          (pr_mem_le hV' (hU v hv) new).trans (hV ▸ mul_le_mul_of_nonneg_left (hV ▸ ih hV' hV) (by positivity))
      _ = _ := by
          rw [div_mul_div_comm, ← pow_add, ← pow_add, Nat.choose_succ_succ' (d + 1), Nat.choose_one_right, Nat.succ_mul,
            add_comm R]

/-- A weaker bound that holds for every nonzero word. -/
theorem pr_mem_matrixCode (hv : v ≠ 0) : (uniformMatrix.pr fun T => v ∈ matrixCode T) ≤ 1 / 37 ^ (half + w - 1) := by
  by_cases zero : xPart v = 0
  · rw [Law.pr_eq_zero _ fun T h => hv (eq_zero_of_parts zero (by simpa [zero] using mem_matrixCode.1 h))]
    positivity
  obtain ⟨a, -, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (S := ⊥) (v := xPart v) (by simpa using zero)
  let f : (Fin R → F) →ₗ[F] F × (Fin w → F) :=
    (dotProductBilin F F (xPart v)).prod (LinearMap.funLeft F F (Fin.natAdd _))
  have key := pow_mul_pr_mem_le (U := ⊥) a (LinearMap.ker f) (by simp) one
    (fun b hb u hu => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (bot_sup_eq (F ∙ v) ▸ hu)
      simp [show xPart v ⬝ᵥ b = 0 from congrArg (·.1) hb])
    fun b hb i j => mul_eq_zero_of_right _ (congrArg (·.2 j) hb)
  have dim : half + w - 1 ≤ finrank F (LinearMap.ker f) := by
    have sum := f.finrank_range_add_finrank_ker
    have le := (LinearMap.range f).finrank_le
    have : R = half + w + w := rfl
    simp only [finrank_prod, finrank_self, finrank_fintype_fun_eq_card, Fintype.card_fin] at sum le
    omega
  simp only [bot_le, true_and, Law.pr_true] at key
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) dim) (Law.pr_nonneg _ _)).trans key

end EKEM

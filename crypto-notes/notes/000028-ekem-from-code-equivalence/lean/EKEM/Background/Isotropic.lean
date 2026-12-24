import EKEM.Background.Forms
import Shared.Probability.Uniform

/-! # Lengths and products of random vectors are almost uniform

Both facts follow from a second moment, in place of the usual Gauss sums. -/

noncomputable section
namespace EKEM
open Module Submodule

/-- Schur's test, for a matrix with few nonzero entries in each row and column. -/
theorem abs_ex_sparse_le {α : Type} (μ : Law α) (h : α → ℝ) {C : α → α → ℝ} {near : α → α → Prop} {δ : ℝ}
    (bounded : ∀ u v, |C u v| ≤ 1) (sparse : ∀ u v, C u v ≠ 0 → near u v ∧ near v u) (few : ∀ u, μ.pr (near u) ≤ δ) :
    |μ.ex fun u => μ.ex fun v => h u * h v * C u v| ≤ δ * μ.ex fun u => h u ^ 2 := by
  classical
  let part (u v : α) : ℝ := h u ^ 2 / 2 * if near u v then 1 else 0
  have split (u v) : |h u * h v * C u v| ≤ part u v + part v u := by
    by_cases zero : C u v = 0
    · simp only [zero, mul_zero, abs_zero, part]
      split_ifs <;> positivity
    · simp only [part, sparse u v zero, ite_true, abs_mul]
      nlinarith [sq_nonneg (|h u| - |h v|), sq_abs (h u), sq_abs (h v), bounded u v,
        mul_nonneg (abs_nonneg (h u)) (abs_nonneg (h v))]
  have half : (μ.ex fun u => μ.ex (part u)) ≤ (μ.ex fun u => h u ^ 2) / 2 * δ := by
    rw [← Law.ex_div_const, ← Law.ex_mul_const]
    refine μ.ex_mono fun u => ?_
    rw [Law.ex_const_mul, ← Law.pr_eq]
    exact mul_le_mul_of_nonneg_left (few u) (by positivity)
  have := (μ.abs_ex_le _).trans (μ.ex_mono fun u => (μ.abs_ex_le _).trans (μ.ex_mono (split u)))
  simp only [Law.ex_add] at this
  rw [μ.ex_comm μ fun u v => part v u] at this
  linarith

/-- The indicator of 0, less its mean. -/
def excess (x : F) : ℝ := (if x = 0 then 1 else 0) - 1 / 37

theorem abs_excess_le (x : F) : |excess x| ≤ 1 := by unfold excess; split_ifs <;> rw [abs_le] <;> norm_num

theorem sum_excess (x : F) : ∑ c, excess (x - c) = 0 := by simp [excess, sub_eq_zero (a := x)]

theorem sum_excess_mul (x y : F) : ∑ c, excess (x - c) * excess (y - c) = excess (x - y) := by
  have (c : F) : excess (y - c) = (if y = c then 1 else 0) - 1 / 37 := by simp only [excess, sub_eq_zero]
  simp [this, mul_sub, ← Finset.sum_mul, sum_excess]

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]

theorem pr_mem_subspace (X : Submodule F V) : (unif V).pr (· ∈ X) = 37 ^ finrank F X / 37 ^ finrank F V := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite X
  rw [pr_unif', Nat.card_eq_fintype_card (α := X), Nat.card_eq_fintype_card, card_eq_pow_finrank (K := F) (V := X),
    card_eq_pow_finrank (K := F) (V := V), card_F]
  push_cast
  rfl

theorem pr_mem_subspace_le {X : Submodule F V} {m : ℕ} (h : finrank F X + m ≤ finrank F V) :
    (unif V).pr (· ∈ X) ≤ 1 / 37 ^ m := by
  rw [pr_mem_subspace, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

variable [QuadraticSpace F V]

theorem pr_mem_ortho (X : Submodule F V) : (unif V).pr (· ∈ X.ortho) = 1 / 37 ^ finrank F X := by
  rw [pr_mem_subspace, ← X.finrank_add_finrank_ortho, pow_add]
  field_simp

/-- The product with `v` is uniform along every direction `a` that is not orthogonal to `v`. -/
theorem ex_mul_excess {v a : V} (moves : form v a ≠ 0) {φ : V → ℝ} (fixed : ∀ u (c : F), φ (u + c • a) = φ u) :
    ((unif V).ex fun u => φ u * excess (form v u)) = 0 := by
  have shift (c : F) := ex_unif_comp (law_add_right ((-c / form v a) • a)) fun u => φ u * excess (form v u)
  simp only [fixed, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ moves, ← sub_eq_add_neg] at shift
  have := Finset.sum_congr (s₁ := .univ) rfl fun c _ => shift c
  simpa [← Law.ex_sum, ← Finset.mul_sum, sum_excess, Law.ex_const_mul] using this

/-- In a subspace, about one vector in 37 has a given length. -/
theorem abs_pr_length_sub_le (U : Submodule F V) (c : F) {m : ℕ} (hm : 2 * m ≤ finrank F V) :
    |((unif V).pr fun v => v ∈ U ∧ form v v = c) - (unif V).pr (· ∈ U) / 37| ≤ 1 / 37 ^ m := by
  classical
  let ind (U : Submodule F V) (v : V) : ℝ := if v ∈ U then 1 else 0
  let bias (c : F) := (unif V).ex fun v => ind U v * excess (form v v - c)
  have : ((unif V).pr fun v => v ∈ U ∧ form v v = c) - (unif V).pr (· ∈ U) / 37 = bias c := by
    rw [Law.pr_eq, Law.pr_eq, ← Law.ex_div_const, ← Law.ex_sub]
    exact Law.ex_congr _ fun v => by by_cases h : v ∈ U <;> simp [ind, excess, h, sub_eq_zero]
  -- The lengths of `v + u` and `v` differ by `⟨u, 2 v + u⟩`, which is uniform unless `u` is orthogonal to `U`.
  have shifted (u : V) : ((unif V).ex fun v => ind U v * ind U (v + u) * excess (form (v + u) (v + u) - form v v)) ≤
      ind U.ortho u * (unif V).pr (· ∈ U) := by
    by_cases hu : u ∈ U.ortho
    · rw [show ind U.ortho u = 1 from ite_eq_left hu, one_mul, Law.pr_eq]
      refine Law.ex_mono _ fun v => ?_
      by_cases h : v ∈ U <;> by_cases h' : v + u ∈ U <;> simp [ind, h, h', (abs_le.1 (abs_excess_le _)).2]
    · obtain ⟨a, ha, moves⟩ : ∃ a ∈ U, form ((2 : F) • u) a ≠ 0 := by
        simpa [mem_ortho', NeZero.ne (2 : F)] using hu
      rw [show ind U.ortho u = 0 from ite_eq_right hu, zero_mul, ← ex_unif_comp (law_add_left ((18 : F) • u))]
      refine le_of_eq (Eq.trans (Law.ex_congr _ fun v => ?_) (ex_mul_excess moves
        (φ := fun v => ind U ((18 : F) • u + v) * ind U (u + (18 : F) • u + v))
        fun v c => by simp only [ind, ← add_assoc, U.add_mem_iff_left (U.smul_mem c ha)]))
      rw [add_comm _ u, add_assoc u]
      congr 2
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, form_comm v u]
      linear_combination form u u * (by decide : (37 : F) = 0)
  rw [this]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc bias c ^ 2 ≤ ∑ c, bias c ^ 2 := Finset.single_le_sum (fun c _ => sq_nonneg (bias c)) (Finset.mem_univ c)
    _ = (unif V).ex fun v => (unif V).ex fun v' => ind U v * ind U v' * excess (form v' v' - form v v) := by
      simp only [bias, sq, ← Law.ex_prod_mul, ← Law.ex_sum]
      refine (Law.ex_prod ..).trans (Law.ex_congr _ fun v => Law.ex_congr _ fun v' => ?_)
      rw [← sum_excess_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = (unif V).ex fun u => (unif V).ex fun v => ind U v * ind U (v + u) * excess (form (v + u) (v + u) - form v v) :=
      (Law.ex_congr _ fun v => (ex_unif_comp (law_add_left v) _).symm).trans (Law.ex_comm ..)
    _ ≤ (unif V).pr (· ∈ U.ortho) * (unif V).pr (· ∈ U) := by
      refine (Law.ex_mono _ shifted).trans_eq ?_
      rw [Law.ex_mul_const, ← Law.pr_eq]
    _ = (unif V).pr (· ∈ (⊥ : Submodule F V)) := by
      rw [pr_mem_ortho, pr_mem_subspace, pr_mem_subspace, finrank_bot]
      field_simp
    _ ≤ (1 / 37 ^ m) ^ 2 := (pr_mem_subspace_le (m := m * 2) (by rw [finrank_bot]; omega)).trans_eq (by
      rw [pow_mul, one_div_pow])

/-- Lindsey's lemma: orthogonality is almost independent of any two properties of the two vectors. -/
theorem abs_ex_excess_le (h : V → ℝ) {m : ℕ} (hm : 2 * m < finrank F V) :
    |(unif V).ex fun u => (unif V).ex fun v => h u * h v * excess (form u v)| ≤
      1 / 37 ^ m * (unif V).ex fun u => h u ^ 2 := by
  let C (v v' : V) := (unif V).ex fun u => excess (form v' u) * excess (form v u)
  have parallel (v v' : V) (ne : C v v' ≠ 0) : v ∈ span F {v'} := by
    by_contra outside
    obtain ⟨a, ha, one⟩ := exists_mem_ortho_form_eq_one outside
    exact ne (ex_mul_excess (one ▸ one_ne_zero : form v a ≠ 0) fun u c => by simp [mem_ortho_span_singleton.1 ha])
  have rows := abs_ex_sparse_le (unif V) h (C := C) (near := fun v v' => v' ∈ span F {v}) (δ := 1 / 37 ^ (m * 2))
    (fun v v' => Law.abs_ex_le_const _ fun u => by
      rw [abs_mul]; exact mul_le_one₀ (abs_excess_le _) (abs_nonneg _) (abs_excess_le _))
    (fun v v' ne => ⟨parallel v' v (by simpa only [C, mul_comm] using ne), parallel v v' ne⟩)
    fun v => pr_mem_subspace_le (by
      have : finrank F (span F {v}) ≤ 1 := by simpa using finrank_span_le_card (R := F) {v}
      omega)
  have square : ((unif V).ex fun u => ((unif V).ex fun v => h v * excess (form u v)) ^ 2) =
      (unif V).ex fun v => (unif V).ex fun v' => h v * h v' * C v v' := by
    simp only [sq, ← Law.ex_prod_mul]
    rw [Law.ex_comm, Law.ex_prod]
    simp only [C, ← Law.ex_const_mul]
    exact Law.ex_congr _ fun v => Law.ex_congr _ fun v' => Law.ex_congr _ fun u => by
      rw [form_comm u, form_comm u]; ring
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => sq_nonneg _))
  simp only [mul_assoc, Law.ex_const_mul]
  refine (Law.ex_mul_sq_le ..).trans ((mul_le_mul_of_nonneg_left (square.trans_le (abs_le.1 rows).2)
    (Law.ex_nonneg _ _ fun _ => sq_nonneg _)).trans_eq ?_)
  rw [pow_mul]
  field_simp

end EKEM

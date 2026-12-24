import LubyRackoffSix.Indicators

/-!
# The weight of a family of witnesses

A witness is a collection of steps, each of which holds with probability `1/N`. The weight of a family of witnesses is what
a union bound gives: the sum of `N⁻ᵏ` over its members with `k` steps. A collection that repeats a step is never
independent, so it is left out, and the sum is finite. Weights add over alternatives and multiply over the parts of a
witness.
-/

noncomputable section
namespace LubyRackoffSix
open Finset
open scoped Pointwise

/-- A family of witnesses whose steps have the type `E`. A member of `P + Q` consists of a member of `P` and one of `Q`. -/
abbrev Family (E : Type) := Set (Multiset E)

variable {E α : Type} [Fintype E] {N : ℕ} {P Q : Family E}

/-- The weight of a family. -/
def weight (N : ℕ) (P : Family E) : ℝ := ∑ S : Finset E, 𝟙[S.val ∈ P] * (N : ℝ)⁻¹ ^ S.card

theorem weight_nonneg (N : ℕ) (P : Family E) : 0 ≤ weight N P := by
  unfold weight
  positivity

positivity_lemma weight_nonneg

theorem weight_mono (h : P ⊆ Q) : weight N P ≤ weight N Q :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (ind_mono (h ·)) (by positivity)

theorem weight_union_le {x y : ℝ} (hP : weight N P ≤ x) (hQ : weight N Q ≤ y) : weight N (P ∪ Q) ≤ x + y := by
  refine le_trans ?_ (add_le_add hP hQ)
  simp only [weight, ← sum_add_distrib, ← add_mul]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (ind_or_le _ _) (by positivity)

theorem weight_iUnion_le [Fintype α] (P : α → Family E) : weight N (⋃ x, P x) ≤ ∑ x, weight N (P x) := by
  unfold weight
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  rw [← sum_mul, Set.mem_iUnion]
  refine mul_le_mul_of_nonneg_right (ind_le (sum_ind_nonneg _) fun ⟨x, hx⟩ => ?_) (by positivity)
  exact (ind_pos hx).ge.trans (single_le_sum (f := fun x => 𝟙[S.val ∈ P x]) (fun _ _ => ind_nonneg _) (mem_univ x))

/-- A family that is present only under the condition `c`. -/
theorem weight_provided (c : Prop) (P : Family E) : weight N (⋃ _ : c, P) = 𝟙[c] * weight N P := by
  by_cases h : c <;> simp [h, weight]

theorem weight_no_steps (c : Prop) : weight N {S : Multiset E | c ∧ S = 0} = 𝟙[c] := by
  by_cases h : c <;> simp [h, weight]

theorem weight_single (e : E) : weight N {{e}} = (N : ℝ)⁻¹ := by simp [weight]

theorem weight_add_le (P Q : Family E) : weight N (P + Q) ≤ weight N P * weight N Q := by
  have parts : weight N (P + Q) ≤
      weight N (⋃ (x : Finset E × Finset E) (_ : x.1.val ∈ P ∧ x.2.val ∈ Q), {x.1.val + x.2.val}) := by
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (ind_mono fun mem => ?_) (by positivity)
    obtain ⟨A, hA, B, hB, e⟩ := Set.mem_add.1 mem
    have nodup := Multiset.nodup_add.1 (e ▸ S.nodup)
    exact Set.mem_iUnion₂.2 ⟨(⟨A, nodup.1⟩, ⟨B, nodup.2.1⟩), ⟨hA, hB⟩, e.symm⟩
  have one (T : Multiset E) : weight N {T} ≤ (N : ℝ)⁻¹ ^ T.card :=
    calc _ ≤ ∑ S : Finset E, 𝟙[S.val = T] * (N : ℝ)⁻¹ ^ T.card :=
          sum_le_sum fun S _ => ind_mul_le_ind_mul fun e : S.val = T => e ▸ le_rfl
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) (sum_ind_le_one fun S S' e e' => val_inj.1 (e.trans e'.symm))
  refine parts.trans ((weight_iUnion_le _).trans ?_)
  conv_rhs => rw [weight, weight, sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_le_sum fun x _ => ?_
  rw [weight_provided, mul_mul_mul_comm, ← ind_and, ← pow_add]
  exact ind_mul_le_ind_mul fun _ => by simpa using one (x.1.val + x.2.val)

end LubyRackoffSix

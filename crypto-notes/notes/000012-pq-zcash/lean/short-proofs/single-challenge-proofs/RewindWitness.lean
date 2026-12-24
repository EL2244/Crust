import Mathlib
import OnePassMeasurement
/-! An attacker that meets the hypotheses of message_measure_bound with a positive bound: it copies the oracle's answer
into its message register by one query, and is accepted when the message equals the answer. -/
open Finset
open scoped RealInnerProductSpace
namespace OneRewindBound
abbrev Z := ZMod 32
/-- a cell and a message register -/
abbrev E := EuclideanSpace ℝ (Z × Z)
noncomputable def diag (S : Z × Z → Prop) [DecidablePred S] : E →ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 fun i => if S i then x i else 0
  map_add' x y := by ext i; by_cases h : S i <;> simp [h]
  map_smul' a x := by ext i; by_cases h : S i <;> simp [h]
noncomputable def plus : E →ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 fun i => (∑ c, x (c, i.2)) / 32
  map_add' x y := by ext i; simp [sum_add_distrib, add_div]
  map_smul' a x := by ext i; simp [← mul_sum, mul_div_assoc]
def shift : Z × Z ≃ Z × Z := ⟨fun i => (i.1, i.2 - i.1), fun i => (i.1, i.2 + i.1), fun i => by simp, fun i => by simp⟩
/-- undoing the query -/
noncomputable def undo : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ shift
noncomputable def fin : E := WithLp.toLp 2 fun i => if i.1 = i.2 then (√32)⁻¹ else 0
lemma diag_apply (S) [DecidablePred S] (x : E) (i) : diag S x i = if S i then x i else 0 := rfl
lemma plus_apply (x : E) (i) : plus x i = (∑ c, x (c, i.2)) / 32 := rfl
lemma undo_apply (x : E) (i) : undo x i = x (i.1, i.2 + i.1) := rfl
lemma diag_proj (S) [DecidablePred S] : Proj (diag S) :=
  ⟨fun x y => by simp only [PiLp.inner_apply, diag_apply]; exact sum_congr rfl fun i _ => by split_ifs <;> simp,
    fun x => by ext i; simp only [diag_apply]; split_ifs <;> rfl⟩
lemma plus_proj : Proj plus :=
  ⟨fun x y => by
    simp only [PiLp.inner_apply, plus_apply, Fintype.sum_prod_type_right, RCLike.inner_apply, conj_trivial, ← sum_mul, ← mul_sum]
    exact sum_congr rfl fun i _ => by ring,
  fun x => by ext i; simp [plus_apply]⟩
lemma id_proj : Proj (LinearMap.id : E →ₗ[ℝ] E) := ⟨fun _ _ => rfl, fun _ => rfl⟩
lemma fin_norm : ‖fin‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [fin, apply_ite, Real.sq_sqrt]
theorem block : Block (fun _ => undo) plus .id (diag fun i => i.1 = i.2) fun _ => .id :=
  ⟨plus_proj, id_proj, diag_proj _, fun _ => id_proj, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ x h => by rw [show x = 0 from h]; simp, fun _ => rfl, fun _ => rfl⟩
/-- With b = 1, one query and ε = 1/32, the bound is 1/4. -/
theorem gap : 1 / 4 ≤ acc (fun _ => undo) plus 1 fin - ∑ m : Z, acc (fun _ => undo) plus 1 (diag (·.2 = m) fin) := by
  have f : diag (fun i => i.1 = i.2) fin = fin := by ext i; simp only [diag_apply, fin]; split_ifs <;> rfl
  have := message_measure_bound (ι := Unit) (μ := Z) 1 (fun _ _ => undo) (fun _ => plus) (fun _ => .id) (fun _ => diag fun i => i.1 = i.2)
    (fun _ _ => .id) (fun _ m => diag (·.2 = m)) (fun _ m => diag (·.1 = m)) (fun _ => fin) 1 (1 / 32) 1 (by norm_num) (by norm_num)
    (fun _ => block)
    (fun _ => by ext i; by_cases h : i.2 = 0 <;> simp [ev, plus_apply, undo_apply, fin, h])
    (by simp [fin_norm]) (by simp [ev, fin_norm]) (by simp [f, fin_norm])
    (fun _ x => by
      simp only [EuclideanSpace.norm_sq_eq, diag_apply]; rw [sum_comm]
      exact sum_le_sum fun i _ => by simp [apply_ite])
    (fun _ _ _ => rfl)
    (fun _ m x => by ext i; simp only [diag_apply]; split_ifs <;> simp_all)
    (fun _ m _ x => by ext i; simp only [diag_apply, undo_apply])
    (fun _ m x => by
      simp only [EuclideanSpace.norm_sq_eq, plus_apply, diag_apply, sum_ite_eq', mem_univ, if_true, Fintype.sum_prod_type,
        sum_const, card_univ, ZMod.card, nsmul_eq_mul, Real.norm_eq_abs, sq_abs, div_pow, ← sum_div]
      have := single_le_sum (f := fun c => ∑ j, x (c, j) ^ 2) (fun _ _ => by positivity) (mem_univ m)
      push_cast; linarith)
    (range 2) subset_rfl (fun _ n m h => absurd m h)
  simp only [univ_unique, sum_singleton, f, card_range] at this
  push_cast at this; linarith
end OneRewindBound
#print axioms OneRewindBound.gap

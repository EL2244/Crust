import CollisionMemory.Clusters.Dial
import CollisionMemory.Analysis.GramOrder

/-!
# Other ways to measure a state

Any kernel on the characters gives a notion of squared length for states. Steps that ignore the input preserve all of
them. A query at position `j` preserves those for which the values at `j` are orthogonal to each other.
-/

noncomputable section
namespace CollisionMemory.Short
open Matrix Shared.Quantum Finset ComplexConjugate
open scoped ComplexOrder
variable {X Γ E E' : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Fintype E] [Fintype E']
variable {k k' : (X → Γ) → (X → Γ) → ℂ}

/-- The inner product of the indicators of two inputs, if the characters have the inner products `k`. -/
def weight (k : (X → Γ) → (X → Γ) → ℂ) (g' g : X → Γ) : ℂ :=
  ∑ a', ∑ a, conj (hat (ket g') a') * hat (ket g) a * k a' a

/-- The squared length of a state, if the characters have the inner products `k`. -/
def form (k : (X → Γ) → (X → Γ) → ℂ) (G : (X → Γ) → Ket E) : ℝ :=
  (∑ g', ∑ g, weight k g' g * braket (G g') (G g)).re

theorem hat_eq_sum (v : (X → Γ) → ℂ) (a : X → Γ) : hat v a = ∑ g, v g * hat (ket g) a := by
  refine congrFun (hat_eq (c := fun a => ∑ g, v g * hat (ket g) a) fun x => ?_) a
  simp only [Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, sum_hat_mul]
  simp [ket_apply]

theorem form_eq (k : (X → Γ) → (X → Γ) → ℂ) (G : (X → Γ) → Ket E) :
    form k G = (∑ e, ∑ a', ∑ a, conj (hat (G · e) a') * hat (G · e) a * k a' a).re := by
  refine congrArg Complex.re ?_
  have one (v : (X → Γ) → ℂ) :
      ∑ a', ∑ a, conj (hat v a') * hat v a * k a' a = ∑ g', ∑ g, weight k g' g * (conj (v g') * v g) := by
    simp only [hat_eq_sum v, weight, map_sum, map_mul, Finset.sum_mul_sum]
    simp only [← Fintype.sum_prod_type']
    simp only [Finset.sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  simp only [one, braket_def, Finset.mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem form_mono {C : ℝ} (le : k ≼ fun a' a => C * k' a' a) (G : (X → Γ) → Ket E) : form k G ≤ C * form k' G := by
  rw [form_eq, form_eq, ← Complex.re_ofReal_mul]
  refine (Complex.le_def.1 ?_).1
  simp only [Finset.mul_sum]
  refine sum_le_sum fun e _ => sub_nonneg.1 (le_of_le_of_eq (IsGram.combination_nonneg le id (hat (G · e))) ?_)
  simp only [← sum_sub_distrib, id]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Only the inner products between the states at different inputs matter. -/
theorem form_eq_sum {ι : Type} [Fintype ι] {G : (X → Γ) → Ket E} (part : ι → (X → Γ) → Ket E')
    (h : ∀ g' g, braket (G g') (G g) = ∑ i, braket (part i g') (part i g)) : form k G = ∑ i, form k (part i) := by
  simp only [form, h, Finset.mul_sum]
  rw [← Complex.re_sum]
  exact congrArg Complex.re ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm)

variable [Nonempty Γ]

theorem form_const (one : k highest highest = 1) (ψ : Ket E) : form k (fun _ => ψ) = normSq ψ := by
  have scale (z : ℂ) (a : X → Γ) : hat (fun _ => z) a = hat 1 a * z := by
    rw [hat_eq_sum, hat_eq_sum 1, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by rw [Pi.one_apply]; ring
  rw [form_eq, normSq_eq_re]
  refine congrArg Complex.re (sum_congr rfl fun e _ => ?_)
  simp only [scale, map_mul, ← hat_star, star_one, mul_assoc, ← Finset.mul_sum, sum_hat_one, one, mul_one]
  rfl

/-- A character at position `j` can be moved from one side of the inner product to the other. -/
def InvariantAt (j : X) (k : (X → Γ) → (X → Γ) → ℂ) : Prop :=
  ∀ (y : Γ) a' a, k (Function.update highest j y ⊓ a') a = k a' (Function.update highest j y ⊓ a)

theorem InvariantAt.weight_eq_zero {j : X} (h : InvariantAt j k) {g' g : X → Γ} (ne : g' j ≠ g j) :
    weight k g' g = 0 := by
  have eigen (b g : X → Γ) (F : (X → Γ) → ℂ) :
      ∑ a, hat (ket g) a * F (b ⊓ a) = character b g * ∑ a, hat (ket g) a * F a := by
    have single : hat (character b) = fun a => if a = b then 1 else 0 := hat_eq fun _ => by simp
    have product (a : X → Γ) : hat (character b * ket g) a = character b g * hat (ket g) a := by
      rw [hat_eq_sum, sum_eq_single g (fun x _ ne => by simp [ket_apply, ne]) (by simp)]
      simp [ket_apply]
    simpa only [product, single, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, sum_ite_irrel,
      sum_const_zero, sum_ite_eq', mem_univ, ite_true] using (sum_hat_product (character b) (ket g) F).symm
  have real (a : X → Γ) : conj (hat (ket g') a) = hat (ket g') a := by
    rw [← hat_star, show star (ket g') = ket g' from funext fun x => by by_cases h : x = g' <;> simp [ket_apply, h]]
  have same (y : Γ) : character (Function.update highest j y) g' * weight k g' g =
      character (Function.update highest j y) g * weight k g' g := by
    simp only [weight, real, mul_assoc, ← Finset.mul_sum]
    rw [← eigen, Finset.mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    simp only [h y]
    rw [eigen, mul_left_comm]
  have value (y : Γ) (x : X → Γ) : character (Function.update highest j y) x = if x j ≤ y then 1 else 0 :=
    if_congr ⟨fun h => by simpa using h j, fun h i => by
      rw [Function.update_apply]
      split_ifs with e
      exacts [e ▸ h, le_highest _ _]⟩ rfl rfl
  rcases lt_or_gt_of_ne ne with lt | lt
  · simpa [value, not_le.2 lt] using same (g' j)
  · simpa [value, not_le.2 lt] using (same (g j)).symm

theorem InvariantAt.form_mulVec [DecidableEq E] {j : X} (h : InvariantAt j k) {O : Γ → Op E}
    (unitary : ∀ y, IsUnitary (O y)) (G : (X → Γ) → Ket E) : form k (fun g => O (g j) *ᵥ G g) = form k G := by
  refine congrArg Complex.re (sum_congr rfl fun g' _ => sum_congr rfl fun g _ => ?_)
  by_cases eq : g' j = g j
  · simp only [eq, (unitary _).braket_mulVec]
  · simp only [h.weight_eq_zero eq, zero_mul]

/-- For each position, some kernel that is invariant there lies between `k` and `k'`, up to factors with product `C`. -/
def Sandwich (k k' : (X → Γ) → (X → Γ) → ℂ) (C : ℝ) : Prop :=
  ∀ j, ∃ (middle : (X → Γ) → (X → Γ) → ℂ) (C₁ C₂ : ℝ), InvariantAt j middle ∧ 0 ≤ C₁ ∧ C₁ * C₂ = C ∧
    (k ≼ fun a' a => C₁ * middle a' a) ∧ middle ≼ fun a' a => C₂ * k' a' a

/-- **One query.** The length after it, measured by `k`, is bounded by the length before it, measured by `k'`. -/
theorem Sandwich.form_state_succ {C : ℝ} (h : Sandwich k k' C) (A : Computation X Γ) (t : ℕ) :
    form k (A.state (t + 1)) ≤ C * form k' (A.state t) := by
  have split (φ ψ : Ket A.Memory) : braket φ ψ = ∑ j, braket ((A.query t).P j *ᵥ φ) ((A.query t).P j *ᵥ ψ) := by
    simp only [braket_mulVec_left, mulVec_mulVec, ((A.query t).isProjection _).isHermitian.eq,
      ((A.query t).isProjection _).mul_self]
    rw [← braket_sum_right, Query.sum_mulVec]
  let part (i : (Fin (t + 1) → A.Entry) × X) (g : X → Γ) : Ket A.Memory :=
    (A.query t).P i.2 *ᵥ fun m => A.state t g (m, i.1)
  rw [form_eq_sum (G := A.state t) part,
    form_eq_sum (G := A.state (t + 1)) fun i g => (A.query t).O i.2 (g i.2) *ᵥ part i g, Finset.mul_sum]
  · refine sum_le_sum fun i _ => ?_
    obtain ⟨middle, C₁, C₂, invariant, nonneg, rfl, below, above⟩ := h i.2
    refine (form_mono below _).trans ?_
    rw [invariant.form_mulVec ((A.query t).isUnitary i.2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (form_mono above _) nonneg
  · intro g' g
    rw [braket_def, A.sum_succ, Fintype.sum_prod_type]
    refine sum_congr rfl fun record _ => ?_
    simp only [Computation.state_succ, ← mulVec_mulVec]
    refine ((A.step_isIsometry t).braket_mulVec _ _).trans ((split _ _).trans ?_)
    simp only [part, mulVec_mulVec, Query.P_mul_op]
  · intro g' g
    rw [braket_def, Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
    exact sum_congr rfl fun record _ => split _ _

end CollisionMemory.Short

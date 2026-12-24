import EKEX.Geometry.Frames

/-! # A random walk on self-orthogonal codes

A step in the direction `x` is the reflection in `x`, unless `x` is isotropic. Then it trades the codewords that are not orthogonal
to `x` for `x` itself. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode
variable {p : ℕ} [Modulus p] {I J : Type} [Fintype I] [Fintype J] {U Z W : Code p I} {x y : I → ZMod p} {h : ℕ}
  {ψ : Code p I → ℝ}

def step (x : I → ZMod p) (U : Code p I) : Code p I where
  carrier := {y | ∃ z ∈ U, ∃ α : ZMod p, 2 * (x ⬝ᵥ z) + α * (x ⬝ᵥ x) = 0 ∧ y = z + α • x}
  zero_mem' := ⟨0, U.zero_mem, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z, m, α, e, rfl⟩ ⟨z', m', α', e', rfl⟩
    exact ⟨z + z', add_mem m m', α + α', by rw [dotProduct_add]; linear_combination e + e', by module⟩
  smul_mem' := by
    rintro c _ ⟨z, m, α, e, rfl⟩
    exact ⟨c • z, U.smul_mem c m, c * α, by rw [dotProduct_smul, smul_eq_mul]; linear_combination c * e, by module⟩

theorem step_smul (g : Isom p I) : step (g • x) (g • U) = g • step x U := by
  have le (g : Isom p I) (x : I → ZMod p) (U : Code p I) {y} : y ∈ step x U → g • y ∈ step (g • x) (g • U) := by
    rintro ⟨z, m, α, e, rfl⟩
    exact ⟨g • z, smul_mem_smul.2 m, α, by rwa [dot_smul, dot_smul], by rw [smul_add, smul_scalar]⟩
  refine Submodule.ext fun y => ⟨fun m => mem_smul.2 ?_, fun m => ?_⟩
  · simpa only [inv_smul_smul] using le g⁻¹ _ _ m
  · simpa only [smul_inv_smul] using le g _ _ (mem_smul.1 m)

/-- The direction matters only modulo the code. -/
theorem step_add (o : U ≤ U.dual) (m : y ∈ U) : step (x + y) U = step x U := by
  have le {y} (m : y ∈ U) (x) : step (x + y) U ≤ step x U := by
    rintro _ ⟨z, mz, α, e, rfl⟩
    refine ⟨z + α • y, add_mem mz (U.smul_mem α m), α, ?_, by module⟩
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul, o mz y m, o m y m, dotProduct_comm y x] at e ⊢
    linear_combination e
  exact le_antisymm (le m x) (by simpa using le (neg_mem m) (x + y))

/-- Any combination of a codeword and `x` is in the new code, up to a multiple of a codeword that is not orthogonal to `x`. -/
theorem sup_line_le_step (m : y ∈ U) (ne : x ⬝ᵥ y ≠ 0) : U ⊔ line x ≤ step x U ⊔ line y := fun v hv => by
  obtain ⟨α, mz⟩ := mem_sup_line.1 hv
  have two := two_ne_zero (α := ZMod p)
  refine mem_sup_line.2 ⟨(2 * (x ⬝ᵥ (v - α • x)) + α * (x ⬝ᵥ x)) / (2 * (x ⬝ᵥ y)), _, sub_mem mz (U.smul_mem
    ((2 * (x ⬝ᵥ (v - α • x)) + α * (x ⬝ᵥ x)) / (2 * (x ⬝ᵥ y))) m), α, ?_, by module⟩
  rw [dotProduct_sub x (v - α • x), dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem exists_le_step (x : I → ZMod p) (U : Code p I) : ∃ y, U ≤ step x U ⊔ line y := by
  by_cases orth : ∀ y ∈ U, x ⬝ᵥ y = 0
  · exact ⟨0, le_sup_of_le_left fun z m => ⟨z, m, 0, by simp [orth z m], by simp⟩⟩
  · push Not at orth
    obtain ⟨y, m, ne⟩ := orth
    exact ⟨y, le_sup_left.trans (sup_line_le_step m ne)⟩

theorem orth_step (o : U ≤ U.dual) : step x U ≤ (step x U).dual := by
  rintro _ ⟨z, m, α, e, rfl⟩ _ ⟨z', m', α', e', rfl⟩
  refine mul_left_cancel₀ two_ne_zero ?_
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, o m z' m', dotProduct_comm z' x]
  linear_combination α' * e + α * e'

/-- The neighbour of a self-dual code is self-dual. -/
theorem dual_step (self : Z.dual = Z) : (step x Z).dual = step x Z := by
  have large : Z.dim ≤ (step x Z).dim := by
    by_cases inside : x ∈ Z
    · exact dim_mono fun z m => ⟨z, m, 0, by simp [self.ge m x inside], by simp⟩
    · obtain ⟨y, m, ne⟩ := exists_dot inside
      have := dim_mono (sup_line_le_step (self.le m) ne); have := dim_sup_line inside; have := dim_sup_line_le (step x Z) y
      omega
  have half := dim_add_dim_dual Z
  rw [self] at half
  exact (eq_of_dim_le (orth_step self.ge) (by have := dim_add_dim_dual (step x Z); omega)).symm

/-- A step in a new direction leads further away from `Z`. -/
theorem sup_step (self : Z.dual = Z) (self' : U.dual = U) (new : x ∉ Z ⊔ U) : Z ⊔ step x U = Z ⊔ U ⊔ line x := by
  obtain ⟨y, m, ne⟩ := exists_dot new
  rw [dual_sup, self, self'] at m
  rw [sup_assoc]
  refine le_antisymm (sup_le_sup_left ?_ _)
    (sup_le le_sup_left ((sup_line_le_step m.2 ne).trans (sup_le le_sup_right (le_sup_of_le_left (line_le.2 m.1)))))
  rintro _ ⟨z, mz, α, -, rfl⟩
  exact mem_sup_line.2 ⟨α, by simpa⟩

/-- The mean of `ψ` after a step in a uniform direction. -/
def walk (ψ : Code p I → ℝ) (U : Code p I) : ℝ := (unif (I → ZMod p)).ex fun x => ψ (step x U)

/-- A function with values between 0 and 1. -/
def InUnit {α : Type} (ψ : α → ℝ) : Prop := ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1

theorem InUnit.ex {α : Type} {ψ : α → ℝ} (b : InUnit ψ) (μ : Law α) : 0 ≤ μ.ex ψ ∧ μ.ex ψ ≤ 1 :=
  ⟨μ.const_le_ex fun a => (b a).1, μ.ex_le_const fun a => (b a).2⟩

theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le ha.1 ha.2 hb.1 hb.2

theorem InUnit.walk (b : InUnit ψ) (t : ℕ) : InUnit (walk^[t] ψ) := by
  induction t with
  | zero => exact b
  | succ t ih => rw [Function.iterate_succ_apply']; exact fun U => InUnit.ex (fun _ => ih _) _

theorem walk_smul (g : Isom p I) (ψ : Code p I → ℝ) (t : ℕ) (U : Code p I) :
    walk^[t] ψ (g • U) = walk^[t] (fun V => ψ (g • V)) U := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', walk, walk,
      ← ex_unif_comp (law_bijective (e := fun x : I → ZMod p => g • x) g.bijective)]
    simp only [step_smul, ih]

theorem walk_ex {α : Type} (μ : Law α) (ψ : α → Code p I → ℝ) (t : ℕ) (U : Code p I) :
    walk^[t] (fun V => μ.ex fun a => ψ a V) U = μ.ex fun a => walk^[t] (ψ a) U := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', walk, ih]; exact Law.ex_comm _ _ _

theorem walk_affine (a c : ℝ) (ψ : Code p I → ℝ) (t : ℕ) (U : Code p I) :
    walk^[t] (fun V => a + c * ψ V) U = a + c * walk^[t] ψ U := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', walk, ih, Law.ex_add, Law.ex_const, Law.ex_const_mul]

/-- From a code that the isometries fixing `W` keep, the walk sees only the average of `ψ` over these isometries. -/
theorem walk_average (kept : ∀ g, Fixes W g → g • U = U) (t : ℕ) : walk^[t] (average W ψ) U = walk^[t] ψ U :=
  (walk_ex (fixing W) (fun g V => ψ (g • V)) t U).trans
    ((fixing_congr fun g a => by rw [← walk_smul, kept g a]).trans (Law.ex_const _ (walk^[t] ψ U)))

/-- Up to the isometries that fix `Z`, a self-dual code is determined by its sum with `Z`. -/
theorem eq_of_sup_eq {U' : Code p I} (inv : Invariant Z ψ) (self : Z.dual = Z) (a : U.dual = U) (b : U'.dual = U')
    (same : Z ⊔ U = Z ⊔ U') : ψ U' = ψ U := by
  have half := dim_add_dim_dual U; have half' := dim_add_dim_dual U'
  rw [a] at half; rw [b] at half'
  have below := congrArg dual same
  rw [dual_sup, dual_sup, self, a, b] at below
  obtain ⟨g, fixes, rfl⟩ := witt_code (W := Z) (X := U) (X' := U') ⟨a.ge, rfl⟩ ⟨b.ge, by omega⟩
    (by rw [self, sup_comm, same, sup_comm]) (by rw [inf_comm, below, inf_comm])
  exact inv g fixes U

theorem pr_mem_code (W : Code p I) : (unif (I → ZMod p)).pr (· ∈ W) = p ^ W.dim / p ^ Fintype.card I := by
  classical
  rw [pr_unif', ← num_mem W]
  simp [num]

theorem pr_mem_code_le (small : W.dim + 60 ≤ Fintype.card I) : (unif (I → ZMod p)).pr (· ∈ W) ≤ tiny := by
  rw [pr_mem_code, div_le_iff₀ (pow_pos p_pos _)]; exact p_pow_le_tiny small

/-- Two bounded functions that are close except on a rare event are close on average. -/
theorem ex_abs_sub_le {α : Type} (μ : Law α) {φ ψ : α → ℝ} {bad : α → Prop} {c δ : ℝ} (a : InUnit φ) (b : InUnit ψ)
    (c0 : 0 ≤ c) (rare : μ.pr bad ≤ δ) (near : ∀ x, ¬bad x → |φ x - ψ x| ≤ c) : (μ.ex fun x => |φ x - ψ x|) ≤ c + δ :=
  (μ.ex_le_add_pr c0 (fun x => abs_sub_le_one (a x) (b x)) near).trans (by linarith)

/-! ## The walk is the shadow of a walk on self-dual codes -/

variable {Z : Code p (J ⊕ I)}

theorem ex_step_elim (o : Z ≤ Z.dual) (onto : Projects Z) (φ : Code p (J ⊕ I) → ℝ) :
    ((unif (I → ZMod p)).ex fun x => φ (step (Sum.elim 0 x) Z)) = walk φ Z := by
  rw [walk, ← ex_unif_equiv (Equiv.sumArrowEquivProdArrow J I (ZMod p)).symm, ex_unif_pair]
  refine (Law.ex_const (unif (J → ZMod p)) _).symm.trans (Law.ex_congr _ fun a => ?_)
  obtain ⟨y, m⟩ := onto a
  refine Eq.trans (Law.ex_congr _ fun x => ?_) (ex_unif_comp (law_add_right y) _)
  rw [← step_add o m]
  congr 2
  ext (j | i) <;> simp [Equiv.sumArrowEquivProdArrow]

theorem shortened_step : shortened (step (Sum.elim 0 x) Z) = step x (shortened Z) := by
  refine Submodule.ext fun y => mem_shortened.trans ⟨?_, ?_⟩
  · rintro ⟨z, m, α, e, same⟩
    obtain rfl : z = Sum.elim (0 : J → ZMod p) (y - α • x) := by rw [eq_sub_of_add_eq same.symm]; ext (j | i) <;> simp
    exact ⟨_, mem_shortened.2 m, α, by simpa only [sumElim_dotProduct_sumElim, dotProduct_zero, zero_add] using e, by simp⟩
  · rintro ⟨z, m, α, e, rfl⟩
    exact ⟨_, mem_shortened.1 m, α, by simpa only [sumElim_dotProduct_sumElim, dotProduct_zero, zero_add] using e,
      by ext (j | i) <;> simp⟩

theorem projects_step (onto : Projects Z) (new : x ∉ (shortened Z).dual) : Projects (step (Sum.elim 0 x) Z) := fun a => by
  obtain ⟨y, m, ne⟩ := exists_dot new
  rw [dual_dual, mem_shortened] at m
  obtain ⟨z, mz⟩ := onto a
  obtain ⟨c, mc⟩ := mem_sup_line.1 (sup_line_le_step (x := Sum.elim 0 x) m
    (by simpa only [sumElim_dotProduct_sumElim, dotProduct_zero, zero_add] using ne) (Submodule.mem_sup_left mz))
  refine ⟨z - c • y, ?_⟩
  convert mc using 1
  ext (j | i) <;> simp

theorem pr_dual_shortened (self : Z.dual = Z) (onto : Projects Z) (long : Fintype.card J + 120 ≤ Fintype.card I) :
    (unif (I → ZMod p)).pr (· ∈ (shortened Z).dual) ≤ tiny := by
  have half := dim_add_dim_dual Z
  have size : (shortened Z).dim + _ = _ := onto.dim_minor self.ge ⊥
  rw [self, Fintype.card_sum] at half
  exact pr_mem_code_le (by have := dim_add_dim_dual (shortened Z); omega)

theorem walk_shortened (b : InUnit ψ) (long : Fintype.card J + 120 ≤ Fintype.card I) (t : ℕ) (self : Z.dual = Z)
    (onto : Projects Z) : |walk^[t] ψ (shortened Z) - walk^[t] (fun Z => ψ (shortened Z)) Z| ≤ t * tiny := by
  induction t generalizing Z with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ex_step_elim self.ge onto, walk, ← Law.ex_sub,
      Nat.cast_succ, add_one_mul]
    refine (Law.abs_ex_le _ _).trans (ex_abs_sub_le _ (fun _ => b.walk t _) (fun _ => InUnit.walk (fun _ => b _) t _)
      (mul_nonneg t.cast_nonneg tiny_pos.le) (pr_dual_shortened self onto long) fun x new => ?_)
    rw [← shortened_step]
    exact ih (dual_step self) (projects_step onto new)

theorem dual_eq_self {Z : Code p I} (s : SelfOrthogonal h Z) (half : 2 * h = Fintype.card I) : Z.dual = Z :=
  (eq_of_dim_le s.1 (by have := dim_add_dim_dual Z; have := s.2; omega)).symm

/-- Every self-orthogonal code is the shortening of a self-dual one. -/
theorem exists_selfDual {I : Type} [Coordinates I] {U : Code p I} {e : ℕ} (s : SelfOrthogonal h U) (large : 65 ≤ h)
    (size : 2 * h + e = Fintype.card I) : ∃ Z : Code p (Fin e ⊕ I), Z.dual = Z ∧ Projects Z ∧ shortened Z = U := by
  obtain ⟨b, frame⟩ := exists_frame s size.le large
  exact ⟨lengthen U b, dual_eq_self (frame.lengthen s.2) (by simp; omega), projects_lengthen U b, shortened_lengthen U b⟩

end EKEX.Masks

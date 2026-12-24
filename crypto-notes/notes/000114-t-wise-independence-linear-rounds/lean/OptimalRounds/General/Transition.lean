import AESIndependence.Rounds.Mixes
import OptimalRounds.General.Closeness

/-!
# The transition operator

The distribution of `t` states is a vector in `TupleSpace V t`. A public permutation `R` rearranges its entries, and a
uniform key applies the orthogonal projection `P` that averages over the translations. So `r` rounds act as
`(P R P) ^ r`, which is `cipherOp t R r`, the paper's `𝓔_r`.
-/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence
open scoped RealInnerProductSpace

variable {V : Type} [Fintype V] {t : ℕ} {f g : TupleSpace V t}

/-! ## Distributions and biases -/

/-- The space `𝓗₀` of biases. -/
def biases (V : Type) [Fintype V] (t : ℕ) : Submodule ℝ (TupleSpace V t) where
  carrier := {f | IsBias fun x => f x}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' {f g} hf hg := ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx], by simp [sum_add_distrib, hf.2, hg.2]⟩
  smul_mem' c f hf := ⟨fun x hx => by simp [hf.1 x hx], by simp [← mul_sum, hf.2]⟩

open Classical in
/-- The distribution that is concentrated on the tuple `x`. -/
def pointMass (x : Fin t → V) : TupleSpace V t := EuclideanSpace.single x 1

open Classical in
/-- The uniform distribution on the tuples of distinct points. -/
def uniformTuple (V : Type) [Fintype V] (t : ℕ) : TupleSpace V t := .toLp 2 fun x => if Injective x then p₀ V t else 0

omit [Fintype V] in
theorem pointMass_apply [DecidableEq V] (x y : Fin t → V) : pointMass x y = if y = x then 1 else 0 := by
  simp [pointMass]

theorem uniformTuple_apply (x : Fin t → V) [Decidable (Injective x)] :
    uniformTuple V t x = if Injective x then p₀ V t else 0 := by
  simp [uniformTuple]

theorem inner_pointMass (x : Fin t → V) (f : TupleSpace V t) : ⟪pointMass x, f⟫ = f x := by
  simp [pointMass, EuclideanSpace.inner_single_left]

theorem sum_pointMass (x : Fin t → V) : ∑ y, pointMass x y = 1 := by classical simp [pointMass_apply]

theorem norm_pointMass (x : Fin t → V) : ‖pointMass x‖ = 1 := by simp [pointMass]

theorem sum_uniformTuple (ht : t ≤ Fintype.card V) : ∑ x, uniformTuple V t x = 1 := by
  classical simp only [uniformTuple_apply, ← sum_filter, sum_const, nsmul_eq_mul, card_injective_mul_p₀ ht]

theorem inner_uniformTuple (distinct : ∀ x, ¬Injective x → f x = 0) : ⟪f, uniformTuple V t⟫ = (∑ x, f x) * p₀ V t := by
  classical
  rw [inner_eq_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Injective x <;> simp [uniformTuple_apply, hx, distinct]

/-- The bias of `f`: what is left when the uniform function of the same total mass is taken away. -/
def bias (f : TupleSpace V t) : TupleSpace V t := f - (∑ x, f x) • uniformTuple V t

theorem bias_mem (ht : t ≤ Fintype.card V) (distinct : ∀ x, ¬Injective x → f x = 0) : bias f ∈ biases V t := by
  classical
  exact ⟨fun x hx => by simp [bias, uniformTuple_apply, hx, distinct],
    by simp [bias, sum_sub_distrib, ← mul_sum, sum_uniformTuple ht]⟩

/-- For a distribution, `|f|² = p₀ + |bias|²`. -/
theorem sq_norm_eq_add_bias (ht : t ≤ Fintype.card V) (distinct : ∀ x, ¬Injective x → f x = 0) :
    ‖f‖ ^ 2 = (∑ x, f x) ^ 2 * p₀ V t + ‖bias f‖ ^ 2 := by
  classical
  have uniform : ‖uniformTuple V t‖ ^ 2 = p₀ V t := by
    rw [← real_inner_self_eq_norm_sq, inner_uniformTuple fun x hx => by simp [uniformTuple_apply, hx],
      sum_uniformTuple ht, one_mul]
  rw [bias, norm_sub_sq_real, real_inner_smul_right, sq_norm_smul, inner_uniformTuple distinct, uniform]
  ring

theorem norm_bias_le (ht : t ≤ Fintype.card V) (distinct : ∀ x, ¬Injective x → f x = 0) : ‖bias f‖ ≤ ‖f‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) ?_
  rw [sq_norm_eq_add_bias ht distinct]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) p₀_nonneg)

/-! ## Permutations and averages keep the biases -/

theorem sum_tuples (π : Perm V) (f : TupleSpace V t) : ∑ x, tuples V t π f x = ∑ x, f x :=
  Equiv.sum_comp (MulAction.toPerm π⁻¹) fun x => f x

theorem tuples_mem_biases (π : Perm V) (hf : f ∈ biases V t) : tuples V t π f ∈ biases V t :=
  ⟨fun _ hx => hf.1 _ fun h => hx (Injective.of_comp (f := ⇑π⁻¹) h), (sum_tuples π f).trans hf.2⟩

theorem avg_mem_biases (X : Subgroup (Perm V)) (hf : f ∈ biases V t) : (tuples V t).avg X f ∈ biases V t := by
  let _ := Fintype.ofFinite X
  rw [OrthRep.avg_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => tuples_mem_biases _ hf)

/-! ## Rounds with independent keys -/

variable [AddCommGroup V]

/-- `P`, the effect of adding a uniform key. -/
abbrev keyAverage (V : Type) [Fintype V] [AddCommGroup V] (t : ℕ) : TupleSpace V t →ₗ[ℝ] TupleSpace V t :=
  (tuples V t).avg (translations V)

theorem keyAverage_apply (f : TupleSpace V t) (y : Fin t → V) :
    keyAverage V t f y = (unif V).ex fun u => tuples V t (addKey u) f y := by
  rw [(tuples V t).avg_eq_mean addKey addKey_mem, ex_unif, div_eq_inv_mul]
  · simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  · rintro _ ⟨u, rfl⟩
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v => by simp [addKey_add, OrthRep.mul_apply]

/-- The transition operator of `r` rounds `R`, with a uniform key before, between and after them. -/
def cipherOp (t : ℕ) (R : Perm V) : ℕ → TupleSpace V t →ₗ[ℝ] TupleSpace V t
  | 0 => keyAverage V t
  | r + 1 => keyAverage V t ∘ₗ tuples V t R ∘ₗ cipherOp t R r

variable (R : Perm V) (r : ℕ)

theorem cipherOp_zero : cipherOp t R 0 = keyAverage V t := rfl

theorem cipherOp_succ (f : TupleSpace V t) :
    cipherOp t R (r + 1) f = keyAverage V t (tuples V t R (cipherOp t R r f)) := rfl

theorem keyAverage_cipherOp (f : TupleSpace V t) : keyAverage V t (cipherOp t R r f) = cipherOp t R r f := by
  cases r <;> exact OrthRep.avg_idem _ _ _

/-- Two uniform keys in a row are one, so the operators multiply. -/
theorem cipherOp_add (r' : ℕ) (f : TupleSpace V t) : cipherOp t R (r + r') f = cipherOp t R r' (cipherOp t R r f) := by
  induction r' with
  | zero => exact (keyAverage_cipherOp R r f).symm
  | succ r' ih => rw [← add_assoc, cipherOp_succ, ih, cipherOp_succ]

theorem cipherOp_keyAverage (f : TupleSpace V t) : cipherOp t R r (keyAverage V t f) = cipherOp t R r f := by
  rw [← cipherOp_zero R, ← cipherOp_add, zero_add]

theorem norm_cipherOp_le (f : TupleSpace V t) : ‖cipherOp t R r f‖ ≤ ‖f‖ := by
  induction r with
  | zero => exact ((tuples V t).isProjection (translations V)).norm_le f
  | succ r ih =>
    rw [cipherOp_succ]
    refine (((tuples V t).isProjection (translations V)).norm_le _).trans ?_
    rwa [OrthRep.norm_map]

theorem norm_cipherOp_anti {r r' : ℕ} (h : r ≤ r') (f : TupleSpace V t) : ‖cipherOp t R r' f‖ ≤ ‖cipherOp t R r f‖ := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cipherOp_add]
  exact norm_cipherOp_le _ _ _

/-- The adjoint is the transition operator of the inverse cipher. -/
theorem inner_cipherOp (f g : TupleSpace V t) : ⟪cipherOp t R r f, g⟫ = ⟪f, cipherOp t R⁻¹ r g⟫ := by
  induction r generalizing g with
  | zero => exact (OrthRep.isProjection _ _).isSymmetric f g
  | succ r ih =>
    rw [cipherOp_succ, (OrthRep.isProjection _ _).isSymmetric, OrthRep.inner_map_left, ih, add_comm, cipherOp_add,
      cipherOp_succ _ 0, cipherOp_keyAverage, cipherOp_zero]

theorem cipherOp_mem_biases (hf : f ∈ biases V t) : cipherOp t R r f ∈ biases V t := by
  induction r with
  | zero => exact avg_mem_biases _ hf
  | succ r ih => exact avg_mem_biases _ (tuples_mem_biases _ ih)

/-- The operator is the mean, over all keys, of the action of the cipher. -/
theorem cipherOp_apply (f : TupleSpace V t) (y : Fin t → V) :
    cipherOp t R r f y =
      (unif (Fin (r + 1) → V)).ex fun keys => tuples V t (keyAlternating (fun _ => R) r keys) f y := by
  induction r generalizing y with
  | zero =>
    rw [cipherOp_zero, keyAverage_apply, unif_fun]
    exact (Law.ex_pi_apply (fun _ : Fin 1 => unif V) 0 fun u => tuples V t (addKey u) f y).symm
  | succ r ih =>
    rw [cipherOp_succ, keyAverage_apply, unif_fun, Law.iid, Law.pi_finSnoc, Law.ex_bind, ← Law.iid, ← unif_fun]
    simp only [tuples_apply, ih, Law.ex_map, keyAlternating, Fin.snoc_last, Fin.init_snoc]
    exact Law.ex_comm _ _ _

/-- The cipher with `r` rounds `R` and independent uniform keys. -/
abbrev iterated (R : Perm V) (r : ℕ) : Law (V → V) := withRandomKeys (fun _ => R) r

theorem transition_iterated (f : TupleSpace V t) (y : Fin t → V) :
    transition (iterated R r) (fun x => f x) y = cipherOp t R r f y := by
  classical
  simp only [transition, sends, withRandomKeys, Law.pr_eq, ex_law, ← Law.ex_const_mul]
  rw [← Law.ex_sum, cipherOp_apply]
  refine Law.ex_congr _ fun keys => ?_
  generalize keyAlternating (fun _ => R) r keys = e
  have unique (x : Fin t → V) : (∀ i, e (x i) = y i) ↔ x = fun i => e⁻¹ (y i) := by
    simp [funext_iff, Equiv.eq_symm_apply]
  simp [unique, tuples_apply]

theorem sends_iterated (x y : Fin t → V) : sends (iterated R r) x y = cipherOp t R r (pointMass x) y := by
  classical simp [← transition_iterated, transition, pointMass_apply]

theorem cipherOp_mono (h : ∀ x, f x ≤ g x) (y : Fin t → V) : cipherOp t R r f y ≤ cipherOp t R r g y := by
  rw [cipherOp_apply, cipherOp_apply]
  exact Law.ex_mono _ fun _ => h _

theorem sum_cipherOp (f : TupleSpace V t) : ∑ y, cipherOp t R r f y = ∑ x, f x := by
  simp only [← transition_iterated, transition]
  rw [sum_comm]
  simp only [← mul_sum, sum_sends, mul_one]

theorem cipherOp_distinct (distinct : ∀ x, ¬Injective x → f x = 0) (y : Fin t → V) (hy : ¬Injective y) :
    cipherOp t R r f y = 0 := by
  rw [cipherOp_apply]
  exact (Law.ex_congr _ fun keys => distinct _ fun h =>
    hy (Injective.of_comp (f := ⇑(keyAlternating (fun _ => R) r keys)⁻¹) h)).trans (Law.ex_const _ 0)

theorem cipherOp_uniformTuple : cipherOp t R r (uniformTuple V t) = uniformTuple V t := by
  classical
  ext y
  have invariant (e : Perm V) : tuples V t e (uniformTuple V t) y = uniformTuple V t y := by
    rw [tuples_apply, uniformTuple_apply, uniformTuple_apply]
    exact if_congr (e⁻¹.injective.of_comp_iff y) rfl rfl
  simp only [cipherOp_apply, invariant, Law.ex_const]

theorem cipherOp_bias (f : TupleSpace V t) : cipherOp t R r (bias f) = bias (cipherOp t R r f) := by
  rw [bias, map_sub, map_smul, cipherOp_uniformTuple, bias, sum_cipherOp]

theorem shrinksBias_iterated_iff {c : ℝ} :
    ShrinksBias (iterated R r) t c ↔ ∀ f ∈ biases V t, ‖cipherOp t R r f‖ ≤ c * ‖f‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, ← transition_iterated]
  exact ⟨fun h f => h _, fun h f => h (.toLp 2 f)⟩

end OptimalRounds

import ReversibleCircuits.Main
import Shared.Probability.MarkovChain
/-!
# Tests of the definitions

The definitions give the expected answers for a uniform permutation, for doing nothing and for affine gates, and the gap has the properties that
the introduction takes for granted. It also gives the Poincaré inequality by which the shared library defines a spectral gap.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n t : ℕ}

/-- The transition operator takes the distribution of a tuple to its distribution after a step. -/
theorem transition_mulVec_mass (μ : RandomPerm n) (start : Law (Tuple n t)) :
    transition μ t *ᵥ start.mass = (start.bind fun x => μ.map fun π => π ∘ x).mass := funext fun y => by
  rw [Law.mass_bind, Law.ex_eq_sum_mass]
  exact dotProduct_comm ..

/-- A uniform permutation has gap 1, ... -/
theorem spectralGap_unif (n t : ℕ) : spectralGap (unif (Perm (Str n))) t = 1 :=
  sub_eq_self.2 (((biasNorm_le_iff le_rfl).2 fun f hf => by simp [hf.transition_unif]).antisymm (biasNorm_nonneg ..))

/-- ... and doing nothing has gap 0. -/
theorem spectralGap_pure (h : InRange n t) : spectralGap (.pure 1 : RandomPerm n) t = 0 := by
  obtain ⟨f, hf, nonzero, -⟩ := hasSlowBias_allToAll h.three_lt.le h.pos h.le_card
  exact (hf.spectralGap_le nonzero (funext fun x => by simp [transition_mulVec])).antisymm (spectralGap_nonneg ..)

/-- A uniform permutation is pointwise close with no error at all, ... -/
theorem pointwiseClose_unif (n t : ℕ) : PointwiseClose (unif (Perm (Str n))) t 0 := fun _ _ _ _ => by simp

/-- ... and doing nothing is not close with any error below 1. -/
theorem not_pointwiseClose_pure (h : InRange n t) {ε : ℝ} (nonneg : 0 ≤ ε) (small : ε < 1) :
    ¬PointwiseClose (.pure 1 : RandomPerm n) t ε := fun close =>
  small.not_ge (by simpa using (hasSlowBias_allToAll h.three_lt.le h.pos h.le_card).pow_le (r := 0) close nonneg)

/-- Affine gates alone have no gap for four strings, because they preserve whether the strings sum to zero. -/
theorem spectralGap_affine (hn : 3 ≤ n) : spectralGap (mostlyAffine n 0) 4 = 0 := by
  classical
  have := nonempty_triple hn
  let g (x : Tuple n 4) : ℝ := if Injective x ∧ ∑ j, x j = 0 then 1 else 0
  have keeps (w : Triple n) (π) (hπ : π ∈ gatesAt affineGates w) (x : Tuple n 4) (zero : ∑ j, x j = 0) : ∑ j, (π • x) j = 0 := by
    obtain ⟨σ, hσ, rfl⟩ := hπ
    obtain ⟨A, b, hA⟩ := isAffine_iff.1 (show IsAffine σ from hσ)
    funext u
    rw [Finset.sum_apply]
    change ∑ j, gate w σ (x j) u = 0
    by_cases hu : u ∈ wires w
    · obtain ⟨k, rfl⟩ := mem_wires.1 hu
      have inside : ∑ j, x j ∘ w = 0 := funext fun k => by simpa using congrFun zero (w k)
      have four : ∑ _ : Fin 4, b k = 0 := by generalize b k = c; revert c; decide
      simp only [gate_apply_wire, hA, Pi.add_apply, sum_add_distrib, four, add_zero, ← Finset.sum_apply, ← map_sum, inside,
        map_zero, Pi.zero_apply]
    · simpa [gate_apply_of_notMem hu] using congrFun zero u
  have fixed (w : Triple n) : gatesAt affineGates w ≤ symmetries g := fun π hπ => mem_symmetries.2 fun x =>
    if_congr (and_congr (injective_smul_iff π x)
      ⟨fun h => by simpa using keeps w π⁻¹ (inv_mem hπ) _ h, keeps w π hπ x⟩) rfl rfl
  have bias : IsBias (g - average ⊤ 4 *ᵥ g) := by
    refine ⟨fun x hx => by simp [g, average_mulVec, injective_smul_iff, hx], ?_⟩
    simp only [Pi.sub_apply, sum_sub_distrib, average_mulVec, ← Law.ex_sum, sum_smul_tuple _ g, Law.ex_const, sub_self]
  refine (bias.spectralGap_le (fun zero => ?_) (funext fun x => ?_)).antisymm (spectralGap_nonneg ..)
  · -- Some four distinct strings sum to zero, and some do not.
    obtain ⟨w⟩ := this
    let E : Str 3 →+ Str n := ExtendByZero.hom _ w
    have injective : Injective E := fun a b e =>
      (extend_comp w.injective a 0).symm.trans ((congrArg (· ∘ w) e).trans (extend_comp w.injective b 0))
    let plane : Tuple 3 4 := ![0, ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]
    let frame : Tuple 3 4 := ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    have distinct : Injective plane ∧ Injective frame ∧ ∑ j, plane j = 0 ∧ ∑ j, frame j ≠ 0 := by decide
    obtain ⟨π, takes⟩ := Perm.exists_extending_pair _ _ (injective.comp distinct.1) (injective.comp distinct.2.1)
    have same := mem_symmetries.1 (average_eq_self_iff.1 (sub_eq_zero.1 zero).symm (Subgroup.mem_top π)) (E ∘ plane)
    rw [(funext takes : π • (E ∘ plane) = E ∘ frame)] at same
    simp [g, ← map_sum, map_eq_zero_iff E injective, distinct, injective.comp distinct.1] at same
  · rw [mostlyAffine_eq, transition_groupWalk, coin_zero, Law.ex_prod, Law.ex_pure, sub_zero, one_smul]
    refine (Law.ex_congr _ fun w => ?_).trans (Law.ex_const ..)
    rw [ite_eq_right Bool.false_ne_true, mulVec_sub, average_eq_self_iff.2 (fixed w),
      average_eq_self_iff.2 (le_top.trans (le_symmetries_average ⊤ g))]

/-- The transition operator of a controlled flip is symmetric, so its eigenvalues are real. -/
theorem isSymm_neighbourFlip (n t : ℕ) : (transition (neighbourFlip n) t).IsSymm := .ext fun x y => by
  simp only [transition_apply, neighbourFlip, pr_law]
  exact Law.pr_congr _ fun c => by rw [← flipAt_inv, inv_smul_eq_iff, eq_comm, flipAt_inv]

/-- A flip changes the wire `u` just if its neighbours hold the given values. -/
theorem flipAt_apply (u : Fin (n + 3)) (p : ZMod 2 × ZMod 2) (x : Str (n + 3)) :
    flipAt u p x = if (x (u - 1), x (u + 1)) = p then x + Pi.single u 1 else x := by
  refine (gate_controlledFlip ..).trans ?_
  change x + Pi.single u (if (x (u - 1), x (u + 1)) = p then 1 else 0) = _
  split_ifs <;> simp

/-- Each kind of random gate is a `groupWalk` (see `Gates`), so its transition operator is positive semidefinite, ... -/
theorem posSemidef_groupWalk {ι : Type} (ν : Law ι) (X : ι → Subgroup (Perm (Str n))) (t : ℕ) :
    (transition (groupWalk ν X) t).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (Matrix.ext fun y x => ?_) fun f => ?_
  · simp only [conjTranspose_apply, star_trivial, transition_apply, groupWalk, Law.pr_bind]
    exact ν.ex_congr fun i => (isStarProjection_average (X i) t).isHermitian.apply y x
  · rw [star_trivial, dotProduct_groupWalk]
    exact ν.ex_nonneg _ fun i => dotProduct_self_star_nonneg _

/-- ... and **formula (2.1)** holds: its gap is the least share of a bias that a random group removes on average. -/
theorem le_spectralGap_iff {ι : Type} (ν : Law ι) (X : ι → Subgroup (Perm (Str n))) {γ : ℝ} (le_one : γ ≤ 1) :
    γ ≤ spectralGap (groupWalk ν X) t ↔ ∀ f : Tuple n t → ℝ, IsBias f → γ * l2Norm f ^ 2 ≤ ν.ex fun i => loss (X i) f ^ 2 := by
  refine ⟨fun gap f hf => ?_, le_spectralGap le_one⟩
  have total := ν.ex_congr fun i => (isStarProjection_average (X i) t).l2Norm_sq_add_l2Norm_sq f
  simp only [Law.ex_add, Law.ex_const, ← loss_eq] at total
  have kept : f ⬝ᵥ transition (groupWalk ν X) t *ᵥ f ≤ l2Norm f * ((1 - γ) * l2Norm f) := by
    grw [dotProduct_le_l2Norm_mul, hf.l2Norm_step_le, le_sub_comm.1 gap]
  simp only [dotProduct_groupWalk, dotProduct_self_eq_l2Norm_sq] at kept
  linarith

/-- On four wires or more, the circuits compute exactly the even permutations. -/
theorem closure_gates (hn : 4 ≤ n) : .closure {π | ∃ w σ, π = gate w σ} = alternatingGroup (Str n) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨w, σ, rfl⟩
    exact actingOn_le_alternatingGroup hn w (gatesAt_le_actingOn ⊤ w ⟨σ, trivial, rfl⟩)
  have can (w : Triple n) (g : ZMod 2 → ZMod 2 → ZMod 2) :
      CanAdd (.closure {π | ∃ w σ, π = gate w σ}) (w 0) fun x => g (x (w 1)) (x (w 2)) :=
    ⟨_, Subgroup.subset_closure ⟨w, _, rfl⟩, gate_controlledFlip w g⟩
  have can' {u v : Fin n} (ne : v ≠ u) (g : ZMod 2 → ZMod 2) : CanAdd (.closure {π | ∃ w σ, π = gate w σ}) u fun x => g (x v) := by
    obtain ⟨l, -, hl⟩ := exists_wire_outside (S := univ) [u, v] (by simp; omega)
    exact can (triple (l := l) ne.symm (by grind) (by grind)) fun a _ => g a
  refine HasToffoliGates.alternatingGroup_le ⟨⟨fun u => ?_, fun u v ne => can' ne id⟩, fun w => can w (· * ·)⟩ hn
  obtain ⟨v, -, hv⟩ := exists_wire_outside (S := univ) [u] (by simp; omega)
  exact can' (v := v) (by simpa using hv) fun _ => 1

/-- As `t` grows, the gap can only get smaller: a bias of `t` strings is a bias of `t + 1` strings that ignores one of them. -/
theorem spectralGap_succ_le (μ : RandomPerm n) (ht : t < 2 ^ n) : spectralGap μ (t + 1) ≤ spectralGap μ t := by
  classical
  let lift (f : Tuple n t → ℝ) (x : Tuple n (t + 1)) : ℝ := if Injective x then f (Fin.tail x) else 0
  have total {f : Tuple n t → ℝ} (supported : ∀ x, ¬Injective x → f x = 0) : ∑ x, lift f x = (2 ^ n - t : ℕ) * ∑ y, f y := by
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type_right, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    change ∑ a, (if Injective (Fin.cons a y : Tuple n (t + 1)) then f y else 0) = _
    by_cases hy : Injective y
    · have fresh (a) : Injective (Fin.cons a y : Tuple n (t + 1)) ↔ a ∈ (univ.image y)ᶜ := by simp [Fin.cons_injective_iff, hy]
      simp only [fresh, sum_ite_mem, univ_inter, sum_const, card_compl, card_image_of_injective _ hy, card_str, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    · simp [supported y hy]
  have length {f} (hf : IsBias f) : l2Norm (lift f) = √(2 ^ n - t : ℕ) * l2Norm f := by
    rw [l2Norm_real, l2Norm_real, ← Real.sqrt_mul (Nat.cast_nonneg _), ← total fun x hx => by simp [hf.supported x hx]]
    simp [lift]
  have commutes (f) : transition μ (t + 1) *ᵥ lift f = lift (transition μ t *ᵥ f) := funext fun x => by
    simp only [lift, transition_mulVec, injective_smul_iff]
    split_ifs
    exacts [rfl, μ.ex_const 0]
  refine sub_le_sub_left ((biasNorm_le_iff (biasNorm_nonneg ..)).2 fun f hf => ?_) 1
  have bias : IsBias (lift f) := ⟨fun x hx => ite_eq_right hx, by rw [total hf.supported, hf.sum_eq_zero, mul_zero]⟩
  have := bias.l2Norm_step_le μ
  rw [commutes, length hf, length (hf.step μ), mul_left_comm] at this
  exact le_of_mul_le_mul_left this (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega)))

/-- The walk on tuples of distinct strings satisfies the Poincaré inequality with our gap. -/
theorem hasSpectralGap (μ : RandomPerm n) [Nonempty (Fin t ↪ Str n)] :
    (unif (Fin t ↪ Str n)).HasSpectralGap (fun x => μ.map (· • x)) (spectralGap μ t) := fun F => by
  let U := unif (Fin t ↪ Str n)
  -- The bias `f` is `F` minus its mean, extended by zero.
  let f : Tuple n t → ℝ := extend (fun x : Fin t ↪ Str n => x) (fun x => F x - U.ex F) 0
  have value (x : Fin t ↪ Str n) : f x = F x - U.ex F := DFunLike.coe_injective.extend_apply ..
  have supported (x : Tuple n t) (hx : ¬Injective x) : f x = 0 := extend_apply' _ _ _ fun ⟨y, e⟩ => hx (e ▸ y.injective)
  have mean (g : Tuple n t → ℝ) : ∑ x, f x * g x = Fintype.card (Fin t ↪ Str n) * U.ex fun x => f x * g x :=
    (Fintype.sum_of_injective _ DFunLike.coe_injective _ _
      (fun x hx => by rw [supported x fun h => hx ⟨⟨x, h⟩, rfl⟩, zero_mul]) fun _ => rfl).symm.trans (sum_eq_card_mul_ex_unif _)
  have bias : IsBias f := ⟨supported, by simpa [value, Law.ex_sub] using mean 1⟩
  have variance : U.variance F = U.ex fun x => f x * f x := by simp only [Law.variance, value, sq]
  have dirichlet : U.dirichlet (fun x => μ.map (· • x)) F = U.variance F - U.ex fun x => f x * μ.ex fun π => f (π • ⇑x) := by
    have centred := (Law.isStationary_unif (α := Fin t ↪ Str n) μ MulAction.bijective).dirichlet_eq fun x => f x
    simp only [variance, ← sq]
    exact Eq.trans (by simp only [Law.dirichlet, value, sub_sub_sub_cancel_right, U]) centred
  have form : ∑ x, f x * μ.ex (fun π => f (π • x)) ≤ biasNorm μ t * ∑ x, f x * f x :=
    calc _ = (transition μ t *ᵥ f) ⬝ᵥ f := by
          simp only [dotProduct, transition_mulVec, ← Law.ex_const_mul, ← Law.ex_mul_const, ← Law.ex_sum]
          exact μ.ex_congr fun π => by simpa using sum_smul_tuple π fun x => f (π⁻¹ • x) * f x
      _ ≤ biasNorm μ t * l2Norm f * l2Norm f := (dotProduct_le_l2Norm_mul ..).trans (by gcongr; exact bias.l2Norm_step_le μ)
      _ = _ := by rw [mul_assoc, ← sq, ← dotProduct_self_eq_l2Norm_sq, dotProduct]
  rw [mean, mean, mul_left_comm, ← variance] at form
  rw [dirichlet, spectralGap]
  linarith [le_of_mul_le_mul_left form (Nat.cast_pos.2 Fintype.card_pos)]

end ReversibleCircuits

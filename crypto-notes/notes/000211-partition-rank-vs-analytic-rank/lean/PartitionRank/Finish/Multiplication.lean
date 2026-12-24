import PartitionRank.Finish.Repeat

/-!
# A constant exponential in `k` (Proposition 7.3)

Going up to an extension field costs only the number `μ` of multiplications in the small field that it takes to multiply
`d` elements of the large one. Interpolation, used recursively, makes this number exponential in `d`.
-/

namespace PartitionRank

open Function Finset Module

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']
  {ι κ : Type} [Fintype ι] [Fintype κ] {μ : ℕ}

variable (K L ι μ) in
/-- **Equation (7.1).** A product of elements of `L`, one for each `i : ι`, is a sum of at most `μ` terms. -/
def Multiplies : Prop :=
  ∃ (J : Type) (_ : Fintype J) (γ : J → L) (l : J → ι → L →ₗ[K] K), Fintype.card J ≤ μ ∧
    ∀ z : ι → L, ∏ i, z i = ∑ j, (∏ i, l j i (z i)) • γ j

namespace Multiplies

theorem mono {μ' : ℕ} (h : Multiplies K L ι μ) (le : μ ≤ μ') : Multiplies K L ι μ' :=
  let ⟨J, fin, γ, l, few, eq⟩ := h
  ⟨J, fin, γ, l, few.trans le, eq⟩

/-! ## Three bounds -/

variable (K L ι) in
/-- Expanding each factor in a basis. -/
theorem of_basis [Module.Finite K L] : Multiplies K L ι (finrank K L ^ Fintype.card ι) := by
  classical
  let b := finBasis K L
  refine ⟨ι → Fin (finrank K L), inferInstance, fun j => ∏ i, b (j i), fun j i => b.coord (j i), by simp, fun z => ?_⟩
  conv_lhs => rw [prod_congr rfl fun i _ => (b.sum_repr (z i)).symm]
  simp only [Fintype.prod_sum, Algebra.smul_def, prod_mul_distrib, map_prod, b.coord_apply]

open Polynomial in
/-- Interpolation: a product of polynomials is determined by its values at enough points of another extension. -/
theorem interpolate [Finite L] {N : ℕ} (h : Multiplies K L' ι μ) (β : Fin N ↪ L')
    (room : Fintype.card ι * (finrank K L - 1) < N) : Multiplies K L ι (N * μ) := by
  classical
  obtain ⟨J, _, γ, l, few, eq⟩ := h
  have : Finite K := .of_injective _ (algebraMap K L).injective
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  let poly : L →ₗ[K] K[X] := pb.basis.constr K fun t => X ^ (t : ℕ)
  have represents (z : L) : aeval pb.gen (poly z) = z :=
    LinearMap.congr_fun (f := (aeval pb.gen).toLinearMap ∘ₗ poly) (g := .id)
      (pb.basis.ext fun t => by simpa [poly, -PowerBasis.coe_basis] using (pb.basis_eq_pow t).symm) z
  have low (z : L) : (poly z).natDegree ≤ finrank K L - 1 := by
    rw [pb.finrank, pb.basis.constr_apply_fintype K]
    exact natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (natDegree_smul_le ..).trans ((natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt t.2))
  let bounded := Polynomial.degreeLT K N
  let values : bounded →ₗ[K] Fin N → L' := .pi fun n => (aeval (β n)).toLinearMap ∘ₗ bounded.subtype
  obtain ⟨π, hπ⟩ := values.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun f zero => by
    refine Subtype.ext (map_injective _ (algebraMap K L').injective ?_)
    rw [Submodule.coe_zero, Polynomial.map_zero]
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ β.injective.injOn ?_ fun n _ => ?_
    · simpa using Polynomial.mem_degreeLT.1 f.2
    · simpa [values] using congrFun zero n
  let Φ : (Fin N → L') →ₗ[K] L := (aeval pb.gen).toLinearMap ∘ₗ bounded.subtype ∘ₗ π
  refine ⟨Fin N × J, inferInstance, fun j => Φ (Pi.single j.1 (γ j.2)),
    fun j i => l j.2 i ∘ₗ (aeval (β j.1)).toLinearMap ∘ₗ poly, by simpa using Nat.mul_le_mul_left N few, fun z => ?_⟩
  have degree : ∏ i, poly (z i) ∈ bounded := by
    refine Polynomial.mem_degreeLT.2 (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (lt_of_le_of_lt ?_ room)))
    exact (natDegree_prod_le ..).trans ((sum_le_sum fun i _ => low (z i)).trans (by simp))
  have recover : Φ (values ⟨_, degree⟩) = ∏ i, z i := by
    simp [Φ, show π (values ⟨_, degree⟩) = ⟨_, degree⟩ from LinearMap.congr_fun hπ _, map_prod, represents]
  simp only [← recover, ← map_smul, ← map_sum]
  congr 1
  ext n
  simp [values, map_prod, eq, Fintype.sum_prod_type, Pi.single_apply]

/-- Multiplying in groups. -/
theorem groups (h : Multiplies K L ι μ) (κ : Type) [Fintype κ] : Multiplies K L (κ × ι) (μ ^ Fintype.card κ) := by
  classical
  obtain ⟨J, _, γ, l, few, eq⟩ := h
  refine ⟨κ → J, inferInstance, fun j => ∏ g, γ (j g), fun j i => l (j i.1) i.2, ?_, fun z => ?_⟩
  · simpa using Nat.pow_le_pow_left few _
  · simp only [Fintype.prod_prod_type, eq]
    simp only [Fintype.prod_sum, Algebra.smul_def, prod_mul_distrib, map_prod]

/-- Padding with factors equal to `1`. -/
theorem of_card_le (h : Multiplies K L κ μ) (le : Fintype.card ι ≤ Fintype.card κ) : Multiplies K L ι μ := by
  obtain ⟨J, _, γ, l, few, eq⟩ := h
  let e : ι ⊕ Fin (Fintype.card κ - Fintype.card ι) ≃ κ := Fintype.equivOfCardEq (by simp [le])
  refine ⟨J, _, fun j => (∏ t, l j (e (.inr t)) 1) • γ j, fun j i => l j (e (.inl i)), few, fun z => ?_⟩
  have := eq fun i => Sum.elim z 1 (e.symm i)
  simp only [← e.prod_comp, e.symm_apply_apply, Fintype.prod_sum_type] at this
  simpa [smul_smul] using this

/-! ## The recursion -/

/-- For `d ≥ 2` factors in an extension of degree at most `8 d²`, the number of terms is exponential in `d`. -/
theorem exponential [Fintype K] {d : ℕ} (hd : 2 ≤ d) (L : Type) [Field L] [Algebra K L] [Finite L]
    (degree : finrank K L ≤ 8 * d ^ 2) : Multiplies K L (Fin d) (2 ^ (54 * (d - 1))) := by
  induction d using Nat.strong_induction_on generalizing L with | _ d ih =>
  obtain small | large := lt_or_ge d (2 ^ 12)
  · refine (of_basis K L (Fin d)).mono ?_
    calc finrank K L ^ Fintype.card (Fin d) ≤ (2 ^ 27) ^ d := by
          rw [Fintype.card_fin]
          exact Nat.pow_le_pow_left (by nlinarith) d
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  -- An extension of degree `a` has `2^a > 8 d³` points, and `a` is much smaller than `d`.
  obtain ⟨t, ht, low, high⟩ : ∃ t, 12 ≤ t ∧ 2 ^ t ≤ d ∧ d < 2 ^ (t + 1) :=
    ⟨Nat.log 2 d, Nat.le_log_of_pow_le one_lt_two large, Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self one_lt_two d⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * t + 6 := ⟨_, rfl⟩
  have much_smaller : 2 * a * a ≤ d := by
    refine le_trans ?_ low
    subst ha
    clear low high
    induction ht with
    | refl => norm_num
    | step ht ih => simp only [Nat.succ_eq_add_one, Nat.le_eq, pow_succ] at *; nlinarith
  have room : Fintype.card (Fin d) * (finrank K L - 1) < 2 ^ a :=
    calc _ ≤ 8 * d ^ 3 := by rw [Fintype.card_fin]; nlinarith [Nat.sub_le (finrank K L) 1]
      _ < 8 * (2 ^ (t + 1)) ^ 3 := by gcongr
      _ = 2 ^ a := by rw [ha]; ring
  have : NeZero a := ⟨by omega⟩
  obtain ⟨L', _, _, _, degree'⟩ := exists_extension K a
  obtain ⟨β⟩ : Nonempty (Fin (2 ^ a) ↪ L') := Embedding.nonempty_of_card_le <| by
    rw [card_eq_pow_finrank (K := K) (V := L'), degree', Fintype.card_fin]
    exact Nat.pow_le_pow_left Fintype.one_lt_card a
  -- Multiply there in `m` groups of `a` factors.
  obtain ⟨m, enough, few, many⟩ : ∃ m, d ≤ m * a ∧ m * a ≤ d + a ∧ 2 * a < m :=
    have pos : 0 < a := by omega
    ⟨d / a + 1, (Nat.lt_div_mul_add pos).le.trans_eq (by ring), by rw [add_mul]; have := Nat.div_mul_le_self d a; omega,
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).2 much_smaller)⟩
  have smaller : a < d := by nlinarith
  have inner := ih a smaller (by omega) L' (by nlinarith)
  refine (((inner.groups (Fin m)).of_card_le (by simpa)).interpolate β room).mono ?_
  rw [Fintype.card_fin, ← pow_mul, ← pow_add, mul_assoc, Nat.sub_mul, mul_comm a m]
  exact Nat.pow_le_pow_right two_pos (by omega)

end Multiplies

/-! ## Reduction to a bound on the number of terms -/

/-- **Step 1,** after Chen and Ye. Over the small field, the extended map is a restriction of `μ` independent copies
of `F`. -/
theorem Tensor.mul_arank_baseChange_le [Fintype K] [Fintype L] {d : ℕ} [NeZero d] {σ : Type} [Fintype σ]
    [DecidableEq σ] (F : Tensor K d σ) (h : Multiplies K L (Fin d) μ) :
    finrank K L * Map.arank (F.baseChange L) ≤ μ * Map.arank F := by
  obtain ⟨J, _, γ, l, few, eq⟩ := h
  let copies : MultilinearMap K (fun _ : Fin d => J → σ → K) (J → σ → K) :=
    .pi fun j => F.compLinearMap fun _ => .proj j
  have independent : (unif _).pr (copies · = 0) = (unif _).pr (F · = 0) ^ Fintype.card J := by
    rw [← pr_unif_equiv (Equiv.piComm fun (_ : J) (_ : Fin d) => σ → K), unif_fun J, ← Law.pr_iid_forall]
    exact Law.pr_congr _ fun x => funext_iff
  have often : (unif _).pr (F · = 0) ^ Fintype.card J ≤ (unif _).pr (F.baseChange L · = 0) := by
    refine independent.ge.trans <| (pr_zero_le_pr_comp_zero (V' := fun _ => σ → L) copies
      fun i => .pi fun j => (l j i).compLeft σ).trans (Law.pr_mono _ fun y zero => funext fun w => ?_)
    have (j : J) : F.eval (fun i a => l j i (y i a)) w = 0 := by
      rw [eval_eq_apply]
      exact congrFun₂ zero j w
    simp only [baseChange_apply, eval, eq, smul_sum, ← smul_assoc] at this ⊢
    rw [sum_comm]
    simp only [← sum_smul, this, zero_smul, sum_const_zero, Pi.zero_apply]
  have c_pos : (0 : ℝ) < finrank K L := mod_cast finrank_pos
  have := neg_le_neg (Real.logb_le_logb_of_le (one_lt_card L) (pow_pos (Map.pr_zero_pos F) _) often)
  refine (mul_le_mul_of_nonneg_left this c_pos.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (Map.arank_nonneg F)))
  rw [card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow, Real.logb_pow_base, Real.logb_pow, Map.arank]
  field_simp

/-- **Proposition 7.3 for maps,** with `A = 56`. -/
theorem Map.prank_le_two_pow_mul_arank [Fintype K] {d : ℕ} [NeZero d]
    {V : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Finite (V i)]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W] (F : MultilinearMap K V W) :
    (prank F : ℝ) ≤ 2 ^ (56 * (d + 1)) * arank F := by
  obtain ⟨n, G, padded, recovered⟩ := exists_tensor F
  obtain ⟨L, _, _, _, degree⟩ := exists_extension K (2 * (d + 1) ^ 2)
  have cheap : Multiplies K L (Fin d) (2 ^ (54 * d)) := by
    obtain rfl | hd := eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
    · exact (Multiplies.of_basis K L _).mono (by simp [degree])
    · exact (Multiplies.exponential hd L (by nlinarith)).mono (Nat.pow_le_pow_right two_pos (by omega))
  have constant : (d * 2 ^ (d + 2) * 2 ^ (54 * d) : ℕ) ≤ 2 ^ (56 * (d + 1)) :=
    calc _ ≤ 2 ^ d * 2 ^ (d + 2) * 2 ^ (54 * d) := by gcongr; exact d.lt_two_pow_self.le
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  calc (prank F : ℝ) ≤ finrank K L * prank (G.baseChange L) :=
        mod_cast recovered.prank_le.trans (G.prank_le_baseChange L)
    _ ≤ finrank K L * (d * 2 ^ (d + 2) * arank (G.baseChange L)) := by
        grw [prank_le_of_large (large_of_finrank_eq degree) (G.baseChange L)]
    _ = d * 2 ^ (d + 2) * (finrank K L * arank (G.baseChange L)) := by ring
    _ ≤ d * 2 ^ (d + 2) * ((2 ^ (54 * d) : ℕ) * arank F) := by grw [G.mul_arank_baseChange_le cheap, padded.arank_le]
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mod_cast constant) (arank_nonneg F)

end PartitionRank

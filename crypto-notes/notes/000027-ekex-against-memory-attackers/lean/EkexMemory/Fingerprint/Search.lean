import Shared.Quantum.Programs.Measuring
import Shared.Quantum.Programs.Iteration

/-! # From secrets in a subset to all secrets

Suppose that a circuit finds a secret group element whenever it lies in a given subset, and that a guess can be checked. To find any
secret, multiply it by a uniform element, hope that the product lies in the subset, and amplify that hope. The reflection about the
start acts on the uniform element alone, so the stored states that the circuit needs are prepared only once. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion Real
open scoped Kronecker
variable [Model] {Γ O K α κ : Type} [Group Γ] [Register Γ] [Register O] [Register K] [Register α] [Register κ] {A I : ℝ}

/-- The paper's basic operations on a group. Each takes at most `A` gates. -/
structure GroupOps (A : ℝ) (Γ : Type) [Group Γ] [Register Γ] : Prop where
  mul : Computes A fun x : Γ × Γ => x.1 * x.2
  inv : Computes A fun g : Γ => g⁻¹
  divide : Reads A fun _ (g : Γ) => basisMap (g⁻¹ * ·)
  uniform : Creates A (uniformKet Γ)
  large : 2 ^ 8 ≤ A

/-- The number of applications of a circuit in a search among `I` possibilities. -/
def trials (I : ℝ) : ℝ := π / 2 * √I + 1

theorem trials_nonneg (I : ℝ) : 0 ≤ trials I := by unfold trials; have := pi_pos; positivity

/-- The search with a perfect check. The outcome `o` of the trial with label `c` proposes the secret `c * element o`. -/
theorem ideal_search {c : ℝ} (M : Measurement c Γ K O) (element : O → Γ) (index : Fintype.card Γ = I * Fintype.card O) (large : 1 ≤ I) :
    ∃ t : ℕ, 2 * t + 2 ≤ trials I ∧ ∀ H g ψ (ε : O → ℝ), IsState ψ →
      (∀ o, normSq (ψ - M.part H (g * (element o)⁻¹) o *ᵥ ψ) ≤ ε o ^ 2) →
      ∀ G, G = ∑ y with y.1 * element y.2 = g, M.joint H y →
        1 - ((∑ o, ε o ^ 2) / Fintype.card O + 4 / I) ≤
          normSq (G *ᵥ (iteration (state (uniformKet Γ) ⊠ anything).op G ^ t) *ᵥ tensor (uniformKet Γ) ψ) := by
  have pos : 0 < I := by linarith
  have outcomes : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  obtain ⟨t, few, amplifies⟩ := amplify_in_place (inv_pos.2 pos) (inv_le_one_of_one_le₀ large)
  rw [sqrt_inv, mul_inv_le_iff₀ (sqrt_pos.2 pos)] at few
  refine ⟨t, by rw [trials]; linarith, fun H g ψ ε unit near G hG => ?_⟩
  -- Each outcome is right for exactly one label.
  have good (χ : Ket K) : normSq (G *ᵥ tensor (uniformKet Γ) χ) =
      I⁻¹ * ((∑ o, normSq (M.part H (g * (element o)⁻¹) o *ᵥ χ)) / Fintype.card O) := by
    rw [hG, (M.isResolution_joint H).normSq_sum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← eq_mul_inv_iff_mul_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Measurement.joint, kronecker_mulVec_tensor,
      normSq_tensor, value, among, ← outcomeProb_eq_normSq, outcomeProb_single, norm_uniformKet_sq, index, ← Finset.mul_sum]
    ring
  have gains := amplifies (state (uniformKet Γ) ⊠ anything).isProjection (hG ▸ (M.isResolution_joint H).isProjection_sum _)
    (fun v start => by
      obtain ⟨χ, rfl⟩ := Holds.exists_tensor' start
      rw [good, normSq_tensor, isState_uniformKet.normSq_eq, one_mul]
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀' outcomes).2 ?_) (by positivity)
      exact (Finset.sum_le_sum fun o _ => norm₂_le_norm₂.1 (norm₂_projection_mulVec_le (M.isProjection _ _ _) χ)).trans (by simp))
    (tensor (uniformKet Γ) ψ) ((holds_state_self _).and (one_mulVec ψ))
  rw [good, mul_left_comm] at gains
  refine le_trans ?_ (le_of_mul_le_mul_left gains (inv_pos.2 pos))
  have split o := (normSq_projection_add (M.isProjection H (g * (element o)⁻¹) o) ψ).trans unit
  have lower : 1 ≤ (∑ o, normSq (M.part H (g * (element o)⁻¹) o *ᵥ ψ)) / Fintype.card O + (∑ o, ε o ^ 2) / Fintype.card O := by
    rw [← add_div, ← Finset.sum_add_distrib, le_div_iff₀ outcomes]
    exact le_trans (by simp) (Finset.sum_le_sum (f := fun _ => (1 : ℝ)) fun o _ => by linarith [split o, near o])
  have upper : (∑ o, normSq (M.part H (g * (element o)⁻¹) o *ᵥ ψ)) / Fintype.card O ≤ 1 := by
    rw [div_le_iff₀ outcomes]
    exact (Finset.sum_le_sum fun o _ => (le_add_of_nonneg_right (normSq_nonneg _)).trans (split o).le).trans (by simp)
  rw [div_eq_mul_inv 4]
  nlinarith [inv_pos.2 pos]

/-- An imperfect check, on a state `τ` that it hardly disturbs, adds its error in each iteration. -/
theorem iterations_with_check {N : O → Op K} (hN : IsResolution N) (good : O → Prop) [DecidablePred good] {Ω : Op K}
    (hΩ : IsStarProjection Ω) (accept : O → Op κ) (projects : ∀ o, IsStarProjection (accept o)) {τ : Ket κ} {η : ℝ}
    (checks : ∀ o, ‖(if good o then τ else 0) - accept o *ᵥ τ‖₂ ≤ η) {χ : Ket K} (unit : IsState χ) (t : ℕ) :
    IsState ((iteration Ω (∑ o with good o, N o) ^ t) *ᵥ χ) ∧
    ‖(((1 - (2 : ℂ) • Ω) ⊗ₖ (1 : Op κ) * ∑ o, N o ⊗ₖ (1 - (2 : ℂ) • accept o)) ^ t) *ᵥ tensor χ τ -
      tensor ((iteration Ω (∑ o with good o, N o) ^ t) *ᵥ χ) τ‖₂ ≤ 2 * t * η := by
  have reflect {ι : Type} [Register ι] {P : Op ι} (h : IsStarProjection P) : IsUnitary (1 - (2 : ℂ) • P) := by
    simp only [IsIsometry, two_smul, conjTranspose_sub, conjTranspose_add, conjTranspose_one, h.isHermitian.eq, mul_sub, sub_mul, mul_add,
      add_mul, h.mul_self, one_mul, mul_one]
    abel
  have outer := (reflect hΩ).kronecker (isUnitary_one (ι := κ))
  have inner : IsUnitary (∑ o, N o ⊗ₖ (1 - (2 : ℂ) • accept o)) := by
    rw [IsUnitary, IsIsometry, conjTranspose_sum, Finset.sum_mul_sum, ← one_kronecker_one, ← hN.total]
    simp only [conjTranspose_kronecker, ← mul_kronecker_mul, fun o => (hN.isProjection o).isHermitian.eq]
    rw [Finset.sum_congr rfl fun o _ => Finset.sum_eq_single o (fun o' _ ne => by rw [hN.orthogonal o o' ne.symm, zero_kronecker]) (by simp)]
    simp only [fun o => (hN.isProjection o).mul_self, fun o => (reflect (projects o)).conjTranspose_mul]
    ext; simp [Matrix.sum_apply, Finset.sum_mul]
  induction t with
  | zero => simpa using unit
  | succ t ih =>
    simp only [pow_succ', ← mulVec_mulVec]
    generalize (iteration Ω (∑ o with good o, N o) ^ t) *ᵥ χ = χ' at ih ⊢
    refine ⟨((reflect hΩ).mul (reflect (hN.isProjection_sum _))).isState_mulVec ih.1, ?_⟩
    have one : ‖(∑ o, N o ⊗ₖ (1 - (2 : ℂ) • accept o)) *ᵥ tensor χ' τ - tensor ((1 - (2 : ℂ) • ∑ o with good o, N o) *ᵥ χ') τ‖₂ ≤ 2 * η := by
      have := hN.norm_sum_tensor_le χ' checks
      rw [ih.1.norm₂_eq, mul_one] at this
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left this zero_le_two)
      rw [show (2 : ℝ) = ‖(2 : ℂ)‖ by simp, ← norm₂_smul, ← hN.total, Finset.sum_filter, Finset.smul_sum, ← Finset.sum_sub_distrib]
      congr 1; ext y
      simp only [sum_mulVec, kronecker_mulVec_tensor, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, tensor_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      split_ifs <;> simp only [sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring
    rw [iteration, ← mulVec_mulVec, show ∀ v : Ket K, tensor ((1 - (2 : ℂ) • Ω) *ᵥ v) τ = ((1 - (2 : ℂ) • Ω) ⊗ₖ (1 : Op κ)) *ᵥ tensor v τ from
      fun v => by rw [kronecker_mulVec_tensor, one_mulVec], ← mulVec_sub, outer.norm₂_mulVec]
    refine (norm₂_triangle _ _ _).trans ((add_le_add (le_of_eq_of_le ?_ ih.2) one).trans (by push_cast; linarith))
    rw [← mulVec_sub, inner.norm₂_mulVec]

/-- Reading a function of the outcome of a measurement. -/
theorem readout {c : ℝ} {N : Oracle → O → Op K} {f : O → α}
    (runs : Runs c fun H => ∑ o, N H o ⊗ₖ (basisMap fun _ => f o : Matrix α Unit ℂ)) : ∃ p : Program K α, p.cost ≤ c ∧
      ∀ H χ a δ, IsState χ → 1 - δ ≤ normSq ((∑ o with f o = a, N H o) *ᵥ χ) → p.Sends H (√δ) (state χ) (value a) := by
  let p : Program K α := .withOutput (runs.rewire .refl .withUnit) _ IsWiring.comm
  refine ⟨p, le_rfl, fun H χ a δ unit likely => .of_state (sqrt_nonneg _) ?_⟩
  have entry (b : α) (k : K) : (p.op H *ᵥ χ) (b, k) = ((∑ o with f o = b, N H o) *ᵥ χ) k :=
    Finset.sum_congr rfl fun k' _ => congrArg (· * χ k') (by
      change (∑ o, N H o ⊗ₖ (basisMap fun _ => f o : Matrix α Unit ℂ)) (k, b) (k', ()) = _
      simp only [Matrix.sum_apply]
      simp [Finset.sum_filter, basisMap_apply, eq_comm])
  have right : outcomeProb (p.op H *ᵥ χ) (·.1 = a) = normSq ((∑ o with f o = a, N H o) *ᵥ χ) := by
    rw [outcomeProb_eq_sum_fst, Finset.sum_eq_single a (fun b _ ne => by simp [ne]) (by simp)]
    simp only [outcomeProb_true]
    exact congrArg normSq (funext (entry a))
  rw [unit.norm₂_eq, mul_one, norm₂_eq_sqrt, value, not_among, Program.normSq_part_among,
    ((p.runs.isIsometry H).isState_mulVec unit).outcomeProb_not, right]
  exact sqrt_le_sqrt (by linarith)

/-- **Search with stored states.** The trial errs by `ε o` when the shifted secret is `element o`, and the check errs by `η`. -/
theorem search (ops : GroupOps A Γ) {element : O → Γ} (propose : Computes A fun y : Γ × O => y.1 * element y.2)
    (index : Fintype.card Γ = I * Fintype.card O) (large : 1 ≤ I) (trial : Program (Γ × α) O) (check : Program (Γ × κ) Bool) :
    ∃ p : Program (α × κ) Γ, p.cost ≤ trials I * (trial.cost + check.cost + 2 ^ 6 * A) ∧
      ∀ H g φ τ (ε : O → ℝ) η, IsState φ → IsState τ →
        (∀ o, trial.Sends H (ε o) (value (g * (element o)⁻¹) ⊠ state φ) (value o)) →
        (∀ g', check.Sends H η (value g' ⊠ state τ) (value (decide (g' = g)))) →
        p.Sends H (√((∑ o, ε o ^ 2) / Fintype.card O + 4 / I) + trials I * η) (state φ ⊠ state τ) (value g) := by
  obtain ⟨B, _, b₀, M, zero, tries⟩ := trial.measurement
  obtain ⟨B', _, b₀', M', zero', checks⟩ := check.measurement
  obtain ⟨t, few, ideal⟩ := ideal_search M element index large
  -- The circuit: prepare the label; `t` times change the sign of a checked proposal and reflect about the label; read the proposal.
  have start := (((zero.append α).andThen (ops.uniform.append _)).rewire .comm .refl).kronecker (zero'.append κ)
  have once := (M.runs_joint (propose.reads M'.reads_reflection)).andThen ((ops.uniform.reflection.kronecker runs_one).kronecker runs_one)
  obtain ⟨read, cost, reads⟩ := readout (M.runs_joint (propose.reads reads_copy))
  apply Program.exists_of
  · intro H g φ τ ε η hφ hτ tried checked
    have hψ := hφ.tensor (isState_ket b₀)
    have η0 := (checked g).nonneg
    have run := iterations_with_check (M.isResolution_joint H) (fun y => y.1 * element y.2 = g)
      (state (uniformKet Γ) ⊠ anything).isProjection (fun y => M'.part H (y.1 * element y.2) true) (fun _ => M'.isProjection _ _ _)
      (τ := tensor τ (ket b₀')) (η := η) (fun y => by
        have near := checks hτ (checked (y.1 * element y.2))
        have total := M'.total H (y.1 * element y.2)
        rw [norm₂_eq_sqrt, ← sqrt_sq η0]
        refine sqrt_le_sqrt (le_of_eq_of_le ?_ near)
        split_ifs with e
        · rw [decide_eq_true e]
        · rw [decide_eq_false e, eq_sub_of_add_eq' ((Fintype.sum_bool _).symm.trans total), sub_mulVec, one_mulVec, sub_sub_cancel,
            zero_sub, normSq_neg]) (isState_uniformKet.tensor hψ) t
    have iterate := Program.sends_of_near (H := H) (start.andThen (once.pow t)) (hφ.tensor hτ) (le_of_eq_of_le (by
      rw [← mulVec_mulVec, kronecker_mulVec_tensor, append_mulVec]
      congr 3
      · congr 3
        ext y z
        by_cases e : y.2 = z.2 <;>
          simp [Assertion.and, state, anything, isState_uniformKet.normSq_eq, Matrix.one_apply, Prod.ext_iff (x := y), e]
      · congr 1
        ext y
        change ((append _ (uniformKet Γ) * append α (ket b₀)) *ᵥ φ) (y.2, y.1) = _
        rw [← mulVec_mulVec, append_mulVec, append_mulVec]
        exact mul_comm _ _) run.2)
    rw [state_tensor φ, state_tensor] at iterate
    steps [iterate, reads H _ g _ run.1 (ideal H g _ ε hψ (fun o => tries hφ (tried o)) _ rfl)]
    nlinarith
  · count_gates
    have each : 0 ≤ trial.cost + check.cost + 2 ^ 6 * A := by linarith [trial.cost_nonneg, check.cost_nonneg, ops.large]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right few each)
    have short := ops.inv.len_value_le
    have large := ops.large
    have t0 := Nat.cast_nonneg (α := ℝ) t
    linarith [mul_le_mul_of_nonneg_left short t0, mul_le_mul_of_nonneg_left large t0, check.cost_nonneg]

end EkexMemory

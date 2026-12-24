import QuantumIdealCipher.SymbolicExecution.Halves
import QuantumIdealCipher.SymbolicExecution.Sparse
import QuantumIdealCipher.SymbolicExecution.Errors

/-! # From the modified tests back to the true ones

We run the true circuit backwards on a vector that does not depend on the subspace, and exchange its steps one at a time
for modified ones. Only the coset states with commuting transcripts count, and these meet no tree that a symbolic
execution would not meet. This is Stage 6 of the paper's proof. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
open scoped Kronecker
variable {C W Ω ι : Type} [Fintype C] [Fintype W] [DecidableEq W] [Fintype Ω] [Fintype ι] {n : ℕ}

/-- Two permutations that differ only inside a set that both preserve can tell apart only the weight in that set. -/
theorem normSq_keep_comp_sub_le {E bad : ι → Prop} {P P' : Equiv.Perm ι} (stays : ∀ z, bad z → bad (P z) ∧ bad (P' z))
    (agree : ∀ z, E z → ¬bad z → P z = P' z) (θ : Ket ι) :
    normSq (keep E (θ ∘ P - θ ∘ P')) ≤ 4 * normSq (keep bad θ) := by
  have inside : normSq (keep E (θ ∘ P - θ ∘ P')) ≤ normSq (keep bad θ ∘ P - keep bad θ ∘ P') := by
    refine sum_le_sum fun z _ => ?_
    by_cases kept : E z
    · by_cases differs : bad z
      · simp [keep_apply, kept, stays z differs]
      · simp [keep_apply, agree z kept differs]
    · simp [keep_of_not kept]
  linarith [normSq_sub_le (keep bad θ ∘ P) (keep bad θ ∘ P'), normSq_comp_equiv (keep bad θ) P,
    normSq_comp_equiv (keep bad θ) P']

/-! ## One step -/

namespace Step
variable (S : Step C W) (R : Submodule F2 (Word n))

/-- The step with the modified tests, in the basis in which these read the words. -/
def modified : Equiv.Perm (C × (W → Word n)) := S.perm fun _ x a => a ∈ nearlyZero R S.kind x

/-- The tree of the step is shallow, and the modified tests leave its true path. -/
def Misled (d : ℕ) (z : C × (W → Word n)) : Prop :=
  (S.tree z.1).depth ≤ d ∧ Misleads (half R S.kind) ⊥ (S.tree z.1) z.2

theorem normSq_classical_sub_modified (d : ℕ) (θ : Ket (C × (W → Word n))) :
    normSq (keep (fun z => (S.tree z.1).depth ≤ d) (θ ∘ S.classical n - θ ∘ S.modified R)) ≤
      4 * normSq (keep (S.Misled R d) θ) := by
  rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
  · exact normSq_keep_comp_sub_le (fun _ misled => absurd nofun misled.2) (fun _ _ _ => rfl) θ
  refine normSq_keep_comp_sub_le (fun ⟨c, x⟩ misled => ?_) (fun ⟨c, x⟩ shallow right => ?_) θ
  · -- Both steps keep the words, and stay in the block of the tree.
    have same (passes) : (test kind tree stays).Misled R d ((tree c).leafAt passes c, x) := by
      simpa only [Misled, Step.tree, stays] using misled
    exact ⟨same _, same _⟩
  · have careful : Careful ⊥ x = (combine x · = 0) := by
      ext
      simp [Careful]
    have leaf := (testsMade_congr (not_not.1 fun wrong => right ⟨shallow, wrong⟩)).2
    rw [careful] at leaf
    exact Prod.ext (DFunLike.congr_fun leaf.symm c) rfl

theorem sum_normSq_misled_le {R : Ω → Submodule F2 (Word n)} {δ : ℝ} (sparse : Sparse (fun ω => half (R ω) S.kind) δ)
    (d : ℕ) (θ : Ket (C × (W → Word n))) :
    ∑ ω, normSq (keep (S.Misled (R ω) d) θ) ≤ d * δ * (Fintype.card Ω * normSq θ) := by
  simp only [normSq_keep, Fintype.sum_prod_type, Misled]
  rw [sum_comm, normSq_eq_sum_fst θ, mul_sum, mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases shallow : (S.tree c).depth ≤ d
  · simpa only [normSq_keep, shallow, true_and] using sparse.misleads (spread_bot fun x => θ (c, x)) shallow
  · simp only [shallow, false_and, show ind False = 0 from ite_eq_right id, mul_zero, sum_const_zero]
    exact mul_nonneg (mul_nonneg d.cast_nonneg sparse.nonneg) (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg _))

variable [DecidableEq C]

/-- The modified step can be taken before or after passing to coset states. -/
theorem expand_comp_halfRun (θ : Ket (C × (W → Word n))) :
    expand R ((1 : Op C) ⊗ₖ S.kind.basis n *ᵥ θ) ∘ S.halfRun R =
      expand R ((1 : Op C) ⊗ₖ S.kind.basis n *ᵥ (θ ∘ S.modified R)) := by
  funext ⟨c, p⟩
  rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
  · simp only [Step.kind, TestKind.basis, one_kronecker_one, one_mulVec]
    exact cosets_mulVec_move ..
  · simp only [Function.comp_apply, expand, one_kronecker_mulVec, halfRun, matrix, Coset.move_one]
    exact (cosets_mulVec_pattern R kind (fun o x => θ ((tree c).leafAt (· ∈ o) c, x)) p).symm

theorem conjTranspose_op_mulVec (θ : Ket (C × (W → Word n))) :
    (S.op n)ᴴ *ᵥ (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ θ = (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ (θ ∘ S.classical n) := by
  have twice : (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ θ = θ := by
    rw [mulVec_mulVec, ← mul_kronecker_mul, TestKind.basis_mul_self, Matrix.mul_one, one_kronecker_one, one_mulVec]
  simp only [op_eq, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, TestKind.conjTranspose_basis,
    conjTranspose_basisMap, ← mulVec_mulVec, basisMap_equiv_mulVec, Equiv.symm_symm, twice]

/-- Where its trees are shallow, a step is close to the modified step. -/
theorem close_to_halfRun {R : Ω → Submodule F2 (Word n)} {δ : ℝ} (sparse : Sparse (fun ω => half (R ω) S.kind) δ)
    (d : ℕ) (χ : Ket (C × (W → Word n))) :
    ∑ ω, normSq (keep (fun z => (S.tree z.1).depth ≤ d)
      (expand (R ω) ((S.op n)ᴴ *ᵥ χ) - expand (R ω) χ ∘ S.halfRun (R ω))) ≤
      d * δ * (4 * Fintype.card Ω * normSq χ) := by
  have basis := (isUnitary_one (ι := C)).kronecker (S.kind.isUnitary_basis (W := W) (n := n))
  obtain ⟨θ, rfl⟩ : ∃ θ, χ = (1 : Op C) ⊗ₖ S.kind.basis n *ᵥ θ :=
    ⟨((1 : Op C) ⊗ₖ S.kind.basis n)ᴴ *ᵥ χ, by rw [mulVec_mulVec, basis.mul_conjTranspose, one_mulVec]⟩
  -- The changes of basis preserve lengths, and do not touch the control register.
  simp only [conjTranspose_op_mulVec, expand_comp_halfRun]
  simp only [expand_eq, ← mulVec_sub, keep_one_kronecker fun c => (S.tree c).depth ≤ d]
  simp only [← expand_eq, normSq_expand, basis.normSq_mulVec]
  refine (sum_le_sum fun ω _ => S.normSq_classical_sub_modified (R ω) d θ).trans ?_
  rw [← mul_sum]
  linarith [S.sum_normSq_misled_le sparse d θ]

end Step

/-! ## The whole circuit -/

namespace TestCircuit
variable {T : TestCircuit C W} {C₀ : Set C}

/-- A coset state whose control value is allowed and whose transcript is that of a symbolic execution. -/
def Regular (T : TestCircuit C W) (C₀ : Set C) (R : Submodule F2 (Word n)) (z : C × Coset W n) : Prop :=
  z.1 ∈ C₀ ∧ (T.follow z.1 (z.2.pattern R)).passed.Commuting

omit [Fintype C] in
theorem Regular.of_snoc {S : Step C W} {R : Submodule F2 (Word n)} {z} (h : Regular (T ++ [S]) C₀ R z) :
    T.Regular C₀ R z :=
  ⟨h.1, h.2.mono ((Execution.le_learn _ S).trans (T.passed_snoc z.1 S _).ge)⟩

/-- **On the regular coset states, the circuit is close to the modified circuit.** -/
theorem Errs.close_to_halfRun [DecidableEq C] {δ : TestKind → ℝ} {ε : ℝ} (h : T.Errs C₀ δ ε)
    {R : Ω → Submodule F2 (Word n)} (sparse : ∀ kind, Sparse (fun ω => half (R ω) kind) (δ kind))
    (χ : Ket (C × (W → Word n))) :
    ∑ ω, normSq (keep (T.Regular C₀ (R ω)) (expand (R ω) ((T.op n)ᴴ *ᵥ χ) - expand (R ω) χ ∘ T.halfRun (R ω))) ≤
      ε ^ 2 * (4 * Fintype.card Ω * normSq χ) := by
  induction h generalizing χ with
  | nil => simp [normSq_keep, halfRun]
  | @snoc T ε S d before depth ih =>
    let old (ω) := expand (R ω) ((T.op n)ᴴ *ᵥ (S.op n)ᴴ *ᵥ χ) - expand (R ω) ((S.op n)ᴴ *ᵥ χ) ∘ T.halfRun (R ω)
    let new (ω) := expand (R ω) ((S.op n)ᴴ *ᵥ χ) - expand (R ω) χ ∘ S.halfRun (R ω)
    let E (ω) := Regular (T ++ [S]) C₀ (R ω)
    have split (ω) : keep (E ω) (expand (R ω) ((op n (T ++ [S]))ᴴ *ᵥ χ) - expand (R ω) χ ∘ halfRun (R ω) (T ++ [S])) =
        keep (E ω) (old ω) + keep (E ω) (new ω ∘ T.halfRun (R ω)) := by
      funext z
      by_cases regular : E ω z <;> simp [keep_apply, regular, old, new, op_append, op_singleton, halfRun_snoc]
    refine (sum_congr rfl fun ω _ => congrArg normSq (split ω)).trans_le ?_
    refine sum_normSq_add_le before.nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (normSq_nonneg χ)) ?_ ?_
    · rw [← S.isUnitary_op.conjTranspose.normSq_mulVec χ]
      exact (sum_le_sum fun ω _ => normSq_keep_mono (fun _ => Regular.of_snoc) _).trans (ih _)
    · -- A regular coset state reaches the last step at a shallow tree.
      rw [Real.sq_sqrt (mul_nonneg d.cast_nonneg (sparse _).nonneg)]
      refine (sum_le_sum fun ω _ => ?_).trans (S.close_to_halfRun (sparse _) d χ)
      rw [← normSq_comp_equiv (keep _ (new ω)) (T.halfPerm (R ω))]
      refine normSq_keep_mono (F := fun z => (S.tree (T.halfRun (R ω) z).1).depth ≤ d) (fun z regular => ?_) _
      simpa only [halfRun_eq, follow_passed] using depth z.1 regular.1 _ (Regular.of_snoc regular).2

end TestCircuit
end QuantumIdealCipher

import QuantumIdealCipher.SymbolicExecution.Halves
import QuantumIdealCipher.SymbolicExecution.Sparse
import QuantumIdealCipher.SymbolicExecution.Errors

/-! # Each branch is close to a vector that passes its tests exactly

The modified tests sort a state into branches, one for each transcript. We sort it a second time, by the true tests,
skipping those that would disturb an earlier success. These parts do not depend on the random subspace, so at each step
we can average over the subspace, and the two ways of sorting drift apart by only that step's error. This is Stage 3 of
the paper's proof. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
variable {C W Ω : Type} [Fintype W] [DecidableEq W] [Fintype Ω] {n : ℕ}

/-! ## One step -/

/-- Sorting the coset states by the outcomes of the modified tests is the same as sorting the basis states. -/
theorem keep_cosets (R : Submodule F2 (Word n)) (kind : TestKind) (E : Submodule F2 (Form W) → Prop)
    (φ : Ket (W → Word n)) :
    keep (fun p : Coset W n => E (p.pattern R kind)) (cosets R *ᵥ φ) =
      cosets R *ᵥ kind.basis n *ᵥ keep (fun x => E (nearlyZero R kind x)) (kind.basis n *ᵥ φ) := by
  funext p
  refine Eq.trans ?_ (cosets_mulVec_pattern R kind (fun o => keep (fun _ => E o) (kind.basis n *ᵥ φ)) p).symm
  by_cases kept : E (p.pattern R kind)
  · rw [keep_apply, ite_eq_left kept, keep_all (ι := W → Word n) fun _ => kept, mulVec_mulVec φ (kind.basis n),
      TestKind.basis_mul_self, one_mulVec]
  · rw [keep_apply, ite_eq_right kept, keep_none (ι := W → Word n) fun _ => kept]
    simp

section OneStep
variable (t : Execution C W) (S : Step C W) (y : Pattern W) (φ : Ket (W → Word n))

/-- The part of a vector, exact for `y`, on which the careful tests of the next step lead to the transcript `y'`. -/
def carefulPart (y' : Pattern W) : Ket (W → Word n) :=
  S.kind.basis n *ᵥ keep (fun x => t.learn S (Careful (y S.kind.other) x) = y') (S.kind.basis n *ᵥ φ)

theorem sum_normSq_carefulPart : ∑ y', normSq (carefulPart t S y φ y') = normSq φ := by
  simp only [carefulPart, S.kind.isUnitary_basis.normSq_mulVec, sum_normSq_keep]

variable {t y φ}

/-- The careful tests add their successes to the old ones, and disturb none of these. -/
theorem exact_carefulPart (exact : y.Exact φ) (passed : t.passed ≤ y) (y' : Pattern W) :
    y'.Exact (carefulPart t S y φ y') := by
  obtain ⟨vanishing, spread⟩ := (Pattern.exact_iff S.kind).1 exact
  rw [Pattern.exact_iff S.kind, carefulPart, mulVec_mulVec, TestKind.basis_mul_self, one_mulVec]
  constructor
  · intro x amplitude
    obtain rfl : t.learn S (Careful (y S.kind.other) x) = y' := by_contra fun other => amplitude (ite_eq_right other)
    rw [keep_apply, ite_eq_left rfl] at amplitude
    rw [Execution.learn, Function.update_self]
    exact sup_le (c := LinearMap.ker (combine x)) (fun a old => vanishing x amplitude a (passed _ old))
      (Submodule.span_le.2 fun a ⟨_, _, zero⟩ => zero)
  · intro d along x
    by_cases reached : ∃ x, t.learn S (Careful (n := n) (y S.kind.other) x) = y'
    · obtain ⟨_, rfl⟩ := reached
      rw [Execution.learn_other] at along
      have along : Along (y S.kind.other) d := fun j => passed _ (along j)
      exact keep_congr (by simp only [along.careful]) (spread d along x)
    · rw [keep_none (not_exists.1 reached)]
      rfl

/-- The modified tests and the careful tests sort an exact vector in nearly the same way. -/
theorem Pattern.Exact.drift (exact : y.Exact φ) (hn : 0 < n) {R : Ω → Submodule F2 (Word n)} {δ : ℝ}
    (sparse : Sparse (fun ω => half (R ω) S.kind) δ) {d : ℕ} (depth : y.Commuting → (S.tree t.control).depth ≤ d) :
    ∑ ω, ∑ y', normSq (keep (fun p : Coset W n => t.learn S (· ∈ p.pattern (R ω) S.kind) = y') (cosets (R ω) *ᵥ φ) -
      cosets (R ω) *ᵥ carefulPart t S y φ y') ≤ d * δ * (2 * Fintype.card Ω * normSq φ) := by
  have before (ω y') := keep_cosets (R ω) S.kind (fun o => t.learn S (· ∈ o) = y') φ
  simp only [before, carefulPart, ← mulVec_sub, (isIsometry_cosets _).normSq_mulVec,
    S.kind.isUnitary_basis.normSq_mulVec, sum_normSq_keep_sub]
  rcases eq_or_ne φ 0 with rfl | nonzero
  · simp [normSq_keep]
  -- They differ only where the tree misleads.
  have rare := sparse.misleads ((Pattern.exact_iff S.kind).1 exact).2 (t := t.tree S)
    ((depth_relabel _ _ _).trans_le (depth (exact.commuting hn nonzero)))
  rw [S.kind.isUnitary_basis.normSq_mulVec] at rare
  rw [← mul_sum, mul_assoc 2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun ω _ => normSq_keep_mono ?_ _).trans rare) zero_le_two
  exact fun x different agree => different (t.learn_congr S agree)

end OneStep

/-! ## The whole circuit -/

theorem sum_graph_le {Y : Type} [Fintype Y] {ι : Type} [Fintype ι] (parent : Y → Y) (f : Y → Y → Ket ι) :
    ∑ y', normSq (f (parent y') y') ≤ ∑ y, ∑ y', normSq (f y y') := by
  rw [sum_comm]
  exact sum_le_sum fun y' _ => single_le_sum (f := fun y => normSq (f y y')) (fun _ _ => normSq_nonneg _) (mem_univ _)

namespace TestCircuit
variable (T : TestCircuit C W)

/-- The part of a state on which the modified circuit, started at `c`, has the transcript `y`. -/
def branch (R : Submodule F2 (Word n)) (c : C) (y : Pattern W) (ψ : Ket (W → Word n)) : Ket (Coset W n) :=
  keep (fun p => (T.follow c (p.pattern R)).passed = y) (cosets R *ᵥ ψ)

/-- The squared distance from the branches of `ψ` to the vectors `φ`. -/
def deviation (R : Submodule F2 (Word n)) (c : C) (ψ : Ket (W → Word n)) (φ : Pattern W → Ket (W → Word n)) : ℝ :=
  ∑ y, normSq (T.branch R c y ψ - cosets R *ᵥ φ y)

/-- The vector `φ y` passes the tests of `y` with certainty, and on average over the subspace it is close to the branch
with the transcript `y`. -/
structure ExactParts (R : Ω → Submodule F2 (Word n)) (c : C) (ψ : Ket (W → Word n)) (ε : ℝ)
    (φ : Pattern W → Ket (W → Word n)) : Prop where
  exact : ∀ y, Pattern.Exact y (φ y)
  total : ∑ y, normSq (φ y) ≤ normSq ψ
  close : ∑ ω, T.deviation (R ω) c ψ φ ≤ ε ^ 2 * (2 * Fintype.card Ω * normSq ψ)

variable {T} {R : Ω → Submodule F2 (Word n)} {c : C} {ψ : Ket (W → Word n)} {ε : ℝ}

open Classical in
theorem exactParts_nil : ExactParts [] R c ψ 0 fun y => if (fun _ => ⊥) = y then ψ else 0 := by
  refine ⟨fun y kind x => ?_, by simp [apply_ite normSq], ?_⟩
  · rcases eq_or_ne (fun _ => ⊥) y with rfl | other
    · simp
    · simp [other]
  · refine (sum_eq_zero fun ω _ => sum_eq_zero fun y _ => normSq_eq_zero.2 (funext fun p => ?_)).trans_le (by simp)
    by_cases empty : (fun _ => ⊥) = y <;> simp [branch, keep_apply, follow, empty]

/-- The careful tests of one more step split the exact vectors further. -/
theorem ExactParts.snoc {φ : Pattern W → Ket (W → Word n)} (h : T.ExactParts R c ψ ε φ) (hε : 0 ≤ ε) (hn : 0 < n)
    {S : Step C W} {δ : ℝ} (sparse : Sparse (fun ω => half (R ω) S.kind) δ) {d : ℕ}
    (depth : ∀ y : Pattern W, y.Commuting → (S.tree (T.follow c y).control).depth ≤ d) :
    ∃ φ', ExactParts (T ++ [S]) R c ψ (ε + √(d * δ)) φ' := by
  let parent (y : Pattern W) := (T.follow c y).passed
  let part (y : Pattern W) := carefulPart (T.follow c y) S y (φ y)
  refine ⟨fun y' => part (parent y') y', fun y' => exact_carefulPart S (h.exact _) (T.passed_le c _) y', ?_, ?_⟩
  · exact (sum_graph_le parent part).trans (by simpa only [part, sum_normSq_carefulPart] using h.total)
  -- The new deviation is the old one, sorted by the modified tests, plus the drift of this step.
  let leads (ω y y') (p : Coset W n) : Prop := (T.follow c y).learn S (· ∈ p.pattern (R ω) S.kind) = y'
  let old (ω y y') := keep (leads ω y y') (T.branch (R ω) c y ψ - cosets (R ω) *ᵥ φ y)
  let new (ω y y') := keep (leads ω y y') (cosets (R ω) *ᵥ φ y) - cosets (R ω) *ᵥ part y y'
  have split (ω y') : branch (T ++ [S]) (R ω) c y' ψ - cosets (R ω) *ᵥ part (parent y') y' =
      old ω (parent y') y' + new ω (parent y') y' := by
    funext p
    have transcript : (follow (T ++ [S]) c (p.pattern (R ω))).passed = y' ↔
        leads ω (parent y') y' p ∧ (T.follow c (p.pattern (R ω))).passed = parent y' := T.passed_snoc_eq_iff c S _ y'
    by_cases hp : leads ω (parent y') y' p <;> simp [old, new, branch, keep_apply, transcript, hp]
  have old_le : ∑ ω, ∑ y', normSq (old ω (parent y') y') ≤ ε ^ 2 * (2 * Fintype.card Ω * normSq ψ) := by
    refine (sum_le_sum fun ω _ => sum_graph_le parent (old ω)).trans ?_
    simpa only [old, leads, sum_normSq_keep, deviation] using h.close
  have new_le : ∑ ω, ∑ y', normSq (new ω (parent y') y') ≤ √(d * δ) ^ 2 * (2 * Fintype.card Ω * normSq ψ) := by
    have nonneg : 0 ≤ d * δ := mul_nonneg (Nat.cast_nonneg d) sparse.nonneg
    refine (sum_le_sum fun ω _ => sum_graph_le parent (new ω)).trans ?_
    refine sum_comm.trans_le ((sum_le_sum fun y _ => (h.exact y).drift S hn sparse (depth y)).trans ?_)
    rw [Real.sq_sqrt nonneg, ← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.total (by positivity)) nonneg
  simp only [deviation, split]
  rw [← Fintype.sum_prod_type'] at old_le new_le ⊢
  exact sum_normSq_add_le hε (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (normSq_nonneg ψ)) old_le new_le

/-- **On average over the subspace, the branches are close to exact vectors.** -/
theorem Errs.exists_exactParts {C₀ : Set C} {δ : TestKind → ℝ} (h : T.Errs C₀ δ ε) (hn : 0 < n)
    (sparse : ∀ kind, Sparse (fun ω => half (R ω) kind) (δ kind)) (hc : c ∈ C₀) (ψ : Ket (W → Word n)) :
    ∃ φ, T.ExactParts R c ψ ε φ := by
  induction h with
  | nil => exact ⟨_, exactParts_nil⟩
  | snoc S d before depth ih => exact ih.elim fun _ parts => parts.snoc before.nonneg hn (sparse _) (depth c hc)

end TestCircuit
end QuantumIdealCipher

import QuantumIdealCipher.SymbolicExecution.Branches
import QuantumIdealCipher.SymbolicExecution.TrueTests

/-! # The modified circuit almost fixes the state

Here the hypothesis is used. On each branch the modified circuit applies one matrix, which is a change of variables for
the symbolic input of that branch, and so fixes the exact vector that the branch is close to. This is Stage 5 of the
paper's proof. The paper's Stage 4, on the inverse circuit, is not needed: a branch may gain or lose weight, but these
differences add up to zero. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
variable {C W V Ω ι : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V] [Fintype Ω] [Fintype ι] {n : ℕ}

/-! ## The hypothesis -/

/-- Every sum of the words `x` that is known outside has the same value for the words `x'`. -/
def Fixes (K : Submodule F2 V) (x x' : W → V) : Prop := ∀ a, combine x a ∈ K → combine x' a = combine x a

/-- `G c c' τ` says that changing the control value from `c` to `c'` while permuting the words by `τ` counts as a
symmetry. -/
abbrev Symmetries (C W : Type) : Type := C → C → Equiv.Perm W → Prop

/-- The vector has the symmetries `G`, and its control values lie in `C₀`. -/
structure Symmetries.Invariant (G : Symmetries C W) (C₀ : Set C) (ψ : Ket (C × (W → Word n))) : Prop where
  symmetric : ∀ c c' τ, G c c' τ → ∀ x, ψ (c', x ∘ τ) = ψ (c, x)
  support : ∀ z, z.1 ∉ C₀ → ψ z = 0

/-- The state `t` is the state `s`, up to a symmetry and up to a change of the words that nobody outside can notice. -/
def Symmetries.Alike (G : Symmetries C W) (K : Submodule F2 V) (s t : C × (W → V)) : Prop :=
  ∃ τ, G s.1 t.1 τ ∧ Fixes K s.2 (t.2 ∘ τ.symm)

/-- `T` gives back every symbolic input from `C₀`, as far as anybody can tell. -/
def TestCircuit.Restores (T : TestCircuit C W) (C₀ : Set C) (G : Symmetries C W) : Prop :=
  ∀ K : Submodule F2 FormalSum, K.FG → ∀ s : C × (W → FormalSum), s.1 ∈ C₀ → G.Alike K s (T.run K s)

/-! ## One branch -/

/-- On the part `E`, let `g` be `f` moved by a permutation that fixes `φ`. If that part of `f` is close to `φ`, then it
is close to that part of `g`, apart from a difference in weight. -/
theorem normSq_keep_sub_le {E : ι → Prop} {f g φ : Ket ι}
    (h : φ ≠ 0 → ∃ M : Equiv.Perm ι, φ ∘ M = φ ∧ ∀ p, E p → g p = f (M p)) :
    normSq (keep E (g - f)) ≤ 8 * normSq (keep E f - φ) + 2 * (normSq (keep E g) - normSq (keep E f)) := by
  rcases eq_or_ne φ 0 with rfl | nonzero
  · rw [sub_zero, keep_sub]
    linarith [normSq_sub_le (keep E g) (keep E f), normSq_nonneg (keep E f)]
  obtain ⟨M, fixes, moved⟩ := h nonzero
  have near : normSq (keep E f ∘ M - keep E f) ≤ 4 * normSq (keep E f - φ) := by
    have difference : keep E f ∘ M - keep E f = (keep E f - φ) ∘ M - (keep E f - φ) :=
      funext fun p => by simp [show φ (M p) = φ p from congrFun fixes p]
    rw [difference]
    linarith [normSq_sub_le ((keep E f - φ) ∘ M) (keep E f - φ), normSq_comp_equiv (keep E f - φ) M]
  have pointwise : normSq (keep E (g - f)) + 2 * normSq (keep E f ∘ M) ≤
      2 * normSq (keep E f ∘ M - keep E f) + 2 * normSq (keep E g) := by
    simp only [normSq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases before : E p <;> by_cases after : E (M p) <;> simp [keep_apply, before, after, moved]
    · linarith [sq_nonneg ‖f (M p) - f p‖]
    · linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f (M p)) (f p)) 2, sq_nonneg (‖f (M p)‖ - ‖f p‖)]
  linarith [normSq_comp_equiv (keep E f) M]

namespace TestCircuit
variable {T : TestCircuit C W} {C₀ : Set C} {G : Symmetries C W} {ψ : Ket (C × (W → Word n))}

/-- On the branch of an exact vector, the circuit acts on `ψ` like a permutation of the coset states that fixes that
vector. -/
theorem Restores.on_branch (h : T.Restores C₀ G) (invariant : G.Invariant C₀ ψ) (R : Submodule F2 (Word n)) {c : C}
    (hc : c ∈ C₀) {y : Pattern W} (commuting : y.Commuting) {φ : Ket (W → Word n)} (exact : y.Exact φ) :
    ∃ M : Equiv.Perm (Coset W n), (cosets R *ᵥ φ) ∘ M = cosets R *ᵥ φ ∧ ∀ p : Coset W n,
      (T.follow c (p.pattern R)).passed = y → expand R ψ (T.halfRun R (c, p)) = expand R ψ (c, M p) := by
  -- Run the circuit on a symbolic state with the pattern `y`, and undo the symmetry.
  obtain ⟨K, x, state⟩ := commuting.exists_state
  obtain ⟨τ, symmetry, fixes⟩ := T.run_eq_follow c state.passes ▸ h K state.fg (c, x) hc
  let M := matrixOfPerm τ.symm * (T.follow c y).matrix
  have keeps (a) (ha : a ∈ (y .uniformity).perp) : a + a ᵥ* M.val ∈ y .equality := by
    rw [← state.passes, Passes, map_add, ← combine_act, act_mul, act_matrixOfPerm, xor_eq_zero]
    exact (fixes a (state.known a ha)).symm
  refine ⟨Coset.move M, funext fun p => ?_, ?_⟩
  · simp only [Function.comp_apply, cosets_mulVec_move, exact.apply_act keeps]
  · rintro p rfl
    simp only [follow_passed] at symmetry
    simp only [halfRun_eq, expand, cosets_mulVec_move, M, follow_passed, act_mul, act_matrixOfPerm,
      ← invariant.symmetric _ _ _ symmetry, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-! ## All the branches -/

variable [Fintype C] {φ : C → Pattern W → Ket (W → Word n)}

/-- Each nonzero vector of the family belongs to an allowed control value, and is exact for its transcript. -/
def ExactFamily (C₀ : Set C) (φ : C → Pattern W → Ket (W → Word n)) : Prop :=
  ∀ c y, φ c y ≠ 0 → c ∈ C₀ ∧ y.Commuting ∧ y.Exact (φ c y)

/-- The squared distance from all the branches of `ψ` to the vectors `φ`. The paper calls it `Δ²`. -/
def totalDeviation (T : TestCircuit C W) (R : Submodule F2 (Word n)) (ψ : Ket (C × (W → Word n)))
    (φ : C → Pattern W → Ket (W → Word n)) : ℝ := ∑ c, T.deviation R c (fun x => ψ (c, x)) (φ c)

theorem totalDeviation_nonneg (T : TestCircuit C W) (R : Submodule F2 (Word n)) (ψ φ) : 0 ≤ T.totalDeviation R ψ φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

theorem Errs.exists_exactFamily {δ : TestKind → ℝ} {ε : ℝ} (errs : T.Errs C₀ δ ε) (hn : 0 < n)
    {R : Ω → Submodule F2 (Word n)} (sparse : ∀ kind, Sparse (fun ω => half (R ω) kind) (δ kind))
    (support : ∀ z, z.1 ∉ C₀ → ψ z = 0) :
    ∃ φ, ExactFamily C₀ φ ∧ ∑ ω, T.totalDeviation (R ω) ψ φ ≤ ε ^ 2 * (2 * Fintype.card Ω * normSq ψ) := by
  have each (c : C) : ∃ φ : Pattern W → Ket (W → Word n), (∀ y, φ y ≠ 0 → c ∈ C₀ ∧ y.Commuting ∧ y.Exact (φ y)) ∧
      ∑ ω, T.deviation (R ω) c (fun x => ψ (c, x)) φ ≤ ε ^ 2 * (2 * Fintype.card Ω * normSq fun x => ψ (c, x)) := by
    by_cases allowed : c ∈ C₀
    · obtain ⟨φ, parts⟩ := errs.exists_exactParts hn sparse allowed fun x => ψ (c, x)
      exact ⟨φ, fun y nonzero => ⟨allowed, (parts.exact y).commuting hn nonzero, parts.exact y⟩, parts.close⟩
    · rw [show (fun x => ψ (c, x)) = 0 from funext fun x => support _ allowed]
      exact ⟨0, fun _ nonzero => absurd rfl nonzero, by simp [deviation, branch, normSq_keep]⟩
  choose φ exact close using each
  refine ⟨φ, exact, sum_comm.trans_le ?_⟩
  rw [normSq_eq_sum_fst ψ, mul_sum, mul_sum]
  exact sum_le_sum fun c _ => close c

/-- **The modified circuit almost fixes the state.** -/
theorem Restores.almost_fixed (h : T.Restores C₀ G) (invariant : G.Invariant C₀ ψ)
    (family : ExactFamily C₀ φ) (R : Submodule F2 (Word n)) :
    normSq (expand R ψ ∘ T.halfRun R - expand R ψ) ≤ 8 * T.totalDeviation R ψ φ := by
  have each (c : C) (y : Pattern W) :=
    normSq_keep_sub_le (E := fun p : Coset W n => (T.follow c (p.pattern R)).passed = y)
      (f := fun p => expand R ψ (c, p)) (g := fun p => (expand R ψ ∘ T.halfRun R) (c, p)) (φ := cosets R *ᵥ φ c y)
      fun nonzero =>
        have ⟨allowed, commuting, exact⟩ := family c y fun zero => nonzero (by rw [zero, mulVec_zero])
        h.on_branch invariant R allowed commuting exact
  have all := sum_le_sum fun c (_ : c ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => each c y
  have weight : normSq (expand R ψ ∘ T.halfRun R) = normSq (expand R ψ) := normSq_comp_equiv _ (T.halfPerm R)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_normSq_keep, ← normSq_eq_sum_fst] at all
  rw [weight, sub_self, mul_zero, add_zero] at all
  exact (normSq_eq_sum_fst _).trans_le all

/-- An irregular branch has no exact vector but zero, so its weight is part of the deviation. -/
theorem normSq_irregular_le (family : ExactFamily C₀ φ) (R : Submodule F2 (Word n)) :
    normSq (keep (fun z => ¬T.Regular C₀ R z) (expand R ψ)) ≤ T.totalDeviation R ψ φ := by
  rw [normSq_eq_sum_fst]
  refine sum_le_sum fun c _ => le_of_le_of_eq (sum_le_sum fun p _ => ?_) sum_comm
  refine le_trans ?_ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (T.follow c (p.pattern R)).passed))
  by_cases regular : T.Regular C₀ R (c, p)
  · simp [keep_apply, regular]
  have zero : φ c (T.follow c (p.pattern R)).passed = 0 :=
    by_contra fun nonzero => regular ((family _ _ nonzero).imp_right And.left)
  simp [keep_apply, regular, zero, branch, expand]

end TestCircuit
end QuantumIdealCipher

import QuantumIdealCipher.SymbolicExecution.Patterns

/-! # From the cost of a circuit to its error

The cost of a circuit is defined by its symbolic executions. Every commuting pattern is the pattern of a symbolic state
(`exists_state`, which is the second claim of Lemma 8.3(a) of the paper). So the cost also bounds the depths of the
trees that any commuting pattern meets, and this is the form in which the rest of the proof uses it (`Errs`). -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Finset
variable {C W : Type} [Fintype W] [DecidableEq W]

/-- There are formal sums with any prescribed space of relations. Take one variable for each vector in a basis of the
quotient by the relations. -/
theorem exists_formalSums (E : Submodule F2 (Form W)) : ∃ x : W → FormalSum, ∀ a, combine x a = 0 ↔ a ∈ E := by
  let name : Form W ⧸ E →ₗ[F2] FormalSum := Finsupp.lmapDomain F2 F2 Fin.val ∘ₗ (Module.finBasis F2 _).repr.toLinearMap
  have injective : Function.Injective name :=
    (Finsupp.mapDomain_injective Fin.val_injective).comp (LinearEquiv.injective _)
  refine ⟨fun i => (name ∘ₗ E.mkQ) (.reg i), fun a => ?_⟩
  have itself : combine Form.reg a = a := (pi_eq_sum_univ' a).symm
  rw [← map_combine, itself, LinearMap.comp_apply, map_eq_zero_iff _ injective]
  exact Submodule.Quotient.mk_eq_zero E

/-- The symbolic state `x` has the pattern `y` when `K` is known outside. -/
structure Pattern.IsOf (y : Pattern W) (K : Submodule F2 FormalSum) (x : W → FormalSum) : Prop where
  fg : K.FG
  passes : ∀ kind a, Passes K kind x a ↔ a ∈ y kind
  known : ∀ a ∈ (y .uniformity).perp, combine x a ∈ K

/-- Every commuting pattern is the pattern of a symbolic state. -/
theorem Pattern.Commuting.exists_state {y : Pattern W} (h : y.Commuting) : ∃ K x, y.IsOf K x := by
  obtain ⟨x, zero⟩ := exists_formalSums (y .equality)
  let K := (y .uniformity).perp.map (combine x)
  have fg : K.FG := .map _ (IsNoetherian.noetherian _)
  have known (a : Form W) : combine x a ∈ K ↔ a ∈ (y .uniformity).perp := by
    refine ⟨fun ⟨b, hb, same⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
    have relation : b + a ∈ y .equality := (zero _).1 ((map_add ..).trans (xor_eq_zero.2 same))
    rw [← add_add_cancel_left b a]
    exact add_mem hb (h relation)
  refine ⟨K, x, fg, fun kind a => ?_, fun a => (known a).2⟩
  cases kind
  · exact zero a
  · simp only [passes_uniformity_iff, known, ← Submodule.mem_perp, Submodule.perp_perp]

namespace TestCircuit
variable {T : TestCircuit C W} {C₀ : Set C} {δ : TestKind → ℝ} {ε : ℝ}

/-- If each test errs with probability `δ kind`, a step with `d` tests errs with amplitude `√(d δ)`. Then `ε` is the sum
of these amplitudes, for the executions from `C₀` on commuting patterns. -/
inductive Errs (C₀ : Set C) (δ : TestKind → ℝ) : TestCircuit C W → ℝ → Prop
  | nil : Errs C₀ δ [] 0
  | snoc {T : TestCircuit C W} {ε : ℝ} (S : Step C W) (d : ℕ) (before : Errs C₀ δ T ε)
      (depth : ∀ c ∈ C₀, ∀ y : Pattern W, y.Commuting → (S.tree (T.follow c y).control).depth ≤ d) :
      Errs C₀ δ (T ++ [S]) (ε + √(d * δ S.kind))

theorem Errs.nonneg (h : T.Errs C₀ δ ε) : 0 ≤ ε := by
  induction h with
  | nil => exact le_rfl
  | snoc S d _ _ ih => exact add_nonneg ih (Real.sqrt_nonneg _)

theorem exists_errs {cost : TestKind → ℝ} (h : ∀ kind, T.CostAtMost C₀ kind (cost kind)) (δ : TestKind → ℝ) :
    ∃ ε ≤ ∑ kind, cost kind * √(δ kind), T.Errs C₀ δ ε := by
  choose d total depth using h
  let price (j : ℕ) : ℝ := if hj : j < T.length then ∑ kind, √(d kind ⟨j, hj⟩) * √(δ kind) else 0
  have shallow (j : Fin T.length) (c) (hc : c ∈ C₀) (y : Pattern W) (commuting : y.Commuting) :
      (T[j].tree (follow (T.take j) c y).control).depth ≤ d T[j].kind j := by
    obtain ⟨K, x, state⟩ := commuting.exists_state
    simpa only [run_eq_follow _ c state.passes, Step.depth_tree] using depth T[j].kind K state.fg c hc x j
  have prefixes (j : ℕ) (hj : j ≤ T.length) : ∃ ε ≤ ∑ i ∈ range j, price i, Errs C₀ δ (T.take j) ε := by
    induction j with
    | zero => exact ⟨0, le_rfl, .nil⟩
    | succ j ih =>
      obtain ⟨ε, le, errs⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem hj, sum_range_succ]
      refine ⟨_, add_le_add le ?_, errs.snoc T[j] _ (shallow ⟨j, hj⟩)⟩
      simp only [price, dite_eq_left (show j < T.length from hj)]
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      exact single_le_sum (f := fun kind => √(d kind ⟨j, hj⟩) * √(δ kind)) (fun _ _ => by positivity) (mem_univ _)
  obtain ⟨ε, le, errs⟩ := prefixes T.length le_rfl
  refine ⟨ε, le.trans ?_, by rwa [List.take_length] at errs⟩
  simp only [sum_range, price, Fin.is_lt, dite_eq_left]
  rw [sum_comm]
  exact sum_le_sum fun kind _ => (sum_mul ..).ge.trans (mul_le_mul_of_nonneg_right (total kind) (Real.sqrt_nonneg _))

end TestCircuit
end QuantumIdealCipher

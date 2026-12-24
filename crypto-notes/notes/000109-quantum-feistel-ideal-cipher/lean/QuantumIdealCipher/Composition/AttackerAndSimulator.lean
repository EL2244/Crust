import QuantumIdealCipher.Composition.GameAndAttacker

/-! # An attacker and a simulator together are an attacker

Write out each query of the attacker as a call of the simulator, and multiply together the steps that are not separated
by a query of the simulator. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {Q P T M : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
  [Fintype M] [DecidableEq M]

/-- A call of a simulator that has these steps and makes `t` queries to `O`. -/
def alternation (step : ℕ → Op (Q × T × M)) (O : Op T) (t : ℕ) : Op (Q × T × M) :=
  evolve (fun s => step (s + 1) * (1 : Op Q) ⊗ₖ (O ⊗ₖ (1 : Op M))) t * step 0

section
variable {step step' : ℕ → Op (Q × T × M)} {O : Op T} {t : ℕ}

theorem alternation_zero : alternation step O 0 = step 0 := Matrix.one_mul _

theorem alternation_succ :
    alternation step O (t + 1) = step (t + 1) * ((1 : Op Q) ⊗ₖ (O ⊗ₖ (1 : Op M)) * alternation step O t) := by
  simp only [alternation, evolve_succ, Matrix.mul_assoc]

theorem alternation_update {s : ℕ} (later : t < s) (U) :
    alternation (Function.update step s U) O t = alternation step O t := by
  induction t with
  | zero => rw [alternation_zero, alternation_zero, Function.update_of_ne later.ne]
  | succ t ih => rw [alternation_succ, alternation_succ, ih (by omega), Function.update_of_ne later.ne]

end

/-- `V O` alternates between fixed unitaries and `t` queries to `O`. -/
def Alternates (t : ℕ) (V : Op T → Op (Q × T × M)) : Prop :=
  ∃ step : ℕ → Op (Q × T × M), (∀ s, IsUnitary (step s)) ∧ ∀ O, V O = alternation step O t

namespace Alternates
variable {t : ℕ} {V : Op T → Op (Q × T × M)} {U : Op (Q × T × M)}

theorem const (hU : IsUnitary U) : Alternates 0 fun _ => U :=
  ⟨fun _ => U, fun _ => hU, fun _ => by rw [alternation_zero]⟩

theorem const_mul (h : Alternates t V) (hU : IsUnitary U) : Alternates t fun O => U * V O := by
  obtain ⟨step, unitary, h⟩ := h
  refine ⟨Function.update step t (U * step t),
    (Function.forall_update_iff step fun _ => IsUnitary).2 ⟨hU.mul (unitary t), fun s _ => unitary s⟩, fun O => ?_⟩
  cases t <;> simp [h, alternation_zero, alternation_succ, alternation_update, Matrix.mul_assoc]

theorem query (h : Alternates t V) : Alternates (t + 1) fun O => (1 : Op Q) ⊗ₖ (O ⊗ₖ (1 : Op M)) * V O := by
  obtain ⟨step, unitary, h⟩ := h
  exact ⟨Function.update step (t + 1) 1,
    (Function.forall_update_iff step fun _ => IsUnitary).2 ⟨isUnitary_one, fun s _ => unitary s⟩,
    fun O => by simp [h, alternation_succ, alternation_update]⟩

end Alternates

/-- Renaming the memory of an oracle makes no difference to a game. -/
theorem probAgainst_beside_congr (game : QueryAlgorithm (Q ⊕ T) Bool) {Z Z' : StatefulOracle Q} (O : Op T)
    (e : Z'.Memory ≃ Z.Memory) (start : ∀ m, Z.start (e m) = Z'.start m)
    (call : ∀ t, ActsOn (Z.call t) (fun z => (z.1, e z.2)) (Z'.call t)) :
    game.probAgainst (Z'.beside O) (· = true) = game.probAgainst (Z.beside O) (· = true) := by
  have same (t x m) : game.jointState (Z.beside O) t (x, e m) = game.jointState (Z'.beside O) t (x, m) := by
    induction t generalizing x m with
    | zero =>
      simp only [QueryAlgorithm.jointState_zero]
      exact congrArg (game.start x * ·) (start m)
    | succ t ih =>
      rw [game.jointState_succ, game.jointState_succ, kronecker_one_mulVec, kronecker_one_mulVec]
      refine congrArg (fun φ => (game.step t *ᵥ φ) x) (funext ?_)
      rintro ⟨y | y, w⟩
      · rw [beside_inl, beside_inl, call t _ (y, m)]
        simp only [ih]
      · rw [beside_inr, beside_inr]
        simp only [ih]
  exact Fintype.sum_equiv ((Equiv.refl _).prodCongr e) _ _ fun z => by rw [← same]; rfl

variable (A : Simulator Q P) (game : QueryAlgorithm (Q ⊕ T) Bool)

/-- An oracle whose memory has a single state is an ordinary oracle. -/
theorem probAgainst_nested_memoryless (F : Op P) (O : Op T) :
    game.probAgainst ((A.withOracle F).beside O) (· = true) =
      game.probAgainst ((nested A (memoryless F)).beside O) (· = true) := by
  have step (s) : ActsOn (stepBeside Unit A s) (fun z : Q × P × A.Memory => (z.1, z.2, ())) (A.step s) :=
    fun ψ z => by simp [stepBeside, mulVec, dotProduct, Fintype.sum_prod_type]
  have query : ActsOn ((1 : Op Q) ⊗ₖ onOuter (F ⊗ₖ (1 : Op Unit))) (fun z : Q × P × A.Memory => (z.1, z.2, ()))
      ((1 : Op Q) ⊗ₖ (F ⊗ₖ (1 : Op A.Memory))) :=
    fun ψ z => by simp [mulVec, dotProduct, Fintype.sum_prod_type, onOuter, Matrix.one_apply]
  have call (t) : ActsOn (nestedCall A (F ⊗ₖ (1 : Op Unit)) t) (fun z => (z.1, z.2, ())) (alternation A.step F t) := by
    induction t with
    | zero => exact alternation_zero (step := A.step) ▸ step 0
    | succ t ih =>
      rw [alternation_succ, ← Matrix.mul_assoc]
      exact ((step _).mul query).mul ih
  exact probAgainst_beside_congr game (Z := nested A (memoryless F)) O (Equiv.prodPUnit _).symm
    (fun _ => by simp [tensor, ket_def]) fun _ => call _

/-- The attacker and the simulator together are one attacker. -/
theorem exists_attacker (S : Simulator P T) : ∃ B : Simulator Q T, B.queries = A.queries * S.queries ∧
    ∀ (game : QueryAlgorithm (Q ⊕ T) Bool) O, game.probAgainst ((B.withOracle O).beside O) (· = true) =
      game.probAgainst ((nested A (S.withOracle O)).beside O) (· = true) := by
  -- The query register of the simulator moves to the front of the memory.
  let move : T × (P × A.Memory) × S.Memory ≃ (P × A.Memory) × T × S.Memory :=
    ⟨fun z => (z.2.1, z.1, z.2.2), fun z => (z.2.1, z.1, z.2.2), fun _ => rfl, fun _ => rfl⟩
  let e := (Equiv.refl Q).prodCongr move
  let inner (U : Op (P × T × S.Memory)) : Op (Q × T × (P × A.Memory) × S.Memory) :=
    ((1 : Op Q) ⊗ₖ onOuter (W := A.Memory) U).submatrix e e
  have inner_mul (U V) : inner (U * V) = inner U * inner V := by
    simp only [inner, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, onOuter_mul]
  have inner_step (s) : IsUnitary (inner (S.step s)) :=
    isUnitary_reindex (isUnitary_one.kronecker (S.step_isUnitary s).onOuter) e
  have inner_query (O : Op T) : inner ((1 : Op P) ⊗ₖ (O ⊗ₖ 1)) = (1 : Op Q) ⊗ₖ (O ⊗ₖ 1) := by
    ext a b
    simp [inner, e, move, onOuter, Matrix.one_apply, Prod.ext_iff]
    grind
  have outer_step (s) := isUnitary_reindex (isUnitary_stepBeside A s) e
  have simulate {t V} (h : Alternates t V) (n) : Alternates (t + n) fun O => inner (alternation S.step O n) * V O := by
    induction n with
    | zero => simpa only [alternation_zero] using! h.const_mul (inner_step 0)
    | succ n ih =>
      simpa only [alternation_succ, inner_mul, inner_query, Matrix.mul_assoc]
        using! ih.query.const_mul (inner_step (n + 1))
  have attack (n) :
      Alternates (n * S.queries) fun O => (nestedCall A (alternation S.step O S.queries) n).submatrix e e := by
    induction n with
    | zero =>
      rw [Nat.zero_mul]
      exact .const (outer_step 0)
    | succ n ih =>
      simpa only [nestedCall, inner, submatrix_mul_equiv, Matrix.mul_assoc, Nat.succ_mul]
        using (simulate ih S.queries).const_mul (outer_step (n + 1))
  obtain ⟨step, unitary, call⟩ := attack A.queries
  have state : IsState (tensor A.start S.start ∘ move) :=
    (normSq_comp_equiv _ _).trans (A.start_isState.tensor S.start_isState)
  refine ⟨⟨(P × A.Memory) × S.Memory, _, state, _, step, unitary⟩, rfl,
    fun game O => probAgainst_beside_congr game O move (fun _ => rfl) fun _ => ?_⟩
  exact (congrArg (ActsOn _ e) (call O)).mp (.submatrix (nestedCall A (alternation S.step O S.queries) A.queries) e)

end QuantumIdealCipher

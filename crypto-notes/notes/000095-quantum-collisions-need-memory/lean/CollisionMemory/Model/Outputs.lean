import CollisionMemory.Statements
import CollisionMemory.Model.QueryStates
import Shared.Probability.Basic
import Shared.Quantum.Mixed.Dilation

/-! # Outputs, acceptance probabilities and reductions -/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset
variable {X X' Y Y' E Out : Type} [Fintype X] [Fintype X'] [Fintype E] [Fintype Out] {d D T S : ℕ}

theorem Computation.degreeIn_state (A : Computation X Y) (t : ℕ) : DegreeIn (fun f : X → Y => f) t (A.state t) := by
  induction t with
  | zero => exact DegreeIn.const (M := Ket (A.Memory × (Fin 1 → A.Entry))) fun z => A.start (z.1, z.2 0)
  | succ t ih =>
    have query : DegreeIn (fun f : X → Y => f) 1 fun f => A.step t * (A.query t).op f :=
      (DegreeIn.sum (s := univ) fun j _ => DegreeIn.entry (table := fun f : X → Y => f) j
        fun y => (A.query t).O j y * (A.query t).P j).map (A.step t * ·) (Matrix.mul_add _)
    exact .pi fun z => ((query.mulVec (ψ := fun f m => A.state t f (m, Fin.init z.2))
      (.pi fun m => ih.apply (m, Fin.init z.2))).apply (z.1, z.2 (Fin.last _))).mono (Nat.add_comm _ _).le

theorem QueryState.degreeIn {G : (X → Y) → Ket E} (h : QueryState d D G) : DegreeIn (fun f : X → Y => f) d G := by
  obtain ⟨A, t, V, ht, -, -, rfl⟩ := h
  exact ((A.degreeIn_state t).map (V *ᵥ ·) (mulVec_add V)).mono ht

section Substitution
variable {L : Type} [Fintype L] [DecidableEq L] [DecidableEq X'] (Q : Query X Y L) (source : X → X') (φ : X → Y' → Y)

theorem Query.op_mul_P (j : X) (f : X → Y) : Q.op f * Q.P j = Q.O j (f j) * Q.P j := by
  rw [Query.op, Finset.sum_mul, sum_eq_single j]
  · rw [Matrix.mul_assoc, (Q.isProjection j).mul_self]
  · intro i _ ne
    rw [Matrix.mul_assoc, Q.orthogonal ne, Matrix.mul_zero]
  · simp

theorem Query.isProjection_sum (s : Finset X) : IsStarProjection (∑ j ∈ s, Q.P j) :=
  ⟨OrthogonalIdempotents.isIdempotentElem_sum ⟨fun j => (Q.isProjection j).isIdempotentElem, fun _ _ => Q.orthogonal⟩,
    isSelfAdjoint_sum s fun j _ => (Q.isProjection j).isSelfAdjoint⟩

/-- The query that asks for `source j` in place of `j`, and applies `φ j` to the answer. -/
def Query.substitute : Query X' Y' L where
  P i := ∑ j ∈ univ.filter fun j => source j = i, Q.P j
  isProjection _ := Q.isProjection_sum _
  sum_eq_one := (sum_fiberwise _ _ _).trans Q.sum_eq_one
  O _ y := Q.op fun j => φ j y
  isUnitary _ _ := Q.isUnitary_op _
  commute _ _ := by simp only [Finset.sum_mul, Finset.mul_sum, Q.op_mul_P, Q.P_mul_op]

theorem Query.op_substitute (z : X' → Y') : (Q.substitute source φ).op z = Q.op fun j => φ j (z (source j)) := by
  refine (sum_congr rfl fun i _ => ?_).trans (sum_fiberwise univ source _)
  simp only [Query.substitute, Finset.mul_sum, Q.op_mul_P]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

end Substitution

/-- If each value of `f` is computed from one value of `z`, then a query to `f` is a query to `z`, on the same memory. -/
theorem QueryState.substitute {G : (X → Y) → Ket E} (h : QueryState d D G) (source : X → X') (φ : X → Y' → Y) :
    QueryState d D fun z : X' → Y' => G fun j => φ j (z (source j)) := by
  have := Classical.decEq X'
  obtain ⟨A, t, V, ht, space, isometry, rfl⟩ := h
  let A' : Computation X' Y' :=
    ⟨A.Memory, A.Entry, A.start, A.start_isState, fun t => (A.query t).substitute source φ, A.step, A.step_isIsometry⟩
  have same (z : X' → Y') (t : ℕ) : A'.state t z = A.state t fun j => φ j (z (source j)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact funext fun x => congrArg₂
        (fun (O : Op A.Memory) (ψ : Ket (A.Memory × (Fin (t + 1) → A.Entry))) =>
          ((A.step t * O) *ᵥ fun m => ψ (m, Fin.init x.2)) (x.1, x.2 (Fin.last _)))
        ((A.query t).op_substitute source φ z) ih
  exact ⟨A', t, V, ht, space, isometry, funext fun z => congrArg (V *ᵥ ·) (same z t).symm⟩

/-- Born's rule, for a measurement that applies an isometry and then measures in the standard basis. -/
theorem Program.prob_eq [DecidableEq E] (P : Program X Y Out) (V : Matrix E (P.Memory × (Fin (P.queries + 1) → P.Entry)) ℂ)
    (out : E → Out) (h : ∀ o, Vᴴ * proj (fun e => out e = o) * V = P.measurement o) (f : X → Y) (event : Out → Prop) :
    P.prob f event = outcomeProb (V *ᵥ P.state P.queries f) fun e => event (out e) := by
  classical
  have each (o : Out) (ψ) : (braket ψ (P.measurement o *ᵥ ψ)).re = outcomeProb (V *ᵥ ψ) fun e => out e = o := by
    rw [outcomeProb_eq_normSq, normSq_projection_mulVec (isProjection_proj _), braket_mulVec_left V, ← h]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  simp only [Program.prob, each]
  rw [outcomeProb_eq, ← sum_fiberwise univ out]
  refine sum_congr rfl fun o _ => ?_
  rw [outcomeProb_eq, ← sum_filter]
  split_ifs with mem
  · exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2, ite_eq_left mem]
  · exact (sum_eq_zero fun e he => by rw [(mem_filter.1 he).2, ite_eq_right mem]).symm

/-- The final measurement may be taken in the standard basis. -/
theorem Program.exists_queryState (P : Program X Y Out) :
    ∃ (E : Type) (_ : Fintype E) (G : (X → Y) → Ket E) (out : E → Out), QueryState P.queries (Fintype.card P.Memory) G ∧
      ∀ f event, P.prob f event = outcomeProb (G f) fun e => event (out e) := by
  have := Classical.decEq Out
  obtain ⟨V, isometry, dilates⟩ := P.isPOVM.exists_isometry
  exact ⟨_, inferInstance, _, Prod.snd, ⟨P.toComputation, P.queries, V, le_rfl, le_rfl, isometry, rfl⟩,
    P.prob_eq V Prod.snd dilates⟩

/-- Conversely, measuring a query state is a program. -/
theorem QueryState.exists_program {G : (X → Y) → Ket E} (h : QueryState d D G) (out : E → Out) :
    ∃ P : Program X Y Out, P.queries ≤ d ∧ Fintype.card P.Memory ≤ D ∧
      ∀ f event, P.prob f event = outcomeProb (G f) fun e => event (out e) := by
  have := Classical.decEq E
  obtain ⟨A, t, V, ht, space, isometry, rfl⟩ := h
  let P : Program X Y Out := ⟨A, t, _, (isPOVM_proj out).conj isometry⟩
  exact ⟨P, ht, space, P.prob_eq V out fun _ => rfl⟩

/-- `a f` is the probability that some algorithm with `T` queries, and space `S` unless `S = T`, accepts `f`. -/
inductive Accepts (T S : ℕ) : ((X → Y) → ℝ) → Prop
  | measure {E : Type} [Fintype E] {G : (X → Y) → Ket E} (final : FinalState T S G) (event : E → Prop) :
    Accepts T S fun f => outcomeProb (G f) event
  | mix {Coins : Type} (μ : Law Coins) {a : Coins → (X → Y) → ℝ} :
    (∀ c, Accepts T S (a c)) → Accepts T S fun f => μ.ex fun c => a c f

theorem Algorithm.Fits.accepts {A : Algorithm X Y Bool} (h : A.Fits T S) : Accepts T S A.acceptance := by
  -- Number the programs that the coins can choose.
  let program := (Law.support A).equivFin.symm
  have sum (φ : Program X Y Bool → ℝ) : ∑ c, φ (program c) = ∑ P ∈ Law.support A, φ P :=
    (program.sum_comp fun P => φ P).trans (sum_coe_sort _ φ)
  let coins := Law.ofFinset univ (fun c => Law.mass A (program c).1) (fun _ _ => Law.mass_nonneg _ _)
    ((sum _).trans (Law.sum_support_mass A))
  rw [show A.acceptance = fun f => coins.ex fun c => (program c).1.prob f (· = true) from
    funext fun f => (Law.ex_eq_sum_support A _).trans (sum _).symm]
  refine .mix coins (a := fun c f => (program c).1.prob f (· = true)) fun c => ?_
  obtain ⟨E, _, G, out, state, prob⟩ := (program c).1.exists_queryState
  simp only [prob]
  exact .measure ⟨_, fun lt => h.2 lt _ (program c).2, state.mono (h.1 _ (program c).2) le_rfl⟩ _

theorem Algorithm.Within.fits {A : Algorithm X Y Out} (h : A.Within T S) : A.Fits T (min S T) :=
  ⟨h.1, fun lt => by rw [show min S T = S by omega]; exact h.2⟩

namespace Accepts
variable {a : (X → Y) → ℝ}

theorem nonneg (h : Accepts T S a) (f : X → Y) : 0 ≤ a f := by
  induction h with
  | measure final event => exact outcomeProb_nonneg _ _
  | mix μ _ ih => exact μ.ex_nonneg _ ih

theorem le_one (h : Accepts T S a) (f : X → Y) : a f ≤ 1 := by
  induction h with
  | measure final event =>
    obtain ⟨D, -, state⟩ := final
    exact (state.isState f).outcomeProb_le_one _
  | mix μ _ ih => exact μ.ex_le_const ih

theorem degreeIn (h : Accepts T S a) : DegreeIn (fun f : X → Y => f) (2 * T) a := by
  induction h with
  | measure final event =>
    obtain ⟨D, -, state⟩ := final
    exact state.degreeIn.outcomeProb event
  | mix μ _ ih => exact DegreeIn.ex μ fun c _ => ih c

theorem substitute (h : Accepts T S a) (source : X → X') (φ : X → Y' → Y) :
    Accepts T S fun z : X' → Y' => a fun j => φ j (z (source j)) := by
  induction h with
  | measure final event =>
    obtain ⟨D, space, state⟩ := final
    exact .measure ⟨D, space, state.substitute source φ⟩ event
  | mix μ _ ih => exact .mix μ ih

end Accepts

/-- The effect of a collision at `(i, j)` on the mean of `a`, summed over the pairs. The terms with `i = j` are zero. -/
def plantedEffect [DecidableEq X] [Fintype Y] [Nonempty Y] (a : (X → Y) → ℝ) : ℝ :=
  ∑ i, ∑ j, (unif (X → Y)).ex fun f => a (Function.update f j (f i)) - a f

end CollisionMemory

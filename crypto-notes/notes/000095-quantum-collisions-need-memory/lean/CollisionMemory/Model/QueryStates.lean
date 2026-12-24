import CollisionMemory.Definitions
import Shared.Quantum.Operators
import Shared.Quantum.Queries.Degree

/-!
# Query states (Section 6.1)

The proof sees an algorithm only through its state `G f`, as a function of the input `f`.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset
variable {X Y L E E' : Type} [Fintype X] [Fintype L] [Fintype E] [Fintype E']

namespace Query
variable [DecidableEq L] (Q : Query X Y L)

theorem sum_mulVec (ψ : Ket L) : ∑ j, Q.P j *ᵥ ψ = ψ := by
  rw [← Matrix.sum_mulVec, Q.sum_eq_one, one_mulVec]

/-- The parts that ask for the different positions make up the whole. -/
theorem sum_normSq (ψ : Ket L) : ∑ j, normSq (Q.P j *ᵥ ψ) = normSq ψ := by
  simp only [normSq_projection_mulVec (Q.isProjection _)]
  rw [← Complex.re_sum, ← braket_sum_right, Q.sum_mulVec, normSq_eq_re]

theorem orthogonal {i j : X} (ne : i ≠ j) : Q.P i * Q.P j = 0 := by
  classical
  refine ext_ket fun a => ?_
  have total := Q.sum_normSq (Q.P j *ᵥ ket a)
  have two := sum_le_sum_of_subset_of_nonneg (subset_univ {i, j})
    fun l _ _ => normSq_nonneg (Q.P l *ᵥ Q.P j *ᵥ ket a)
  rw [total, sum_pair ne, mulVec_mulVec, mulVec_mulVec, (Q.isProjection j).mul_self] at two
  rw [zero_mulVec]
  exact normSq_eq_zero.1 (le_antisymm (by linarith) (normSq_nonneg _))

theorem P_mul_op (j : X) (f : X → Y) : Q.P j * Q.op f = Q.O j (f j) * Q.P j := by
  rw [op, Finset.mul_sum, sum_eq_single j]
  · rw [Q.commute, ← Matrix.mul_assoc, (Q.isProjection j).mul_self]
  · intro i _ ne
    rw [Q.commute, ← Matrix.mul_assoc, Q.orthogonal ne.symm, Matrix.zero_mul]
  · simp

theorem isUnitary_op (f : X → Y) : IsUnitary (Q.op f) := isIsometry_of_normSq fun ψ => by
  rw [← Q.sum_normSq, ← Q.sum_normSq ψ]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_mulVec, P_mul_op, ← mulVec_mulVec, (Q.isUnitary _ _).normSq_mulVec]

end Query

namespace Computation
variable (A : Computation X Y)

theorem state_succ (t : ℕ) (f : X → Y) (m : A.Memory) (record : Fin (t + 1) → A.Entry) (e : A.Entry) :
    A.state (t + 1) f (m, Fin.snoc record e) =
      ((A.step t * (A.query t).op f) *ᵥ fun m' => A.state t f (m', record)) (m, e) := by
  simp [state]

/-- A sum over the memory and the record, with the newest entry split off. -/
theorem sum_succ {R : Type} [AddCommMonoid R] (t : ℕ) (φ : A.Memory × (Fin (t + 2) → A.Entry) → R) :
    ∑ z, φ z = ∑ record, ∑ p : A.Memory × A.Entry, φ (p.1, Fin.snoc record p.2) := by
  rw [sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [← (Fin.snocEquiv fun _ => A.Entry).sum_comp, Fintype.sum_prod_type]
  rfl

theorem isState_state (t : ℕ) (f : X → Y) : IsState (A.state t f) := by
  induction t with
  | zero =>
    exact (normSq_comp_equiv A.start ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) _))).trans A.start_isState
  | succ t ih =>
    rw [IsState, ← ih, normSq, sum_succ, normSq_eq_sum_snd]
    simp only [state_succ]
    exact sum_congr rfl fun record _ => ((A.step_isIsometry t).mul ((A.query t).isUnitary_op f)).normSq_mulVec _

end Computation

/-- `G` is the state of a computation with at most `d` queries and a memory of dimension at most `D`, up to a fixed
isometry. -/
def QueryState (d D : ℕ) (G : (X → Y) → Ket E) : Prop :=
  ∃ (A : Computation X Y) (t : ℕ) (V : Matrix E (A.Memory × (Fin (t + 1) → A.Entry)) ℂ),
    t ≤ d ∧ Fintype.card A.Memory ≤ D ∧ IsIsometry V ∧ G = fun f => V *ᵥ A.state t f

namespace QueryState
variable {d d' D D' : ℕ} {G : (X → Y) → Ket E}

theorem mono (h : QueryState d D G) (hd : d ≤ d') (hD : D ≤ D') : QueryState d' D' G :=
  let ⟨A, t, V, ht, hA, rest⟩ := h
  ⟨A, t, V, ht.trans hd, hA.trans hD, rest⟩

theorem isometry [DecidableEq E] (h : QueryState d D G) {U : Matrix E' E ℂ} (hU : IsIsometry U) :
    QueryState d D fun f => U *ᵥ G f := by
  obtain ⟨A, t, V, ht, hA, hV, rfl⟩ := h
  exact ⟨A, t, U * V, ht, hA, hU.mul hV, by simp only [mulVec_mulVec, Matrix.mul_assoc]⟩

theorem isState (h : QueryState d D G) (f : X → Y) : IsState (G f) := by
  obtain ⟨A, t, V, -, -, hV, rfl⟩ := h
  exact hV.isState_mulVec (A.isState_state t f)

end QueryState

/-- The final state of an algorithm as in Theorem 3.3: `T` queries, and space `S` unless `S = T`. -/
def FinalState (T S : ℕ) (G : (X → Y) → Ket E) : Prop := ∃ D, (S < T → D ≤ 2 ^ S) ∧ QueryState T D G

/-- The state after a segment `U`, which acts on the memory `L` and leaves the earlier record `E` alone. -/
def extend {I O : Type} (U : I → Matrix O L ℂ) (G : I → Ket (L × E)) : I → Ket (O × E) :=
  fun f p => ∑ a, U f p.1 a * G f (a, p.2)

end CollisionMemory

import QuantumSponge.Definitions.Model
import Shared.Quantum.Algorithms.Implementation

/-! # Running a query algorithm against a party

An algorithm that was written for an oracle without a memory can be run against any party, such as a simulator. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker
variable {K F V W M M' : Type}

/-- Brings the part `F` of the register `V` next to a memory. -/
def nextToMemory (wires : V ≃ F × W) (M : Type) : V × M ≃ (F × M) × W where
  toFun x := (((wires x.1).1, x.2), (wires x.1).2)
  invFun y := (wires.symm (y.1.1, y.2), y.1.2)
  left_inv x := by simp
  right_inv y := by simp

/-- The call `C`, made on the part `F` of the register `V`. -/
def wired [DecidableEq W] (wires : V ≃ F × W) (C : Matrix (F × M') (F × M) ℂ) : Matrix (V × M') (V × M) ℂ :=
  (C ⊗ₖ (1 : Op W)).submatrix (nextToMemory wires M') (nextToMemory wires M)

theorem wired_mulVec [Fintype F] [Fintype V] [Fintype W] [DecidableEq W] [Fintype M] (wires : V ≃ F × W)
    (C : Matrix (F × M') (F × M) ℂ) (ψ : Ket (V × M)) (x : V × M') :
    (wired wires C *ᵥ ψ) x = (C *ᵥ fun y => ψ (wires.symm (y.1, (wires x.1).2), y.2)) ((wires x.1).1, x.2) := by
  rw [wired, submatrix_mulVec_equiv, Function.comp_apply, kronecker_one_mulVec]
  rfl

/-- A sequence of unitaries on the register `V` and of queries, each on some part `F` of it. -/
inductive Script (F V : Type) [Fintype V] [DecidableEq V] : Type 1
  | stop : Script F V
  | unitary (U : Op V) (isUnitary : IsUnitary U) (rest : Script F V) : Script F V
  | query {W : Type} [Fintype W] [DecidableEq W] (wires : V ≃ F × W) (rest : Script F V) : Script F V

namespace Script
variable [Fintype V] [DecidableEq V]

def queries : Script F V → ℕ
  | stop => 0
  | unitary _ _ rest => rest.queries
  | @query _ _ _ _ _ _ _ _ rest => rest.queries + 1

/-- The number of calls that the party has answered afterwards, if it had answered `t` before. -/
def after : Script F V → ℕ → ℕ
  | stop, t => t
  | unitary _ _ rest, t => rest.after t
  | @query _ _ _ _ _ _ _ _ rest, t => rest.after (t + 1)

theorem after_eq (P : Script F V) : ∀ t, P.after t = t + P.queries := by
  induction P with
  | stop => exact fun _ => rfl
  | unitary _ _ rest ih => exact ih
  | query _ rest ih => exact fun t => (ih (t + 1)).trans (Nat.add_right_comm _ _ _)

/-- What the script does with the oracle `O`. -/
def op (O : Op F) : Script F V → Op V
  | stop => 1
  | unitary U _ rest => rest.op O * U
  | @query _ _ _ _ W _ _ wires rest => rest.op O * (O ⊗ₖ (1 : Op W)).submatrix wires wires

/-- What it does when the party `S` answers its queries. -/
def run (S : Party K F) (k : K) : ∀ (P : Script F V) (t : ℕ), Matrix (V × S.Memory (P.after t)) (V × S.Memory t) ℂ
  | stop, t => (1 : Op (V × S.Memory t))
  | unitary U _ rest, t => (rest.run S k t * U ⊗ₖ (1 : Op (S.Memory t)) :)
  | @query _ _ _ _ _ _ _ wires rest, t => (rest.run S k (t + 1) * wired wires (S.call k t) :)

theorem run_memoryless (O : K → Op F) (k : K) (P : Script F V) :
    ∀ t, P.run (.fixed () fun k _ => O k ⊗ₖ (1 : Op Unit)) k t = P.op (O k) ⊗ₖ (1 : Op Unit) := by
  have step {A B : Op (V × Unit)} {A' B' : Op V} (hA : A = A' ⊗ₖ (1 : Op Unit)) (hB : B = B' ⊗ₖ (1 : Op Unit)) :
      A * B = (A' * B') ⊗ₖ (1 : Op Unit) := by rw [hA, hB, ← mul_kronecker_mul, mul_one]
  induction P with
  | stop => exact fun _ => (one_kronecker_one (m := V) (n := Unit) (α := ℂ)).symm
  | unitary U _ rest ih => exact fun t => step (ih t) rfl
  | @query W _ _ wires rest ih =>
    have call : wired wires (O k ⊗ₖ (1 : Op Unit)) = (O k ⊗ₖ (1 : Op W)).submatrix wires wires ⊗ₖ (1 : Op Unit) := by
      ext x y
      exact mul_right_comm _ _ _
    exact fun t => step (ih (t + 1)) call

/-- If each call takes `n` queries to the party's own oracle, the whole run takes `n` times as many as the script. -/
theorem queryImplements_run {J R : Type} [Fintype R] [Fintype F] {S : Party K F} {k : J → K} {O : J → Op R} {n : ℕ}
    (P : Script F V) : ∀ t, (∀ s < P.after t, QueryImplements O (fun j => S.call (k j) s) n) →
      QueryImplements O (fun j => P.run S (k j) t) (n * P.queries) := by
  induction P with
  | stop => exact fun t _ => QueryImplements.const (isUnitary_one (ι := V × S.Memory t))
  | unitary U hU rest ih => exact fun t h => (ih t h).mul_const (IsIsometry.kronecker hU (isUnitary_one (ι := S.Memory t)))
  | @query W _ _ wires rest ih =>
    intro t h
    have now : t < rest.after (t + 1) := by rw [after_eq]; omega
    exact (ih (t + 1) h).mul (((h t now).kronecker_one W).submatrix (nextToMemory wires _) (nextToMemory wires _))

variable [Fintype W] [DecidableEq W]

/-- `n` queries, followed in turn by `U 0`, `U 1`, and so on. -/
def alternate (wires : V ≃ F × W) : ℕ → ∀ U : ℕ → Op V, (∀ s, IsUnitary (U s)) → Script F V
  | 0, _, _ => stop
  | n + 1, U, hU => query wires (unitary (U 0) (hU 0) (alternate wires n (fun s => U (1 + s)) fun _ => hU _))

theorem queries_alternate (wires : V ≃ F × W) (n : ℕ) : ∀ U hU, (alternate wires n U hU).queries = n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ _ => congrArg (· + 1) (ih _ _)

theorem op_alternate (wires : V ≃ F × W) (O : Op F) (n : ℕ) :
    ∀ U hU, (alternate wires n U hU).op O = evolve (fun s => U s * (O ⊗ₖ (1 : Op W)).submatrix wires wires) n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro U hU
    rw [alternate, op, op, ih, add_comm n 1, evolve_add, evolve_succ, evolve_zero, mul_one, mul_assoc]

end Script

end QuantumSponge

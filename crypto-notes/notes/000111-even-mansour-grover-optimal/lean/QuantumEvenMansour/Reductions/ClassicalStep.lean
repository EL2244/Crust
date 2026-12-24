import QuantumEvenMansour.Basic.Points
import QuantumEvenMansour.Reductions.Fourier
import QuantumEvenMansour.Reductions.Outcomes

/-! # One step of an algorithm with classical queries, with its measurement deferred

A register `γ` holds all earlier questions and answers. A step copies the question into it, makes the query, adds the answer
to it, and applies the algorithm's unitary. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Matrix Shared.Quantum
open scoped Kronecker
variable {n r : ℕ} {γ W : Type}

theorem oracle_mulVec [Fintype W] [DecidableEq W] (P : Fin r → Perm (Block n)) (v : Ket (QueryRegister n r × W)) :
    oracle P ⊗ₖ (1 : Op W) *ᵥ v = fun b => v ((b.1.1, b.1.2 - answer P b.1.1), b.2) :=
  funext fun b => (kronecker_one_mulVec _ v b).trans (standardOracle_mulVec _ _ b.1)

/-- A classical question, or `none` for a superposition query. -/
abbrev Question (n : ℕ) : Type := Option (Bool × Block n)

/-- All registers but the response register: the history, the question, the queried point and the workspace. -/
abbrev Asked (n r : ℕ) (γ W : Type) : Type := (γ × Question n) × Point (Fin r) (Block n) × W

instance [Fintype γ] [Fintype W] : Fintype (Asked n r γ W) := instFintypeProd _ _

/-- What the query adds to the response register. -/
def response (P : Fin r → Perm (Block n)) (i : Asked n r γ W) : Block n := if i.1.2 = none then answer P i.2.1 else 0

/-- Separates the history, which now ends with an answer, from the algorithm's own registers. -/
def regroup : ((γ × Question n) × Block n) × QueryRegister n r × W ≃ (Asked n r γ W × Block n) × Block n where
  toFun p := (((p.1.1, p.2.1.1, p.2.2), p.2.1.2), p.1.2)
  invFun z := ((z.1.1.1, z.2), (z.1.1.2.1, z.1.2), z.1.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : Q1Algorithm (QueryRegister n r) (Bool × Block n) (Block n))

/-- The basis state before the question was copied. -/
def unasked (z : Asked n r γ W × Block n) : γ × QueryRegister n r × W := (z.1.1.1, (z.1.2.1, z.2), z.1.2.2)

/-- The copy of the question is right. -/
abbrev Copied (z : Asked n r γ A.Work × Block n) : Prop := A.ask (unasked z).2 = z.1.1.2

theorem Copied.once (z z' : Asked n r γ A.Work × Block n) (h : Copied A z) (h' : Copied A z')
    (same : unasked z = unasked z') : z = z' := by
  have question : z.1.1.2 = z'.1.1.2 := h.symm.trans ((congrArg (fun b => A.ask b.2) same).trans h')
  exact congrArg₂ (fun (b : γ × QueryRegister n r × A.Work) (a : Question n) => (((b.1, a), b.2.1.1, b.2.2), b.2.1.2))
    same question

/-- On each history that is `possible`, these operations amount to the algorithm's next step. -/
theorem deferred_step (P : Fin r → Perm (Block n)) (t : ℕ) (v : Ket (γ × QueryRegister n r × A.Work))
    (h : (γ × Question n) × Block n) (possible : Prop) [Decidable possible] {u : Ket (QueryRegister n r × A.Work)}
    (hu : ∀ b, u b =
      if possible then shift (response P) (fun z => if Copied A z then v (unasked z) else 0) (regroup (h, b)).1 else 0) :
    A.step t (h.1.2.map fun _ => h.2) *ᵥ u =
      if possible then next A (oracle P) t h.1.2 h.2 (fun b => v (h.1.1, b)) else 0 := by
  obtain ⟨⟨g, a⟩, y⟩ := h
  by_cases hp : possible
  · have project : (proj (A.ask · = a) *ᵥ fun b => v (g, b)) = fun b => if A.ask b = a then v (g, b) else 0 :=
      funext fun b => proj_mulVec _ _ b
    rw [ite_eq_left hp, show u = _ from funext fun b => (hu b).trans (ite_eq_left hp)]
    cases a with
    | none => simp only [next, project, oracle_mulVec]; rfl
    | some x =>
      simp only [next, project]
      exact congrArg (A.step t (some y) *ᵥ ·) (funext fun b => by simp [shift, response, regroup, Copied, unasked])
  · rw [ite_eq_right hp, show u = 0 from funext fun b => (hu b).trans (ite_eq_right hp), mulVec_zero]

end QuantumEvenMansour.Reduction

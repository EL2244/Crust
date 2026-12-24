import Foundations.Notions.Statement

/-! # Circuits with oracle gates -/

noncomputable section
namespace Notions
open Crypto Fin

/-- Circuits that may contain oracle gates. Such a gate reads a query on the wires `q`, outputs bit `j` of the
answer, and is counted as a single gate. -/
inductive OracleCircuit (ι Q R : Type) : ℕ → Type
  | nil : OracleCircuit ι Q R 0
  | gate {s : ℕ} (C : OracleCircuit ι Q R s) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Wire ι s) :
      OracleCircuit ι Q R (s + 1)
  | query {s : ℕ} (C : OracleCircuit ι Q R s) (q : Q → Wire ι s) (j : R) : OracleCircuit ι Q R (s + 1)

/-- The gate values on input `x` when the oracle is `O`. -/
def OracleCircuit.gates {ι Q R : Type} (O : Bits Q → Bits R) (x : Bits ι) :
    {s : ℕ} → OracleCircuit ι Q R s → Bits (Fin s)
  | _, .nil => nofun
  | _, .gate C op a b => snoc (C.gates O x) (op (a.val x (C.gates O x)) (b.val x (C.gates O x)))
  | _, .query C q j => snoc (C.gates O x) (O (fun i => (q i).val x (C.gates O x)) j)

/-- Some oracle circuit of at most `S` gates computes `A`. -/
def HasOracleCircuit {ι κ Q R : Type} (A : (Bits Q → Bits R) → Bits ι → Bits κ) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ (C : OracleCircuit ι Q R s) (out : κ → Wire ι s), ∀ O x k, A O x k = (out k).val x (C.gates O x)

end Notions

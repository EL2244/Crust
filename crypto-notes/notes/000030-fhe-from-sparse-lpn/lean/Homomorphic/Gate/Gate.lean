import Homomorphic.Tables.Table
import Homomorphic.Voting.Unreliable

/-!
# An unreliable gate (Construction 8.1)

A gate multiplies under a long key, for which the weight of a product is normal. It then changes to shorter and shorter keys, and
reduces the weight each time. The stages have the shapes `D 0, …, D I` in the order in which they are used, so `D I` is the shape of
the inputs and of the output. (The paper numbers them the other way round.)
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography

/-- The terms of a product of two linear ciphertexts. A factor is a variable, or `none` for the constant 1. -/
abbrev Monomial (D : Shape) : Type := Option (Variable D) × Option (Variable D)

/-- The vector `(v', y') ⊗ (v'', y'')`. -/
def tensor {ι : Type} (v' : ι → F2) (y' : F2) (v'' : ι → F2) (y'' : F2) : Option ι × Option ι → F2 :=
  fun p => p.1.elim y' v' * p.2.elim y'' v''

/-- **Equation (8.3).** Write `g` as a polynomial, put in the two ciphertexts, and expand. -/
def expand {D : Shape} (g : F2 → F2 → F2) (c' c'' : Light D) : Monomial D → F2 := fun p =>
  g 0 0 * tensor 0 1 0 1 p + (g 0 0 + g 1 0) * tensor (vector c') c'.2 0 1 p + (g 0 0 + g 0 1) * tensor 0 1 (vector c'') c''.2 p +
    (g 0 0 + g 1 0 + g 0 1 + g 1 1) * tensor (vector c') c'.2 (vector c'') c''.2 p

/-- The keys of the stages. -/
abbrev GateSecret (D : ℕ → Shape) (I : ℕ) : Type := Key (D 0) × ∀ i : Fin I, Key (D (i + 1))

/-- The tables of the stages. -/
abbrev GateTables (D : ℕ → Shape) (I : ℕ) : Type :=
  Table (D 0) (Monomial (D I)) × ∀ i : Fin I, Table (D (i + 1)) (Variable (D i))

variable {D : ℕ → Shape} {I : ℕ}

/-- The key of stage `j`. -/
def stageKey (σ : GateSecret D I) (j : ℕ) (le : j ≤ I) : Key (D j) :=
  scan (X := fun j => Key (D j)) (fun i _ => σ.2 i) σ.1 j le

/-- The first table encrypts the products of bits of the input keys, and each later one encrypts the key before it. -/
def gateTables (s' s'' : Key (D I)) (σ : GateSecret D I) : Law (GateTables D I) :=
  (table σ.1 (tensor s' 1 s'' 1)).prod (Law.pi fun i : Fin I => table (σ.2 i) (stageKey σ i i.2.le))

/-- Multiply with the first table, and change the key with each of the others. -/
def gate (T : GateTables D I) (g : F2 → F2 → F2) (c' c'' : Light (D I)) : Light (D I) :=
  scan (X := fun j => Light (D j)) (fun i c => combine (T.2 i) (vector c) c.2) (combine T.1 (expand g c' c'') 0) I le_rfl

/-- Encryption with an unreliable gate, from sparse LPN. The sender is given a table of zeros. -/
def sparseGate (D : ℕ → Shape) (I : ℕ) :
    Unreliable (Key (D I)) (Light (D I)) (Table (D I) (Fin (D I).L)) (GateSecret D I) (GateTables D I) where
  value := value
  const b := (fun _ _ => none, b)
  publish s := table s 0
  encrypt := encrypt
  outKey σ := stageKey σ I le_rfl
  tables := gateTables
  gate := gate

end Homomorphic

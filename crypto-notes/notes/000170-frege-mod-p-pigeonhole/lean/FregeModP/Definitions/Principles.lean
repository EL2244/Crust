import Mathlib
import Shared.ProofSystems.CNF
/-! # The pigeonhole principles (Section 6.2) and the counting principles (Section 12.1) -/
noncomputable section
namespace FregeModP
open ProofSystems Finset
variable {V ι : Type}

/-- One clause says that some variable of `S` is true. -/
def atLeastOne (S : Finset V) : CNF V := [S.toList.map fun v => (v, true)]

/-- For each two variables of `S`, a clause says that one of them is false. -/
def atMostOne (S : Finset V) : CNF V := S.offDiag.toList.map fun (v, w) => [(v, false), (w, false)]

/-- The clauses of all the `Φ i` together. -/
def forEach [Fintype ι] (Φ : ι → CNF V) : CNF V := univ.toList.flatMap Φ

/-- The cell `(i, j)` of the `m` by `n` board. As a variable, it says that pigeon `i` sits in hole `j`. -/
abbrev Cell (m n : ℕ) := Fin m × Fin n

def row {m n : ℕ} (i : Fin m) : Finset (Cell m n) := {e | e.1 = i}

def column {m n : ℕ} (j : Fin n) : Finset (Cell m n) := {e | e.2 = j}

/-- Each of `m` pigeons sits in one of `n` holes, and no hole has two pigeons. -/
def PHP (m n : ℕ) : CNF (Cell m n) :=
  (forEach fun i => atLeastOne (row i)) ++ forEach fun j => atMostOne (column j)

/-- In addition, no pigeon sits in two holes. -/
def FPHP (m n : ℕ) : CNF (Cell m n) := PHP m n ++ forEach fun i => atMostOne (row i)

/-- In addition, no hole is empty. -/
def ontoFPHP (m n : ℕ) : CNF (Cell m n) := FPHP m n ++ forEach fun j => atLeastOne (column j)

/-- The sets of `q` among `N` points. -/
abbrev Block (q N : ℕ) : Type := Set.powersetCard (Fin N) q

/-- `N` points are split into blocks of `q`: each point lies in exactly one of the blocks whose variable is true. -/
def Count (q N : ℕ) : CNF (Block q N) :=
  forEach fun z : Fin N => atLeastOne {A | z ∈ A.1} ++ atMostOne {A | z ∈ A.1}

end FregeModP

import Shared.Cryptography.Indist

/-!
# Garbled gates (Construction 10.5 and Lemma 10.6(a))

This is Yao's scheme with select bits. A circuit has a public wiring and secret truth tables. It has no inputs: an input
bit is a *source*, which is a gate with a constant table whose rows are not masked. The paper's public inputs are not
needed, since each garbled gate depends on only one table.
-/

noncomputable section
namespace PathHiding.Garbling
open Complexity Cryptography

/-- A select bit and a key. -/
abbrev Label (N : ℕ) : Type := F2 × Str N

/-- A row of a gate's table has a bit for each of the two sides. -/
abbrev Row : Type := F2 → F2

/-- The coins of a gate are a permute bit, and a key for each select bit. -/
abbrev GateSecret (N : ℕ) : Type := F2 × (F2 → Str N)

/-- Four masked labels, and the permute bit if the gate is an output. -/
abbrev GarbledGate (N : ℕ) : Type := (Row → Label N) × F2

/-- The one-time pads that one key gives to one gate, for each row and side. -/
abbrev Pads (N : ℕ) : Type := Row → F2 → Label N

/-- A gate's two predecessors, a bit that is 1 unless it is a source, and a bit that is 1 if it is an output. -/
abbrev Wiring (Γ : Type) : Type := (F2 → Γ) × F2 × F2

variable {Γ : Type} {N : ℕ}

/-- The label that stands for the value `b`. -/
def label (σ : GateSecret N) (b : F2) : Label N := (σ.1 + b, σ.2 (σ.1 + b))

/-- The mask on a row, made of pads from the two sides. -/
def mask (wi : Wiring Γ) (p : F2 → Pads N) (row : Row) : Label N :=
  if wi.2.1 = 1 then ∑ side, p side row side else 0

/-- Garbles the gate `g`, given the pads `p v α` that belong to the select bit `α` of the gate `v`. -/
def garbleWith (p : Γ → F2 → Pads N) (ω : Γ → GateSecret N) (g : Γ) (wi : Wiring Γ) (table : Row → F2) : GarbledGate N :=
  (fun row => label (ω g) (table fun side => (ω (wi.1 side)).1 + row side) +
      mask wi (fun side => p (wi.1 side) (row side)) row,
    if wi.2.2 = 1 then (ω g).1 else 0)

variable (pad : Str N → Γ → Pads N)

/-- The pads come from the keys, through the generator `pad`. -/
def garbleGate (ω : Γ → GateSecret N) (g : Γ) (wi : Wiring Γ) (table : Row → F2) : GarbledGate N :=
  garbleWith (fun v α => pad ((ω v).2 α) g) ω g wi table

variable (wiring : Γ → Wiring Γ)

def garble (table : Γ → Row → F2) (ω : Γ → GateSecret N) : Γ → GarbledGate N :=
  fun g => garbleGate pad ω g (wiring g) (table g)

/-- One round of evaluation. Each gate decrypts the row that the labels of its predecessors select. -/
def decryptRows (W : Γ → GarbledGate N) (labels : Γ → Label N) : Γ → Label N := fun g =>
  let row : Row := fun side => (labels ((wiring g).1 side)).1
  (W g).1 row + mask (wiring g) (fun side => pad (labels ((wiring g).1 side)).2 g) row

/-- The value that the evaluator finds at the gate `g` after `n` rounds. -/
def readGate (n : ℕ) (W : Γ → GarbledGate N) (g : Γ) : F2 := ((decryptRows pad wiring W)^[n] 0 g).1 + (W g).2

/-- The circuit has no cycles, and its depth is below `n`. -/
structure Ranked (rank : Γ → ℕ) (n : ℕ) : Prop where
  lt : ∀ g, rank g < n
  predecessor : ∀ g, (wiring g).2.1 = 1 → ∀ side, rank ((wiring g).1 side) < rank g

/-- `ν` lists the values of the gates. A source has its value in every row. -/
def HasValues (table : Γ → Row → F2) (ν : Γ → F2) : Prop :=
  ∀ g (a : Row), ((wiring g).2.1 = 1 → ∀ side, a side = ν ((wiring g).1 side)) → table g a = ν g

variable {pad wiring} {table : Γ → Row → F2} {ν : Γ → F2} {rank : Γ → ℕ} {n : ℕ}

/-- After `m` rounds, the evaluator holds the label of the true value at every gate of rank below `m`. -/
theorem iterate_decryptRows (ranked : Ranked wiring rank n) (values : HasValues wiring table ν) (ω : Γ → GateSecret N)
    (m : ℕ) (g : Γ) (low : rank g < m) :
    (decryptRows pad wiring (garble pad wiring table ω))^[m] 0 g = label (ω g) (ν g) := by
  induction m generalizing g with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize (decryptRows pad wiring (garble pad wiring table ω))^[m] 0 = labels at ih
    have known (inner : (wiring g).2.1 = 1) (side : F2) :=
      ih ((wiring g).1 side) (by have := ranked.predecessor g inner side; omega)
    simp only [decryptRows, garble, garbleGate, garbleWith]
    rw [values g _ fun inner side => by rw [known inner]; exact LinearBits.add_add_cancel_left _ _]
    by_cases inner : (wiring g).2.1 = 1
    · simp only [known inner]
      exact LinearBits.add_add_cancel_right _ _
    · simp only [mask, ite_eq_right inner, add_zero]

/-- **Lemma 10.6(a).** The evaluator finds the value of every output. -/
theorem readGate_garble (ranked : Ranked wiring rank n) (values : HasValues wiring table ν) (ω : Γ → GateSecret N) {g : Γ}
    (output : (wiring g).2.2 = 1) : readGate pad wiring n (garble pad wiring table ω) g = ν g := by
  rw [readGate, iterate_decryptRows ranked values ω n g (ranked.lt g),
    show (garble pad wiring table ω g).2 = (ω g).1 from ite_eq_left output]
  exact LinearBits.add_add_cancel_middle _ _

end PathHiding.Garbling

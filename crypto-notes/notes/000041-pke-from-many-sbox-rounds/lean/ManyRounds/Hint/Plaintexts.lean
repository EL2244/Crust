import ManyRounds.Cipher.Rounds
import ManyRounds.Hint.Parameters

/-! # The plaintexts that we can select

The receiver will know each S-box only on a sparse set of inputs. So we keep only the plaintexts that stay inside these
sets, and that have zeros in three special columns in every round. Because of the zeros, all of them together use just
one position in each line of an S-box that a special column feeds. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ}

/-! ## Special columns and spare cells -/

def Special (c : Fin D) : Prop := c.val < 3

/-- All halves that come from special columns are 0. This is so if the special columns were 0 in the previous round. -/
def Allowed {K : Type} [Field K] (x : State D K) : Prop := ∀ β s, Special (β s) → x β s = 0

/-- No special column feeds the cell, so every input is allowed there. -/
def Unrestricted (β : Cell D) : Prop := ∀ s, ¬Special (β s)

/-- Two special columns other than c. -/
def partner (c : Fin D) : Fin 2 → Fin D :=
  if h : ∃ ν : Fin 2 → Fin D, Injective ν ∧ ∀ k, Special (ν k) ∧ ν k ≠ c then h.choose else fun _ => c

/-- Four unrestricted cells of the column c in round j. -/
def Design.spare (C : Design D u) (j : ℕ) (c : Fin D) : Fin 4 → Cell D :=
  if h : ∃ β : Fin 4 → Cell D, Injective β ∧ ∀ k, C.column j (β k) = c ∧ Unrestricted (β k) then h.choose
  else fun _ _ => c

/-! ## Requests -/

/-- A request for a plaintext that enters some round with the given values in the given columns. -/
structure Request (C : Design D u) where
  columns : Finset (Fin D)
  values : State D C.K

variable {C : Design D u}

def Request.Valid (ρ : Request C) : Prop := #ρ.columns ≤ 4 ∧ Allowed ρ.values

def Request.MetBy (ρ : Request C) (j : ℕ) (x : State D C.K) : Prop := ∀ β, C.column j β ∈ ρ.columns → x β = ρ.values β

variable (kept : ℕ → Finset (Word C.K)) (probes : ℕ → Finset (Word C.K × Word C.K)) (key : C.Key R)

/-- In round j, the state x uses only the S-box inputs `kept j`, and its special columns are 0. -/
def Retained (j : ℕ) (x : State D C.K) : Prop := ∀ β, x β ∈ kept j ∧ (Special (C.column j β) → x β = 0)

/-- The plaintext p has been retained in all rounds before j. -/
def Alive (j : ℕ) (p : State D C.K) : Prop := Allowed p ∧ ∀ i < j, Retained kept i (key.state i p)

/-- The plaintexts that serve a request in round j. -/
def candidates (j : ℕ) (ρ : Request C) : Finset (State D C.K) :=
  univ.filter fun p => Alive kept key j p ∧ ρ.MetBy j (key.state j p)

/-! ## Covered plaintexts

The inputs that are not allowed can't be asked about. The receiver learns some of those entries by being shown a
plaintext that uses them. -/

/-- A state of round j with one word in each of the columns that feed β. For a uniform pair of words, the input of β in
the next round is uniform. -/
def Design.probe (C : Design D u) (j : ℕ) (β : Cell D) (a : Word C.K × Word C.K) : State D C.K :=
  update (Pi.single (C.spare j (β 1) 0) a.2) (C.spare j (β 0) 0) a.1

/-- From round j + 2 on, the plaintext p uses only entries that some probe reaches. -/
def Covered (j : ℕ) (p : State D C.K) : Prop :=
  ∀ i, j < i → i < R → ∀ β, ∃ a ∈ probes i, key.state (i + 1) p β = C.round i (key.layer i) (C.probe i β a) β

/-- Every request has so many candidates that a pool is expected to hold N of them. -/
def Plentiful : Prop := ∀ j < R, ∀ ρ : Request C, ρ.Valid →
  4 ^ u * Fintype.card (State D C.K) ≤ poolSize R D u * #(candidates kept key j ρ)

/-- For every request, λ among `repeats` candidates are expected to be covered. -/
def OftenCovered : Prop := ∀ j < R, ∀ ρ : Request C, ρ.Valid →
  seedLength R D u * #(candidates kept key j ρ) ≤
    repeats R D u j * #((candidates kept key j ρ).filter (Covered probes key j))

end ManyRounds

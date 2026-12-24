import ManyRounds.Hint.Questions

/-! # Masks, companions, references and probes

Stage j selects a number of plaintexts, each from a pool of its own.

* A **masking** plaintext has the input of a question in the column c. Its ciphertext is never shown.
* Its **companions** use the same entries of round j + 1 as it does, except in the target.
* A **reference** uses the same entry of the target, if the answer is yes.
* A **probe** reveals one entry of round j + 1, so that ciphertexts of the earlier stages can be decrypted.

A position consists of two words. One goes in the special column and selects the position in the line, as in the paper.
The other goes in a spare cell of c and shifts the line, for masks and references alike. This leaves the answer as it
is, and it makes the entry of the target uniform. So we need only bound the number of questions on a line, and not
the number of all plaintexts that use it (Lemma 9.4). -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u}

/-- The first member of the pool that lies in X, or 0 if there is none. -/
def pick {α : Type} [Zero α] {n : ℕ} (X : Finset α) (pool : Fin n → α) : α :=
  if h : ∃ k, pool k ∈ X ∧ ∀ l < k, pool l ∉ X then pool h.choose else 0

/-- The input b of the column c, at the position w. -/
def Test.place {n : ℕ} (τ : Test D n) (j : ℕ) (w : Word C.K × Word C.K) (b : State D C.K) : State D C.K :=
  b + Pi.single (τ.shiftCell C j) w.1 + Pi.single (C.spare j τ.partner 0) w.2

/-- The input of a spare cell of the column ν that leaves its halves s as they are and changes the others. -/
def Design.Key.oneSided (key : C.Key R) (j : ℕ) (ν : Fin D) (s : Fin 2) : Word C.K :=
  (key.layer j (C.spare j ν 1)).1.symm fun s' => if s' = s then 0 else 1

/-- Each bit of a seed is spread over 3λ groups of masks. -/
abbrev Copy (R D u j : ℕ) : Type := Fin (seedLength R D u) × Fin (3 * seedLength R D u) × Fin (repeats R D u j)

/-- Each test and copy has its own positions. -/
abbrev Position (R D u j : ℕ) : Type := Test D (seedLength R D u) × Copy R D u j × Fin (numPositions R D u j)

namespace Lists
variable (L : Lists C R) (j : ℕ)

abbrev Mask : Type := L.Question j × Copy R D u j

/-- The reasons for showing ciphertexts to the receiver. -/
inductive Shown : Type
  | companion (m : L.Mask j) (β : Cell D)
  | reference (π : Position R D u j) (a : Word C.K) (listed : a ∈ L.references π.1.list)
  | probe (β : Cell D) (a : Word C.K × Word C.K) (listed : a ∈ L.probes j)

variable {L j} in
def Shown.code : L.Shown j → L.Mask j × Cell D ⊕ Position R D u j × Word C.K ⊕ Cell D × Word C.K × Word C.K
  | .companion m β => .inl (m, β)
  | .reference π a _ => .inr (.inl (π, a))
  | .probe β a _ => .inr (.inr (β, a))

theorem Shown.code_injective : Injective (Shown.code (L := L) (j := j)) := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

instance : Fintype (L.Shown j) := @Fintype.ofFinite _ (Finite.of_injective _ (Shown.code_injective L j))

/-- The plaintexts that stage j selects: the masks, and a batch for each reason to show one. -/
abbrev Slot : Type := L.Mask j ⊕ L.Shown j × Fin (repeats R D u j)

abbrev Pools : Type := L.Slot j → Fin (poolSize R D u) → State D C.K

/-- The position that each mask chooses, and the two words of each position. These too are drawn and then fixed. -/
abbrev Placement : Type := (L.Mask j → Fin (numPositions R D u j)) × (Position R D u j → Word C.K × Word C.K)

namespace Placement
variable {L j} (P : L.Placement j) (key : C.Key R) (pools : L.Pools j)

def position (m : L.Mask j) : Position R D u j := (m.1.test, m.2, P.1 m)

/-- The request for the input b at the position π. -/
def requestAt (π : Position R D u j) (b : State D C.K) : Request C :=
  ⟨{π.1.column, π.1.partner}, π.1.place j (P.2 π) b⟩

def mask (m : L.Mask j) : State D C.K :=
  pick (candidates L.kept key j (P.requestAt (P.position m) m.1.input)) (pools (.inl m))

/-- What the companion for the cell β has in the columns c and ν. It must not use the mask's entry of the target. If β
needs the halves of ν that select the position, we move to the line of the reference 0. Otherwise we change those
halves. -/
def detour (m : L.Mask j) (β : Cell D) : State D C.K :=
  let τ := m.1.test
  if β (τ.half + 1) = τ.partner then τ.place j (P.2 (P.position m)) 0
  else τ.place j (P.2 (P.position m)) m.1.input + Pi.single (C.spare j τ.partner 1) (key.oneSided j τ.partner τ.half)

def request : L.Slot j → Request C
  | .inl m => P.requestAt (P.position m) m.1.input
  | .inr (.companion m β, _) => ⟨{m.1.test.column, m.1.test.partner, β 0, β 1}, fun γ =>
      if C.column j γ = m.1.test.column ∨ C.column j γ = m.1.test.partner then P.detour key m β γ
      else key.state j (P.mask key pools m) γ⟩
  | .inr (.reference π a _, _) => P.requestAt π (Pi.single (C.spare j π.1.column 0) a)
  | .inr (.probe β a _, _) => ⟨{β 0, β 1}, C.probe j β a⟩

def selected (σ : L.Slot j) : State D C.K := pick (candidates L.kept key j (P.request key pools σ)) (pools σ)

theorem selected_mask (m : L.Mask j) : P.selected key pools (.inl m) = P.mask key pools m := rfl

/-- The pools provide what the stage needs. -/
structure Served : Prop where
  found : ∀ σ, ∃ k, pools σ k ∈ candidates L.kept key j (P.request key pools σ)
  /-- Every batch has a covered member. -/
  batch : ∀ reason, ∃ i, Covered L.probes key j (P.selected key pools (.inr (reason, i)))
  /-- So does every group of masks. -/
  group : ∀ e k g, ∃ i, Covered L.probes key j (P.mask key pools (e, k, g, i))

end Placement

variable {L} (P : ∀ j : Fin R, L.Placement j) (key : C.Key R) (pools : ∀ j : Fin R, L.Pools j)

/-- The mask m uses a **fresh** entry of its target. The retained plaintexts avoid this entry, because it is not in
position 0, and no other plaintext of this stage or an earlier one happens to use it. -/
def Fresh (j : Fin R) (m : L.Mask j) : Prop :=
  let entry (p : State D C.K) := key.state (j + 1) p m.1.test.target
  entry ((P j).mask key (pools j) m) (m.1.test.half + 1) ≠ 0 ∧
    (∀ σ, σ ≠ .inl m → entry ((P j).selected key (pools j) σ) ≠ entry ((P j).mask key (pools j) m)) ∧
    ∀ i < j, ∀ σ, entry ((P i).selected key (pools i) σ) ≠ entry ((P j).mask key (pools j) m)

/-- If the answer to a question of stage j is no, then each bit of its seed has a group of masks that are all fresh. -/
def EnoughFresh (j : Fin R) : Prop :=
  ∀ e : L.Question j, ¬e.Positive key → ∀ k, ∃ g, ∀ i, Fresh P key pools j (e, k, g, i)

end Lists
end ManyRounds

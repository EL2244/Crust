import ManyRounds.Hint.Dialogue
import ManyRounds.Hint.Selection

/-! # The dialogue that the cipher provides

A mask is one bit, a random function of a ciphertext. A bit of a seed is the sum of the first masks of its groups, and
the differences within each group are published. So one mask from each group reveals the bit, and one group of uniform
masks hides it.

The data of the dialogue are a table of facts. They start as the pools with their ciphertexts. Each stage turns its own
pools into answers, shown ciphertexts and differences of masks, and takes the retained members of the later pools
through one more round. -/

noncomputable section
namespace ManyRounds.Lists
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u} (L : Lists C R)

/-- The hash functions of all the masks. -/
abbrev Hashes : Type := ∀ j : Fin R, L.Mask j → State D C.K → F2

/-- An outcome of the experiment. All three parts are uniform. -/
structure Outcome where
  key : C.Key R
  pools : ∀ j : Fin R, L.Pools j
  hash : L.Hashes

def Outcome.equiv : L.Outcome ≃ C.Key R × (∀ j : Fin R, L.Pools j) × L.Hashes :=
  ⟨fun ω => (ω.key, ω.pools, ω.hash), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance (j : ℕ) : Finite (L.Pools j) := inferInstance
instance (j : ℕ) : Nonempty (L.Pools j) := ⟨0⟩
instance (j : ℕ) : Finite (L.Placement j) := inferInstance
instance : Finite L.Hashes := inferInstance
instance : Nonempty L.Hashes := ⟨0⟩
instance : Finite L.Outcome := Finite.of_injective _ (Outcome.equiv L).injective
instance : Nonempty L.Outcome := ⟨⟨default, 0, 0⟩⟩

/-- What the reduction has to guess about a stage. There are only polynomially many possibilities. -/
abbrev Guess (j : ℕ) : Type := (Fin D → Word C.K) × (Fin D → Fin 2 → Word C.K) × Fin (Fintype.card (L.Question j) + 1)

/-- The right guess: three entries of one S-box in each column, and the number of answers yes. -/
def guess (key : C.Key R) (j : ℕ) : L.Guess j :=
  (fun c => (key.layer j (C.spare j c 1)).1 1, key.oneSided j,
    ⟨#(univ.filter fun e : L.Question j => e.Positive key), Nat.lt_succ_of_le (card_le_univ _)⟩)

/-- The facts that may be on record about stage j. -/
inductive Note (j : ℕ) : Type
  | guess (g : L.Guess j)
  | hash (m : L.Mask j) (ciphertext : State D C.K)
  | answer (e : L.Question j)
  | shown (σ : L.Shown j × Fin (repeats R D u j)) (ciphertext : State D C.K)
  | difference (m : L.Mask j)
  | member (σ : L.Slot j) (k : Fin (poolSize R D u)) (state ciphertext : State D C.K)

variable {L} in
def Note.code {j : ℕ} : L.Note j → L.Guess j ⊕ L.Mask j × State D C.K ⊕ L.Question j ⊕
    (L.Shown j × Fin (repeats R D u j)) × State D C.K ⊕ L.Mask j ⊕
    L.Slot j × Fin (poolSize R D u) × State D C.K × State D C.K
  | .guess g => .inl g
  | .hash m y => .inr (.inl (m, y))
  | .answer e => .inr (.inr (.inl e))
  | .shown σ y => .inr (.inr (.inr (.inl (σ, y))))
  | .difference m => .inr (.inr (.inr (.inr (.inl m))))
  | .member σ k x y => .inr (.inr (.inr (.inr (.inr (σ, k, x, y)))))

theorem Note.code_injective (j : ℕ) : Injective (Note.code (L := L) (j := j)) := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

set_option synthInstance.maxSize 1024 in
instance (j : ℕ) : Fintype (L.Note j) := @Fintype.ofFinite _ (Finite.of_injective _ (Note.code_injective L j))

abbrev Fact : Type := Σ j : Fin R, L.Note j

variable {L} (P : ∀ j : Fin R, L.Placement j)

def maskBit (ω : L.Outcome) (j : Fin R) (m : L.Mask j) : F2 :=
  ω.hash j m (ω.key.encrypt ((P j).mask ω.key (ω.pools j) m))

/-- What is on record once `answered` stages have had their answers and `prepared` stages have selected their
plaintexts. -/
def OnRecord (answered prepared : ℕ) (ω : L.Outcome) (j : Fin R) : L.Note j → Prop
  | .guess g => L.guess ω.key j = g
  | .hash m y => ω.hash j m y = 1
  | .answer e => j < answered ∧ e.Positive ω.key
  | .shown σ y => j < prepared ∧ ω.key.encrypt ((P j).selected ω.key (ω.pools j) (.inr σ)) = y
  | .difference m => j < prepared ∧ maskBit P ω j m + maskBit P ω j (m.1, m.2.1, m.2.2.1, 0) = 1
  | .member σ k x y => prepared ≤ j ∧ Alive L.kept ω.key prepared (ω.pools j σ k) ∧
      ω.key.state answered (ω.pools j σ k) = x ∧ ω.key.encrypt (ω.pools j σ k) = y

def view (answered prepared : ℕ) (ω : L.Outcome) : L.Fact → F2 := fun f => bitOf (OnRecord P answered prepared ω f.1 f.2)

/-- The outcomes on which the dialogue works. -/
structure Good (ω : L.Outcome) : Prop where
  plentiful : Plentiful L.kept ω.key
  fingerprints : Fingerprints L.references ω.key
  served : ∀ j, (P j).Served ω.key (ω.pools j)

def dialogue : Dialogue L.Outcome L.Fact (fun j : Fin R => L.Question j) (seedLength R D u) where
  good := Good P
  data i := view P i i
  record i := view P i (i + 1)
  answer _ ω e := bitOf (e.Positive ω.key)
  seed j ω e k := ∑ g, maskBit P ω j (e, k, g, 0)

end ManyRounds.Lists

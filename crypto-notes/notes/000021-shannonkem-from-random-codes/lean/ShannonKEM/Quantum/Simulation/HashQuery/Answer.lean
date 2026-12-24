import ShannonKEM.Quantum.Simulation.Freezing
import ShannonKEM.Quantum.Simulation.HashQuery.Prefix
import ShannonKEM.Quantum.Simulation.Tags
import ShannonKEM.Quantum.Games.Stages
/-!
# The answer to a hash query, given one entry of the table

An entry holds a frozen block, or the point of a challenge with its chain sum and its pre-key, or just a
pre-key. Four marks say which. The run checks that the entry is really about the query, and otherwise
answers from its own random function.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {P : Params} {u S : ℕ} (split : Fin u ⊕ Fin P.m ≃ Fin 1088) (seed : Seed)

/-- The positions of an entry. The marks 0 and 1 are the flags of a pre-key, the mark 2 is set for a
challenge, and the mark 3 for a frozen block. -/
abbrev Entry : Type := Fin 1088 ⊕ Fin 4

def blockEntry (v : Bits (Fin 1088)) : Bits Entry := v ⧺ fun i => truth (i = 3)

/-- A pre-key comes first in its entry. It is followed by the 208 bits of a chain sum, and by a point. -/
def keyPlace (i : Fin 320) : Entry := inl ⟨i, by omega⟩

def sumIn (E : Bits Entry) : Bits (Fin 256) := piece 320 fun o => E (inl o)

def pointPlace (p : Fin 256 ⊕ Fin P.m) : Entry := inl (Fin.ofNat 1088 (528 + (finSumFinEquiv p).1))

variable (q : Bits P.HashInput) (E : Bits Entry)

/-- The entry is that of a challenge, and the query has its point. -/
def HasPoint : Prop :=
  (E (inr 2) = 1 ∧ ¬ E (inr 3) = 1) ∧ seedOf q = seed ∧ pointOf q = fun p => E (pointPlace p)

/-- The query asks for a step in the chain of that challenge. -/
def AsksStep : Prop := (useOf q = 6 ∧ blockOf q < P.κ) ∧ HasPoint seed q E

/-- It asks for the block that begins with the pre-key of that challenge. -/
def AsksPreKey : Prop := (useOf q = 5 ∧ blockOf q = 0) ∧ linkOf q = sumIn E ∧ HasPoint seed q E

variable (xs : Fin S → P.Point) (focus : Focus S) (hash final : P.Hash) (pads : Pads P u)

/-- The hash value. The cases are those of `changeTags`, `freeze` and `withSums`. -/
def value (q : Bits P.HashInput) (E : Bits Entry) : Bits (Fin 1088) :=
  if E (inr 3) = 1 then fun o => E (inl o)
  else if useOf q = 20 then final q
  else if IsSecond seed q then carrier split pads (pointOf q) (restOf split (hash q))
  else if AsksStep seed q E then
    let before := stepBefore seed hash (pointOf q) (blockOf q)
    hash (hashInput 6 (blockOf q) seed (linkOf q + if blockOf q = 0 then 0 else piece 0 before)
      (pointOf q)) + asShare (piece 208 before + if blockOf q = 0 then sumIn E else 0)
  else fun o => if AsksPreKey seed q E ∧ o.1 < 320 then E (inl o) else hash q o

/-- The three flags. -/
def Raises (q : Bits P.HashInput) (E : Bits Entry) (i : Fin 3) : Prop :=
  if i = 2 then ∃ n, focus = .one n ∧ pointOf q ∘ inl = xs n ∘ inl
  else (useOf q = 20 ∧ seedOf q = fun k => E (keyPlace k)) ∧ E (inr i.castSucc) = 1

/-- **The answer**: the hash value and the flags. -/
@[irreducible] def answer (q : Bits P.HashInput) (E : Bits Entry) : Bits (Fin 1088 ⊕ Fin 3) :=
  value split seed hash final pads q E ⧺ fun i => truth (Raises xs focus q E i)

/-- A frozen block is returned as it stands. -/
theorem answer_blockEntry {q : Bits P.HashInput} (row : useOf q = 1) (v v') :
    answer split seed xs focus hash final pads q (blockEntry v) =
      v ⧺ answer split seed xs focus hash final pads q (blockEntry v') ∘ inr := by
  rw [answer, answer, Sum.elim_comp_inr, value, ite_eq_left (by simp [blockEntry])]
  exact congrArg₂ Sum.elim rfl (by simp [Raises, row])

theorem isSecond_iff_fields : IsSecond seed q ↔
    (useOf q = 5 ∧ blockOf q = 1) ∧ seedOf q = seed ∧ IsShort (linkOf q) := by
  rw [IsSecond, eq_comm, eq_hashInput_iff (by omega)]
  simp only [and_true, and_assoc]

/-! ## The value as a sum, with two values of the random function -/

/-- The first 320 bits of a block, followed by zeros. -/
def front (v : Bits (Fin 1088)) : Bits (Fin 1088) := fun o => if o.1 < 320 then v o else 0

/-- The block that has `μ` in the place of the message, and zeros elsewhere. -/
def asMessage (μ : Bits (Fin P.m)) : Bits (Fin 1088) := fun o => ((0 : Bits (Fin u)) ⧺ μ) (split.symm o)

variable (step key tag : Bit)

/-- The first value that the run takes from its random function. The bit `step` says `AsksStep`. -/
def firstValue : Bits (Fin 1088) :=
  if step = 1 then stepBefore seed hash (pointOf q) (blockOf q)
  else if useOf q = 20 then final q else hash q

/-- The query, with the link of the block `a` added to its own. -/
def relinked (a : Bits (Fin 1088)) : Bits P.HashInput :=
  hashInput (useOf q) (blockOf q) (seedOf q) (linkOf q + if blockOf q = 0 then 0 else piece 0 a)
    (pointOf q)

/-- The terms that come from the query, the entry and the first value `a`. -/
def knownTerms (a : Bits (Fin 1088)) (o : Fin 1088) : Bit :=
  truth (E (inr 3) = 1) * E (inl o) + truth (¬ E (inr 3) = 1 ∧ ¬ step = 1) * a o +
  truth (key = 1) * front a o + truth (key = 1) * front (fun o => E (inl o)) o +
  truth (step = 1) * asShare (piece 208 a) o + truth (step = 1 ∧ blockOf q = 0) * asShare (sumIn E) o +
  truth (tag = 1) * asMessage split (fun j => a (split (inr j))) o +
  truth (tag = 1) * asMessage split (fun j => q (inr (inr j))) o

/-- The places at which the second value is added: everywhere for a step, and the message for a tag. -/
def secondMask (o : Fin 1088) : Bit :=
  ((fun _ : Fin u => truth (step = 1)) ⧺ fun _ : Fin P.m => truth (step = 1 ∨ tag = 1)) (split.symm o)

theorem value_eq_sum (pad : Bits (Fin 256 ⊕ Fin u) → Bits (Fin 1088)) {step key tag : Bit} {a}
    (hstep : step = 1 ↔ AsksStep seed q E) (hkey : key = 1 ↔ AsksPreKey seed q E)
    (htag : tag = 1 ↔ ¬ E (inr 3) = 1 ∧ IsSecond seed q) (ha : a = firstValue seed q hash final step) (o) :
    knownTerms split q E step key tag a o + secondMask split step tag o *
        (if step = 1 then hash (relinked q a) else pad (pointOf q ∘ inl ⧺ restOf split a)) o =
      value split seed hash final (fun x j => pad x (split (inr j))) q E o := by
  have yes : truth True = 1 := truth_pos trivial
  have no : truth False = 0 := truth_neg id
  have twice : ∀ b : Bit, b + b = 0 := by decide
  simp only [knownTerms, secondMask, value, firstValue, hstep, hkey, htag] at ha ⊢
  by_cases isStep : AsksStep seed q E
  · have ⟨⟨use, _⟩, ⟨_, frozen⟩, same, _⟩ := isStep
    have isKey : ¬ AsksPreKey seed q E := fun h => by have := h.1.1; omega
    have isTag : ¬ IsSecond seed q := fun h => by have := ((isSecond_iff_fields ..).1 h).1.1; omega
    rw [ite_eq_left isStep] at ha
    simp only [isStep, isKey, isTag, frozen, use, same, relinked, ← ha]
    rcases split.symm o with _ | _ <;> by_cases first : blockOf q = 0 <;>
      simp [yes, no, first, add_comm] <;> unfold asShare bitAt <;> split_ifs <;> simp [add_comm]
  by_cases isKey : AsksPreKey seed q E
  · have ⟨⟨use, first⟩, _, ⟨_, frozen⟩, _⟩ := isKey
    have isTag : ¬ IsSecond seed q := fun h => by have := ((isSecond_iff_fields ..).1 h).1.2; omega
    simp only [ha, isStep, isKey, isTag, frozen, use, front]
    rcases split.symm o with _ | _ <;> by_cases low : o.1 < 320 <;> simp [yes, no, low, twice]
  simp only [ha, isStep, isKey, asMessage]
  obtain ⟨p, rfl⟩ := split.surjective o
  by_cases frozen : E (inr 3) = 1
  · cases p <;> simp [yes, no, frozen]
  by_cases isTag : IsSecond seed q
  · have use := ((isSecond_iff_fields ..).1 isTag).1.1
    cases p <;> simp [yes, no, frozen, isTag, use, carrier, restOf, twice, pointOf]
  · cases p <;> simp [yes, no, frozen, isTag]

end ShannonKEM.KEM.Simulation.HashQuery

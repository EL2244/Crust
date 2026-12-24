import PerfectCorrectness.Oracle.Exchange
import PerfectCorrectness.Oracle.Gaps
import PerfectCorrectness.Oracle.Hints

/-!
# Writing everything into one Boolean oracle

The level `ℓ` consists of the strings of `96 ℓ` to `96 ℓ + 95` bits. At an active level,

* the strings of `96 ℓ` bits hold a hint;
* the strings of `96 ℓ + 1` bits are answered with 1, which marks the level as active;
* the longer strings are questions to a key exchange with secrets of `32 ℓ` bits.

At a level in a gap, every answer is 0.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography

def level (w : List Bool) : ℕ := w.length / 96

abbrev Secret (ℓ : ℕ) : Type := Str (32 * ℓ)
abbrev Public (ℓ : ℕ) : Type := Str (64 * ℓ)

variable {ℓ : ℕ}

/-- A question asks either for the key, or for the inner product of the party's own public value with the one that it
shows. -/
def question (forKey : Bool) (x : Bool × Secret ℓ × Public ℓ) : List Bool := forKey :: x.1 :: (word x.2.1 ++ word x.2.2)

/-- The side, the secret and the public value in a question. -/
def parse (ℓ : ℕ) (w : List Bool) : Bool × Secret ℓ × Public ℓ :=
  (w.getD 1 false, firstBits _ (w.drop 2), firstBits _ ((w.drop 2).drop (32 * ℓ)))

def answer (I : Interface (Secret ℓ) (Public ℓ)) (w : List Bool) : Bool :=
  F2.toBool (if w.headD false then (I (parse ℓ w)).2 else (I (parse ℓ w)).1 ⬝ᵥ (parse ℓ w).2.2)

open Classical in
/-- The oracle with the given gaps, hints and key exchanges. -/
def layOut (G : Gaps) (hint : Oracle) (I : ∀ ℓ, Interface (Secret ℓ) (Public ℓ)) : Oracle := fun w =>
  if ¬G.Active (level w) then false
  else if w.length % 96 = 0 then hint w
  else if w.length % 96 = 1 then true
  else answer (I (level w)) w

/-- The key exchange that the honest parties find in an oracle. They read a public value bit by bit. -/
def interface (O : Oracle) (ℓ : ℕ) : Interface (Secret ℓ) (Public ℓ) := fun x =>
  (fun i => F2.ofBool (O (question false (x.1, x.2.1, Pi.single i 1))), F2.ofBool (O (question true x)))

variable (forKey : Bool) (x : Bool × Secret ℓ × Public ℓ)

theorem length_question : (question forKey x).length = 96 * ℓ + 2 := by simp [question]; omega

theorem level_question : level (question forKey x) = ℓ := by rw [level, length_question]; omega

@[simp] theorem parse_question : parse ℓ (question forKey x) = x := by simp [parse, question]

theorem interface_layOut {G : Gaps} (active : G.Active ℓ) (hint : Oracle) (ω : ∀ ℓ, Tables (Secret ℓ) (Public ℓ)) :
    interface (layOut G hint fun ℓ => exchange (ω ℓ)) ℓ = exchange (ω ℓ) := by
  have asked (forKey) (x : Bool × Secret ℓ × Public ℓ) :
      layOut G hint (fun ℓ => exchange (ω ℓ)) (question forKey x) = answer (exchange (ω ℓ)) (question forKey x) := by
    rw [layOut, level_question, length_question, ite_eq_right (not_not.2 active), ite_eq_right (by omega), ite_eq_right (by omega)]
  funext ⟨side, secret, other⟩
  simp only [interface, asked, answer, parse_question]
  simp [question, exchange]

end PerfectCorrectness.Separation

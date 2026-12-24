import Shared.Complexity.Definitions.Oracle

/-!
# Complexity classes

Time and space, P, NP, the polynomial hierarchy, advice and oracles. The pair of two strings `x` and `w` is the string
`encode (x, w)`.
-/

noncomputable section

namespace Complexity

/-- A language is a set of bit strings. -/
abbrev Lang : Type := Set (List Bool)

/-- The language of the codes of the members of `A`. Codes are canonical only up to a polynomial change of length, so
this suits classes such as P, NP and PSPACE, and not statements about exact exponents or about particular lengths. -/
def language {α : Type} [Coded α] (A : Set α) : Lang := encode '' A

/-- The language that is given by the Boolean function `f n` at each length `n`. -/
def Lang.ofFamily (f : ∀ n, (Fin n → Bool) → Bool) : Lang := {x | f x.length x.get = true}

/-- The polynomial `n ^ c + c`. Every polynomial is below one of these. -/
def poly (c n : ℕ) : ℕ := n ^ c + c

/-! ## Time and space -/

open Classical in
/-- The languages that a Turing machine decides in time `O(T(n))`. -/
def DTIME (T : ℕ → ℕ) : Set Lang :=
  {L | ∃ (M : TuringMachine) (c : ℕ), ∀ x, M.Outputs x [decide (x ∈ L)] (c * T x.length + c)}

open Classical in
/-- The languages that a Turing machine decides with `O(S(n))` cells of its work tapes. -/
def DSPACE (S : ℕ → ℕ) : Set Lang :=
  {L | ∃ (M : TuringMachine) (c : ℕ), ∀ x, (∃ t, M.Outputs x [decide (x ∈ L)] t) ∧ M.UsesSpace x (c * S x.length + c)}

/-- Nondeterministic time `O(T(n))`, for a time-constructible `T(n) ≥ n`: the members have witnesses of that length,
which are accepted in that time. (For other `T` this need not be the usual class, since the bound acts as a free clock.) -/
def NTIME (T : ℕ → ℕ) : Set Lang := {L | ∃ (M : TuringMachine) (c : ℕ), ∀ x, x ∈ L ↔
  ∃ w : List Bool, w.length ≤ c * T x.length + c ∧ M.Outputs (encode (x, w)) [true] (c * T x.length + c)}

def P : Set Lang := {L | ∃ c : ℕ, L ∈ DTIME fun n => n ^ c}
def E : Set Lang := {L | ∃ c : ℕ, L ∈ DTIME fun n => 2 ^ (c * n)}
def EXP : Set Lang := {L | ∃ c : ℕ, L ∈ DTIME fun n => 2 ^ n ^ c}
def NE : Set Lang := {L | ∃ c : ℕ, L ∈ NTIME fun n => 2 ^ (c * n)}
def NEXP : Set Lang := {L | ∃ c : ℕ, L ∈ NTIME fun n => 2 ^ n ^ c}
def LOGSPACE : Set Lang := DSPACE Nat.log2
def PSPACE : Set Lang := {L | ∃ c : ℕ, L ∈ DSPACE fun n => n ^ c}

/-! ## Witnesses, advice and oracles -/

/-- The complements of the languages in `C`. -/
def co (C : Set Lang) : Set Lang := {L | Lᶜ ∈ C}

/-- The languages whose members have witnesses of polynomial length that can be checked in `C`. -/
def withWitness (C : Set Lang) : Set Lang :=
  {L | ∃ V ∈ C, ∃ c, ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ poly c x.length ∧ encode (x, w) ∈ V}

/-- `C/poly`: the languages that can be decided in `C` given a string of polynomial length that depends only on the
length of the input. The test `V` is in `C` for all advice strings, not only for the right ones. -/
def withAdvice (C : Set Lang) : Set Lang :=
  {L | ∃ V ∈ C, ∃ (a : ℕ → List Bool) (c : ℕ), (∀ n, (a n).length ≤ poly c n) ∧ ∀ x, x ∈ L ↔ encode (x, a x.length) ∈ V}

/-- `P ^ C`: polynomial time with an oracle for a language of `C`. -/
def PWith (C : Set Lang) : Set Lang := {L | ∃ O ∈ C, CookReduces L O}

def NP : Set Lang := withWitness P
def coNP : Set Lang := co NP

/-- `k` alternating quantifiers, of which the first is existential, in front of a predicate in `C` (for a class `C` that
is closed under complements). -/
def alternating (C : Set Lang) : ℕ → Set Lang
  | 0 => C
  | k + 1 => withWitness (co (alternating C k))

def SigmaP (k : ℕ) : Set Lang := alternating P k
def PiP (k : ℕ) : Set Lang := co (SigmaP k)
/-- The polynomial hierarchy. -/
def PH : Set Lang := {L | ∃ k, L ∈ SigmaP k}

/-! ## Hardness -/

/-- Every language of `C` has a many-one reduction to `A` in polynomial time. -/
def HardFor {α : Type} [Coded α] (C : Set Lang) (A : Set α) : Prop := ∀ L ∈ C, L ≤ₚ A

/-- `A` is in `C` and is hard for it. -/
def CompleteFor {α : Type} [Coded α] (C : Set Lang) (A : Set α) : Prop := language A ∈ C ∧ HardFor C A

end Complexity

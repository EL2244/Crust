import RigidMatrices.Checking.Data

/-!
# What a small verifier can check

The paper's verifiers are circuits that sort lists and do arithmetic on short numbers. Here a verifier is one formula,
the same for all orders `N`. It guesses a table, and then, for every index below its cost, evaluates an expression in
the index and in finitely many words of the input and of the guess. It accepts if all these values are zero.

A formula is a finite object, so nothing has to be said about how a verifier is constructed. Sorting appears only once,
when the universal system simulates the look-ups. Costs are counted up to a factor polylog(N). Counting them up to a
factor poly(N) instead gives the relations in NP, which is what the prover needs.
-/

noncomputable section

namespace RigidMatrices

open Data

/-- What an expression can refer to. -/
structure Environment where
  logOrder : ℕ
  input : ℕ → ℕ
  guess : ℕ → ℕ
  index : ℕ

/-- The functions that are given by an expression: a constant number of look-ups and arithmetic operations. -/
inductive Expression : (Environment → ℕ) → Prop
  | const (n : ℕ) : Expression fun _ => n
  | logOrder : Expression fun s => s.logOrder
  | order : Expression fun s => 2 ^ s.logOrder
  | index : Expression fun s => s.index
  | input {F} : Expression F → Expression fun s => s.input (F s)
  | guess {F} : Expression F → Expression fun s => s.guess (F s)
  | add {F G} : Expression F → Expression G → Expression fun s => F s + G s
  | sub {F G} : Expression F → Expression G → Expression fun s => F s - G s
  | mul {F G} : Expression F → Expression G → Expression fun s => F s * G s
  | div {F G} : Expression F → Expression G → Expression fun s => F s / G s
  | sqrt {F} : Expression F → Expression fun s => Nat.sqrt (F s)

/-- The bounds `b ν B` that we allow on guessed words, when the order is `2 ^ ν` and the words of the input are at most
`B`. They make words longer only by a factor polynomial in `ν`. -/
inductive Tame : (ℕ → ℕ → ℕ) → Prop
  | const (n : ℕ) : Tame fun _ _ => n
  | input : Tame fun _ B => B
  | add {a b} : Tame a → Tame b → Tame fun ν B => a ν B + b ν B
  | mul {a b} : Tame a → Tame b → Tame fun ν B => a ν B * b ν B
  | pow {a} (c : ℕ) : Tame a → Tame fun ν B => a ν B ^ (ν + 2) ^ c
  | comp {a b} : Tame a → Tame b → Tame fun ν B => a ν (b ν B)

/-- The factors in a cost that are ignored: polylog(N), or poly(N). -/
inductive Slack
  | polylog
  | poly

/-- The ignored factors are the constant powers of this number. -/
def Slack.base : Slack → ℕ → ℕ
  | .polylog, ν => ν + 2
  | .poly, ν => 2 * 2 ^ ν

variable {Γ : Type} [Context Γ]

/-- `n` is at most `T`, up to the ignored factors. -/
def AtMost (m : Slack) (T n : Γ → ℕ) : Prop := ∃ c, ∀ γ, n γ ≤ (T γ + 1) * m.base (logOrder γ) ^ c

/-- The relation `P` has a verifier of cost `T`. If `P` holds, then for some guess with short words the expression
vanishes at every index that fits in a word. If for any guess it vanishes at the first `T` or so indices, `P` holds. -/
def Checks (m : Slack) (T : Γ → ℕ) (P : Γ → Prop) : Prop :=
  ∃ F b c, Expression F ∧ Tame b ∧
    (∀ γ B, Below B γ → P γ → ∃ guess : ℕ → ℕ, (∀ k, guess k ≤ b (logOrder γ) B) ∧
      ∀ x ≤ B, F ⟨logOrder γ, Data.read γ, guess, x⟩ = 0) ∧
    ∀ γ guess, (∀ x < (T γ + 1) * m.base (logOrder γ) ^ c, F ⟨logOrder γ, Data.read γ, guess, x⟩ = 0) → P γ

/-- The words of `f γ` are not much longer than those of `γ`. -/
def Short {D : Γ → Type} [∀ γ, Data (D γ)] (f : ∀ γ, D γ) : Prop :=
  ∃ b, Tame b ∧ ∀ γ B, Below B γ → Below (b (logOrder γ) B) (f γ)

/-- A verifier can find any one word of `f γ` at cost `T`. For a matrix, this is the cost of one entry. -/
structure Reads (m : Slack) (T : Γ → ℕ) {D : Γ → Type} [∀ γ, Data (D γ)] (f : ∀ γ, D γ) : Prop where
  short : Short f
  graph : Checks m (fun x : (Γ × ℕ) × ℕ => T x.1.1) fun x => Data.read (f x.1.1) x.1.2 = x.2

/-- A verifier can guess an element of `D γ`: it can tell whether there is one, and it can turn any table into the
table of an element, word by word. -/
structure Guessable (m : Slack) (D : Γ → Type) [∀ γ, Data (D γ)] : Prop where
  short : ∃ b, Tame b ∧ ∀ γ B, Below B γ → ∀ x : D γ, Below (b (logOrder γ) B) x
  nonempty : Checks m (fun _ => 0) fun γ => Nonempty (D γ)
  empty : Checks m (fun _ => 0) fun γ => ¬ Nonempty (D γ)
  repair : ∃ fix : Γ → (ℕ → ℕ) → ℕ → ℕ, (Reads m (fun _ => 0) fun x : (Γ × Table) × ℕ => fix x.1.1 x.1.2.get x.2) ∧
    (∀ γ (x : D γ), fix γ (Data.read x) = Data.read x) ∧ ∀ γ t, Nonempty (D γ) → ∃ x : D γ, fix γ t = Data.read x

/-- A verifier can run through the `n γ` elements of `ι γ`. -/
structure Enumerated (m : Slack) (n : Γ → ℕ) (ι : Γ → Type) [∀ γ, Data (ι γ)] : Prop where
  count : Reads m (fun _ => 0) n
  list : ∃ nth : ∀ γ, Fin (n γ) → ι γ, (∀ γ, Function.Bijective (nth γ)) ∧
    Reads m (fun _ => 0) fun x : Σ γ, Fin (n γ) => nth x.1 x.2

/-! ## The usual cases -/

/-- `P` can be checked at cost `2 ^ e` times polylog(N). -/
abbrev Checkable (e : Γ → ℕ) (P : Γ → Prop) : Prop := Checks .polylog (fun γ => 2 ^ e γ) P

/-- Each word of `f γ` can be found at cost polylog(N). -/
abbrev Accessible {D : Γ → Type} [∀ γ, Data (D γ)] (f : ∀ γ, D γ) : Prop := Reads .polylog (fun _ => 0) f

/-- `n` is at most polylog(N). -/
abbrev Polylog (n : Γ → ℕ) : Prop := AtMost .polylog (fun _ => 0) n

/-- `n` is at most `2 ^ e` times polylog(N). -/
def HasExponent (e n : Γ → ℕ) : Prop := AtMost .polylog (fun γ => 2 ^ e γ) n

/-- `n` is `O(log N)`. -/
def Logarithmic (n : Γ → ℕ) : Prop := ∃ c, ∀ γ, n γ ≤ c * (logOrder γ + 1)

/-- `P` can be checked at polynomial cost. -/
abbrev InNP (P : Γ → Prop) : Prop := Checks .poly (fun _ => 0) P

/-- Each word of `f γ` can be found at polynomial cost. -/
abbrev PolyAccessible {D : Γ → Type} [∀ γ, Data (D γ)] (f : ∀ γ, D γ) : Prop := Reads .poly (fun _ => 0) f

/-- `n` is at most poly(N). -/
abbrev PolySize (n : Γ → ℕ) : Prop := AtMost .poly (fun _ => 0) n

end RigidMatrices

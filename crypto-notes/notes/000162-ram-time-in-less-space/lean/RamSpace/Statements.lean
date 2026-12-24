import RamSpace.Definitions

/-!
# What is proved

First come the theorems of the paper, for its general word RAM. Then come their consequences for the programs of the
textbooks, which can be read without Definitions 3.1 and 3.3. Four more machines have pages of their own: the word RAM of the
introduction is in `AnyOperations.Statement`, the random-access Turing machine in `IndexTapes.Statement`, the RAM with
logarithmic cost in `LogarithmicCost.Statement`, and the Turing machine with tapes of higher dimension in `GridTapes.Statement`.
-/

namespace RamSpace

open Complexity Filter Shared

/-- **Theorem 1.1.** A language that is decided in time `t` by a word RAM whose word length `w` is space constructible
belongs to `DSPACE(t^(2/3) · w · log(tw))`. Nothing is assumed about `t`. -/
def Simulation : Prop :=
  ∀ (R : RAM) (K : Lang) (t : ℕ → ℕ), SpaceConstructible R.w → R.Decides K t →
    K ∈ DSPACE fun n => spaceBound (t n) (R.w n)

/-- At the customary word length `w = O(log t)`, the space is `O(t^(2/3) · log² t)` bits. -/
def LogarithmicWords : Prop :=
  ∀ (R : RAM) (K : Lang) (t : ℕ → ℕ), SpaceConstructible R.w → R.Decides K t → (∃ c, ∀ n, R.w n ≤ c * (t n).log2 + c) →
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊

open Classical in
/-- **The remark of Section 7.1.** If the Turing machine of Definition 3.3 is allowed space `σ` instead of `O(w)`, then `O(σ)` is
added to the bound. -/
def CostlyOperations : Prop :=
  ∀ (w σ : ℕ → ℕ) (M : (x : List Bool) → Machine (w x.length)) (T : TuringMachine) (K : Lang) (t : ℕ → ℕ),
    (∀ n, 2 ≤ w n) → (∀ n, n ≤ 2 ^ w n) → SpaceConstructible w →
    (∀ x k u v, OutputsInSpace T (query k u v ++ x) (wordBits ((M x).answer k u v)) (σ x.length)) →
    (∀ x, (M x).HaltsWith (decide (x ∈ K)) (t x.length)) → K ∈ DSPACE fun n => spaceBound (t n) (w n) + σ n

open Classical in
/-- For `w = O(log t)` and operations in space polynomial in `w`, the bound remains `O(t^(2/3) · log² t)`. -/
def PolynomialOperations : Prop :=
  ∀ (w : ℕ → ℕ) (M : (x : List Bool) → Machine (w x.length)) (T : TuringMachine) (K : Lang) (t : ℕ → ℕ) (k : ℕ),
    (∀ n, 2 ≤ w n) → (∀ n, n ≤ 2 ^ w n) → SpaceConstructible w → (∃ c, ∀ n, w n ≤ c * (t n).log2 + c) →
    (∀ x j u v, OutputsInSpace T (query j u v ++ x) (wordBits ((M x).answer j u v)) (w x.length ^ k)) →
    (∀ x, (M x).HaltsWith (decide (x ∈ K)) (t x.length)) →
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊

open Classical in
/-- The space of Theorem 1.1 is attained by a Turing machine whose time is at most exponential in that space. -/
def ExponentialTime : Prop :=
  ∀ (R : RAM) (K : Lang) (t : ℕ → ℕ), SpaceConstructible R.w → R.Decides K t → ∃ (T : TuringMachine) (c : ℕ), ∀ x,
    let S := c * spaceBound (t x.length) (R.w x.length)
    T.UsesSpace x S ∧ T.Outputs x [decide (x ∈ K)] (2 ^ S)

/-- **Theorem 1.2.** Some language in linear space is not decided in time `O(n^(3/2 - ε))`, for any `ε > 0`, by any word RAM
with word length `n^o(1)`. The word length need not be computable. -/
def LowerBound : Prop :=
  ∃ K ∈ DSPACE fun n => n, ∀ (R : RAM) (t : ℕ → ℕ) (ε : ℝ), 0 < ε → ExponentAtMost R.w 0 →
    (fun n => (t n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 - ε)) → ¬ R.Decides K t

/-- **Theorem 3.2.** One Turing machine finds the state of any `w`-bit machine after any number `t` of steps, in space
`O(t^(2/3) · w · log(tw))`. The oracle is the table of the machine, on the read-only input tape. -/
def OracleSimulation : Prop :=
  ∃ (T : TuringMachine) (c : ℕ), ∀ (t w : ℕ) (M : Machine w), 1 ≤ t → 2 ≤ w →
    OutputsInSpace T (binary t ++ binary w ++ M.table) (wordBits (M.state t)) (c * spaceBound t w)

/-! ## The textbook word RAM -/

/-- A program is a special case of Definition 3.3, with words that are longer by a constant factor. -/
def ProgramsAreRAMs : Prop :=
  ∀ (p : WordRAM.Program) (format : InputFormat), ∃ c : ℕ, ∀ (w : ℕ → ℕ) (K : Lang) (t : ℕ → ℕ),
    ProgramDecides p format w K t → ∃ R : RAM, (∀ n, R.w n = c * w n) ∧ R.Decides K t

/-- Theorem 1.1 for programs. -/
def ProgramSimulation : Prop :=
  ∀ (p : WordRAM.Program) (format : InputFormat) (w : ℕ → ℕ) (K : Lang) (t : ℕ → ℕ),
    SpaceConstructible w → ProgramDecides p format w K t → K ∈ DSPACE fun n => spaceBound (t n) (w n)

open Classical in
/-- For a program with words of `O(log n)` bits, time `t ≥ n` fits in space `O(t^(2/3) · log² t)`. -/
def ProgramLogarithmicWords : Prop :=
  ∀ (M : WordRAM.Machine) (K : Lang) (t : ℕ → ℕ), (∀ n, n ≤ t n) →
    (∀ x : List Bool, M.Outputs (x.map Bool.toNat) [(decide (x ∈ K)).toNat] (t x.length)) →
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊

/-- Theorem 1.2 for programs. -/
def ProgramLowerBound : Prop :=
  ∃ K ∈ DSPACE fun n => n, ∀ (p : WordRAM.Program) (format : InputFormat) (w t : ℕ → ℕ) (ε : ℝ), 0 < ε →
    ExponentAtMost w 0 → (fun n => (t n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 - ε)) →
    ¬ ProgramDecides p format w K t

end RamSpace

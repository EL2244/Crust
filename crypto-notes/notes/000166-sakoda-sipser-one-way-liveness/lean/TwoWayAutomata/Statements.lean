import TwoWayAutomata.Definitions

/-!
# What is proved

Each statement is proved, with no hypothesis, in `TwoWayAutomata/Main.lean`.
-/

namespace TwoWayAutomata

open Matrix

/-! ## The lower bound (abstract and Section 1) -/

/-- **Theorem 1.1.** Let `h ≥ 2`, and let the alphabet contain the four letters. A two-way deterministic automaton that
recognizes liveness on `h` lanes has at least `2 ^ (⌊(h - 2) / 7⌋ - 1)` states. -/
def LivenessLowerBound : Prop :=
  ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ Γ ⊇ fourLetters h, ∀ (s : ℕ) (M : TwoDFA Γ (Fin s)),
    M.accepts = Live Γ → 2 ^ ((h - 2) / 7) ≤ 2 * s

/-- **The better exponent** at the end of Section 5. The automaton of Theorem 1.1 has at least
`2 ^ (2 (h - 10) / 7 - 1)` states. -/
def BetterExponent : Prop :=
  ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ Γ ⊇ fourLetters h, ∀ (s : ℕ) (M : TwoDFA Γ (Fin s)),
    M.accepts = Live Γ → (2 : ℝ) ^ (2 * (h - 10 : ℝ) / 7 - 1) ≤ s

/-- The one-way nondeterministic automaton that guesses a path recognizes liveness with `h` states. -/
def LivenessByGuessing : Prop :=
  ∀ (h : ℕ) (Γ : Set (BoolMatrix (Fin h))), (guessPath Subtype.val).accepts = Live Γ

/-- **The claim of the abstract.** Over an alphabet of four letters, a two-way deterministic automaton may need
`Ω(2 ^ (h / 7))` states to simulate a one-way nondeterministic automaton with `h` states. -/
def ExponentialGap : Prop :=
  ∃ c > (0 : ℝ), ∀ h : ℕ, ∃ N : NFA (Fin 4) (Fin h), ∀ (s : ℕ) (M : TwoDFA (Fin 4) (Fin s)),
    M.accepts = N.accepts → c * 2 ^ (h / 7 : ℝ) ≤ s

/-- The same lower bound applies when the original automaton may be two-way. -/
def ExponentialGapTwoWay : Prop :=
  ∃ c > (0 : ℝ), ∀ h : ℕ, 1 ≤ h → ∃ N : TwoNFA (Fin 4) (Fin h), ∀ (s : ℕ) (M : TwoDFA (Fin 4) (Fin s)),
    M.accepts = N.accepts → c * 2 ^ (h / 7 : ℝ) ≤ s

/-- Over an alphabet of two letters the cost is still `2 ^ Ω(n)`, for a one-way automaton with `n` states. -/
def ExponentialGapBinary : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, ∃ N : NFA (Fin 2) (Fin n), ∀ (s : ℕ) (M : TwoDFA (Fin 2) (Fin s)),
    M.accepts = N.accepts → c * 2 ^ (n / 21 : ℝ) ≤ s

/-- Over any alphabet, `2 ^ h` states suffice to simulate a one-way automaton. With `ExponentialGap`, the worst-case
cost is `2 ^ Θ(h)`. -/
def ExponentialSuffices : Prop :=
  ∀ (α : Type) (h : ℕ) (N : NFA α (Fin h)), ∃ M : TwoDFA α (Fin (2 ^ h)), M.accepts = N.accepts

/-- **The Sakoda–Sipser conjecture,** in its stronger form: two-way deterministic automata cannot simulate one-way
nondeterministic automata with polynomially many states, even over an alphabet of four letters. -/
def SakodaSipser : Prop :=
  ¬ ∃ p : Polynomial ℕ,
    ∀ (h : ℕ) (N : NFA (Fin 4) (Fin h)), ∃ s ≤ p.eval h, ∃ M : TwoDFA (Fin 4) (Fin s), M.accepts = N.accepts

/-- **The Sakoda–Sipser conjecture** for two-way nondeterministic automata. -/
def SakodaSipserTwoWay : Prop :=
  ¬ ∃ p : Polynomial ℕ,
    ∀ (h : ℕ) (N : TwoNFA (Fin 4) (Fin h)), ∃ s ≤ p.eval h, ∃ M : TwoDFA (Fin 4) (Fin s), M.accepts = N.accepts

/-! ## The method (Sections 3 to 5, as Section 6 describes them) -/

/-- A two-way deterministic automaton with `s` states gives a system of equations over `𝔽₂` of dimension `2 s`, which is
solvable on exactly the words that are not accepted. -/
def DeterminismGivesEquations : Prop :=
  ∀ (α : Type) (s : ℕ) (M : TwoDFA α (Fin s)),
    ∃ S : LinearSystem 𝔽₂ α (Fin (2 * s) → 𝔽₂), ∀ w, S.Solvable w ↔ w ∉ M.accepts

/-- A system of equations over `𝔽₂` that is solvable on exactly the words that are not live has exponential
dimension. -/
def EquationsLowerBound : Prop :=
  ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ Γ ⊇ fourLetters h, ∀ (d : ℕ) (S : LinearSystem 𝔽₂ Γ (Fin d → 𝔽₂)),
    (∀ w, S.Solvable w ↔ w ∉ Live Γ) → 2 ^ ((h - 2) / 7) ≤ d

/-! ## The limits of the method (Section 6) -/

/-- No exponential bound is possible without long words. On words of length at most `n`, a two-way deterministic
automaton decides liveness with `h ^ O(log n)` states, by Savitch's recursion. -/
def ShortWordsAutomaton : Prop :=
  ∃ C : ℕ, ∀ h ≥ 2, ∀ n ≥ 2, ∀ Γ : Set (BoolMatrix (Fin h)),
    ∃ s ≤ h ^ (C * Nat.log 2 n), ∃ M : TwoDFA Γ (Fin s), ∀ w, w.length ≤ n → (w ∈ M.accepts ↔ w ∈ Live Γ)

/-- The lower bound on equations fails over `ℚ`, where the dimension `h` is enough for words of every length. -/
def RationalEquations : Prop :=
  ∀ (h : ℕ) (Γ : Set (BoolMatrix (Fin h))), ∃ S : LinearSystem ℚ Γ (Fin h → ℚ), ∀ w, S.Solvable w ↔ w ∉ Live Γ

/-- **Proposition 6.1.** There are a row vector `ξ` and matrices `T σ` over `𝔽₂`, of dimension `h n (3 n + 2)`, such
that a word `w₁ ⋯ wₘ` with `m ≤ n` is live if and only if `ξ T(w₁) ⋯ T(wₘ) ≠ 0`. -/
def ShortWordsMatrices : Prop :=
  ∀ (h : ℕ) [NeZero h], ∀ n ≥ 1,
    let d := h * n * (3 * n + 2)
    ∃ (ξ : Fin d → 𝔽₂) (T : fourLetters h → Matrix (Fin d) (Fin d) 𝔽₂),
      ∀ w, w.length ≤ n → (w ∈ Live (fourLetters h) ↔ ξ ᵥ* (w.map T).prod ≠ 0)

/-- The lower bound on equations fails for short words. For words of length at most `n`, over any alphabet of matrices,
the dimension `O(h³ n²)` is enough. So the method cannot prove a superpolynomial bound for words of polynomial
length. -/
def ShortWordsEquations : Prop :=
  ∃ C : ℕ, ∀ h ≥ 1, ∀ n ≥ 1, ∀ Γ : Set (BoolMatrix (Fin h)),
    ∃ d ≤ C * h ^ 3 * n ^ 2, ∃ S : LinearSystem 𝔽₂ Γ (Fin d → 𝔽₂), ∀ w, w.length ≤ n → (S.Solvable w ↔ w ∉ Live Γ)

end TwoWayAutomata

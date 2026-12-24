import RandomizedEncodings.Definitions

/-!
# The results

The paper speaks of families of functions. Here the constants of its `O(·)` are written out: `a` is the constant in the
hypothesis, and the constant `C` in the conclusion depends on `a` but not on the function. A function may have many
output bits. Three intermediate results are stated in `Labels.Statements`.
-/

noncomputable section

namespace RandomizedEncodings

/-- `F` has a circuit of size `n ^ a` and depth `a · logᵉ n`. -/
def Shallow {ι κ : Type} [Fintype ι] [Fintype κ] (e : ℝ) (a n : ℕ) (F : (ι → Bool) → κ → Bool) : Prop :=
  HasSizeDepth F (n ^ a) (a * Real.logb 2 n ^ e)

/-- **Theorem 1.1.** For some `c > 0`, circuits of polynomial size and depth `O(log^(1+c) n)` have decomposable perfect
randomized encodings whose encoder, decoder and simulator have polynomial size and depth `O(log^(1+δ) n)`. The paper
takes `δ = 0.01`. -/
def Garbling : Prop :=
  ∀ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a : ℕ, ∃ C : ℕ, ∀ n ≥ 2, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), Shallow (1 + c) a n f →
    ∃ E : RandomizedEncoding ℓ k, E.IsPerfect f ∧ E.IsDecomposable ∧
      Shallow (1 + δ) C n E.encoder ∧ Shallow (1 + δ) C n E.decoder ∧ Shallow (1 + δ) C n E.simulator

/-- **Corollary 1.2.** They also have such encodings of polynomial size in which each bit is a polynomial of degree at
most 3 in at most four bits of the input and the coins. -/
def LocalGarbling : Prop :=
  ∃ c > (0 : ℝ), ∀ a : ℕ, ∃ C : ℕ, ∀ n ≥ 2, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), Shallow (1 + c) a n f →
    ∃ E : RandomizedEncoding ℓ k, E.IsPerfect f ∧ E.IsDecomposable ∧ E.HasDegree 3 ∧ E.HasLocality 4 ∧
      HasSize E.encoder (n ^ C) ∧ HasSize E.decoder (n ^ C) ∧ HasSize E.simulator (n ^ C)

/-- **Two parties.** However the inputs of such a circuit are divided between two parties, one of them can learn the
output in a single round of oblivious transfers, with perfect privacy and at polynomial cost. -/
def OneRoundOfTransfers : Prop :=
  ∃ c > (0 : ℝ), ∀ a : ℕ, ∃ C : ℕ, ∀ n ≥ 2, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), Shallow (1 + c) a n f →
    ∀ owner : Fin ℓ → Role, ∃ P : TransferProtocol ℓ k, P.SecurelyComputes owner f (n ^ C)

/-- **Many parties.** Any number of parties can compute such a circuit over private channels in three rounds, with
perfect privacy against a minority, at a cost polynomial in `n` and in their number. -/
def ThreeRounds : Prop :=
  ∃ c > (0 : ℝ), ∀ a : ℕ, ∃ C : ℕ, ∀ n ≥ 2, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), Shallow (1 + c) a n f →
    ∀ parties ≥ 1, ∀ owner : Fin ℓ → Fin parties,
      ∃ P : Protocol ℓ k parties 3, P.SecurelyComputes owner f ((n * parties) ^ C)

/-- **Why keys on wires double** (Section 2). A wire `x` feeds the `t` gates `x ⊕ y g`, whose keys `K g 0` and `K g 1`
are unrelated strings of `L` bits. The evaluator gets a key for `x`, and anything at all that does not depend on `x`.
If it learns the right key of each gate and nothing about the other, the key for `x` has at least `t · L` bits, even
if `x` and `y` are public. -/
def KeysDouble : Prop :=
  ∀ (t L length : ℕ) (Coins Rest : Type) [Finite Coins] [Nonempty Coins]
    (keyForX : (Fin t → Bool → Str L) → Coins → Bool → Str length)
    (rest : (Fin t → Bool → Str L) → Coins → Str t → Rest)
    (evaluate : Bool → Str t → Str length × Rest → Fin t → Str L),
    let view K x y r := (keyForX K r x, rest K r y)
    let wanted (K : Fin t → Bool → Str L) (x : Bool) (y : Str t) g := K g (x ^^ y g)
    (∀ K x y r, evaluate x y (view K x y r) = wanted K x y) →
    (∀ K K' x y, wanted K x y = wanted K' x y → law (view K x y) = law (view K' x y)) →
      t * L ≤ length

end RandomizedEncodings

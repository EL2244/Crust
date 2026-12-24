import AddingPhases.Definitions.BoxCircuits
import AddingPhases.Definitions.Circuits
import AddingPhases.Definitions.Decoding
import AddingPhases.Definitions.OracleAlgorithms

/-!
# What is proved
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Real

/-! ## Section 3: the reduction -/

/-- **Theorem 3.1.** A distinguisher of advantage `ε` gives a decoder for `2L` more checks, where `L` is about `log₂ (1 / ε)`.
For a large distinguisher, size times depth grows by a factor of order `L / ε`. The distinguisher accepts by returning 1. The
decoder has the same kinds of random oracle, and so has none if `K = ∅`. The paper's hats are primes here. -/
def SearchToDecision : Prop :=
  ∀ (K : Set OracleKind) (n r t g d : ℕ) (ε : ℝ), 1 ≤ t → t ≤ n → 0 < ε → ε ≤ 1 / 2 ^ 10 →
  ∀ D : Circuit K (Instance n r) F2, D.Within g d → ε ≤ advantage t (D.prob · 1) →
    let L : ℕ := ⌈logb 2 (1 / ε)⌉₊ + 9
    let g' : ℝ := g + 13 * L * r * (n + 1)
    let d' : ℝ := d + 3 * L + 2 * logb 2 g'
    ∃ (R : Circuit K (Instance n (r + 2 * L)) (Str n)) (size depth : ℕ), R.Within size depth ∧
      1 / 2 < success t R.prob ∧ size * depth < 150 * L / ε * (g' * d') ∧ depth ≤ 7 * L * d'

/-- **Example 3.2.** If decoding with 308 spare checks costs more than 2²⁴⁰, then a distinguisher of size 2⁵⁰ and depth 2³⁰ has
an advantage below 2⁻¹⁴⁵. -/
def WorkedExample : Prop :=
  ∀ K : Set OracleKind,
    (∀ (R : Circuit K (Instance 128000 (64000 + 308)) (Str 128000)) (size depth : ℕ),
      R.Within size depth → size * depth ≤ 2 ^ 240 → success 250 R.prob < 1 / 2) →
    ∀ D : Circuit K (Instance 128000 64000) F2, D.Within (2 ^ 50) (2 ^ 30) → advantage 250 (D.prob · 1) < 1 / 2 ^ 145

/-! ## The number of runs -/

/-- **About `1 / ε` runs of the distinguisher, in parallel** (the front page, and the remark after Theorem 5.1). Two decoders are
fixed in advance and are given a Boolean function as a black box. Whenever its advantage is between `ε` and `2ε`, one of them works.
Together they run it `O(L / ε)` times, and for each run they may spend the `O(L r n)` gates that mix the equations. The rounds are the
paper's: a pass takes two, and a copy makes at most `3L` passes in the first decoder (Section 4.1) and one in the second. The depth
of all the gates together is logarithmic. -/
def FewRunsInParallel : Prop :=
  ∃ C : ℝ, ∀ (n r t : ℕ) (ε : ℝ), 1 ≤ r → 1 ≤ t → t ≤ n → 0 < ε → ε ≤ 1 / 2 ^ 10 →
    let L : ℕ := ⌈logb 2 (1 / ε)⌉₊ + 9
    let mixing : ℕ := L * (r * (n + 1))
    let depth : ℝ := C * (L + logb 2 mixing)
    ∃ first second : BoxCircuit (Instance n r) (Instance n (r + 2 * L)) (Str n),
      first.Within (runs := C / ε) (rounds := 6 * L) (size := C / ε * mixing) depth ∧
      second.Within (runs := C * L / ε) (rounds := 2) (size := C * L / ε * mixing) depth ∧
      ∀ f : Instance n r → F2, advantage t (fun I => if f I = 1 then 1 else 0) ∈ Set.Icc ε (2 * ε) →
        1 / 2 < success t (first.prob f) ∨ 1 / 2 < success t (second.prob f)

/-! ## Section 5: superposition is necessary -/

/-- `R` is a black-box reduction from solving SD(n, r', t) to distinguishing SD(n, r, t) with an advantage of about `ε`. It
decodes with every such distinguisher `f` as its black box, but not with a uniformly random function. It may depend in any way
on its coins and its input, and makes at most `c` classical and `q` superposition evaluations. -/
structure IsBlackBoxReduction {Coins : Type} {n r r' c q : ℕ} (t : ℕ) (ε : ℝ) (coins : Law Coins)
    (R : Coins → Instance n r' → OracleAlgorithm (Instance n r) (Str n) c q) : Prop where
  decodes : ∀ f : Instance n r → F2, advantage t (fun I => if f I = 1 then 1 else 0) ∈ Set.Icc ε (2 * ε) →
    1 / 2 ≤ success t fun I y => coins.ex fun ω => (R ω I).prob f (· = y)
  needs_the_box : (unif (Instance n r → F2)).ex (fun f => success t fun I y => coins.ex fun ω => (R ω I).prob f (· = y)) ≤ 1 / 8

/-- **Theorem 5.1.** A black-box reduction with only classical evaluations makes on the order of `1 / ε²` of them. It can save a
factor `q` on this only by making about `q` evaluations in superposition. -/
def SuperpositionIsNecessary : Prop :=
  ∀ (n r r' t c q : ℕ) (ε : ℝ), t ≤ n → 0 < ε → ε ≤ 1 / 2 ^ 10 → n.choose t * 2 ^ 12 ≤ 2 ^ r →
    2 * logb 2 (1 / ε) + 35 ≤ r * n →
  ∀ (Coins : Type) (coins : Law Coins) (R : Coins → Instance n r' → OracleAlgorithm (Instance n r) (Str n) c q),
    IsBlackBoxReduction t ε coins R → 1 / (121 * ε ^ 2) ≤ (c + q) * max (q : ℝ) 1

/-- **Lemma 5.2.** The behaviour of an algorithm with `c` classical and `q` superposition evaluations changes slowly with the
bias of its black box. The algorithm and the event may depend on any random data that are independent of the box. -/
def BiasIsHardToDetect : Prop :=
  ∀ (X Out Data : Type) [Fintype X] [DecidableEq X] (Ω : Finset X) (c q : ℕ) (data : Law Data)
    (A : Data → OracleAlgorithm X Out c q) (E : Data → Out → Prop) (θ : ℝ), 0 ≤ θ → θ < π / 4 →
    let p (θ : ℝ) : ℝ := (biasedFunction Ω θ).ex fun f => data.ex fun ω => (A ω).prob f (E ω)
    let u : ℝ := c * q
    |arcsin √(p θ) - arcsin √(p 0)| ≤ θ * (2 * q + √u + √(2 * u) + √(2 * u + c))

end AddingPhases

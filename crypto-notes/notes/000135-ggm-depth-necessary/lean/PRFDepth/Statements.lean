import PRFDepth.Machines
/-!
# What is proved

The paper's model counts calls and not running time. This makes the lower bounds stronger than they would be for
polynomial-time constructions and reductions. The section "Polynomial time" says that Turing machines still meet the bounds on
the depth from `2 k` and `k ^ 2` output bits, and the bound on the stretch for an integer base, while it is polynomial.
-/
namespace PRFDepth
open Complexity Cryptography Shared Filter

/-! ## The depth of a pseudorandom function -/

/-- **The depth of GGM is necessary and sufficient.** A length-doubling generator gives a fully black-box pseudorandom
function in `r` rounds if and only if `r = ω(log n)`. The same holds for weak pseudorandom functions. -/
def DepthOfGGM : Prop :=
  ∀ r, (PRFInRounds (pseudorandomness fun k => 2 * k) r ↔ Superlogarithmic r) ∧
    (WeakPRFInRounds (pseudorandomness fun k => 2 * k) r ↔ Superlogarithmic r)

/-- From a generator that stretches `k` bits to `k ^ 2`, the condition is `r = ω(1)`. -/
def DepthOfWideGGM : Prop :=
  ∀ r, (PRFInRounds (pseudorandomness fun k => k ^ 2) r ↔ Tendsto r atTop atTop) ∧
    (WeakPRFInRounds (pseudorandomness fun k => k ^ 2) r ↔ Tendsto r atTop atTop)

/-- The hypothesis of Theorem 4.1, as weakened in Remark 6.2. The oracle stretches by a factor of at most `σ n` at the
lengths that `F` calls, and `(2 σ) ^ r` is below a polynomial at infinitely many `n`. -/
def Construction.HasFewRounds {m : ℕ → ℕ} (F : Construction m) : Prop :=
  ∃ (r w l σ : ℕ → ℕ) (c : ℕ), F.Within r w l ∧ PolyBounded w ∧
    (∀ n, 1 ≤ σ n) ∧ (∀ n k, 1 ≤ k → k ≤ l n → m k ≤ σ n * k) ∧ ∃ᶠ n in atTop, (2 * σ n) ^ r n ≤ n ^ c

/-- **Theorem 4.1.** A construction with few rounds is not a fully black-box pseudorandom function, weak or ordinary. -/
def NoPRFWithFewRounds : Prop :=
  ∀ (m : ℕ → ℕ) (F : Construction m), F.HasPRFSizes → F.HasFewRounds →
    ¬F.IsWeakPRFFrom (pseudorandomness m) ∧ ¬F.IsPRFFrom (pseudorandomness m)

/-- **Theorem 4.1(a).** From a generator with `O(k)` output bits, `ω(log n)` rounds are needed. -/
def RoundsFromLinearStretch : Prop :=
  ∀ m r : ℕ → ℕ, (fun k => (m k : ℝ)) =O[atTop] (fun k => (k : ℝ)) →
    WeakPRFInRounds (pseudorandomness m) r ∨ PRFInRounds (pseudorandomness m) r → Superlogarithmic r

/-- **Theorem 4.1(a).** From a one-way function, `ω(log n)` rounds are needed. -/
def RoundsFromOneWayFunctions : Prop :=
  ∀ r, WeakPRFInRounds oneWayness r ∨ PRFInRounds oneWayness r → Superlogarithmic r

/-- **Theorem 4.1(b).** From a generator of any polynomial stretch, `ω(1)` rounds are needed. -/
def RoundsFromPolynomialStretch : Prop :=
  ∀ m r : ℕ → ℕ, PolyBounded m →
    WeakPRFInRounds (pseudorandomness m) r ∨ PRFInRounds (pseudorandomness m) r → Tendsto r atTop atTop

/-! ## The stretch of a generator -/

/-- **Theorem 4.2.** From a generator with at most `σ k + 1` output bits, a fully black-box generator with
`r = n ^ o(1)` rounds stretches `n` bits to at most `(1 + o(1)) σ ^ r n`. -/
def RoundsBoundStretch : Prop :=
  ∀ (σ : ℝ) (m r : ℕ → ℕ) (G : Construction m), 1 ≤ σ → (∀ᶠ k : ℕ in atTop, m k ≤ σ * k + 1) →
    (∀ n, G.keyLength n = n) → G.HasRounds r → ExponentAtMost r 0 → G.IsPRGFrom (pseudorandomness m) →
    ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop, G.outputLength n ≤ (1 + γ) * σ ^ r n * n

/-- **The law of the introduction**, here for every `r`. From a length-doubling generator, a fully black-box
generator with `r` rounds stretches `n` bits to at most `(1 + o(1)) 2 ^ r n`. -/
def EachRoundAtMostDoubles : Prop :=
  ∀ (r : ℕ → ℕ) (G : Construction fun k => 2 * k),
    (∀ n, G.keyLength n = n) → G.HasRounds r → G.IsPRGFrom (pseudorandomness _) →
    ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop, G.outputLength n ≤ (1 + γ) * 2 ^ r n * n

/-- **Theorem 4.2.** From a one-way function, `n ^ o(1)` rounds stretch `n` bits to at most `(1 + o(1)) n`. For a generator
that adds one bit, this is the case `σ = 1` above. -/
def NoStretchFromOneWayFunctions : Prop :=
  ∀ (r : ℕ → ℕ) (G : Construction fun k => k),
    (∀ n, G.keyLength n = n) → G.HasRounds r → ExponentAtMost r 0 → G.IsPRGFrom oneWayness →
    ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop, G.outputLength n ≤ (1 + γ) * n

/-! ## Constructions

These classical constructions meet the bounds on the depth from `2 k` and `k ^ 2` output bits, and the bound on the stretch
while it is polynomial. They also show that "fully black-box from a generator" is a definition that can be met. -/

/-- **The leaves of the tree.** For an integer `σ ≥ 2`, a fully black-box generator with `r` rounds and no public string
stretches `n` bits to exactly `σ ^ r n`, as long as this is polynomial. Its calls have length at most `n`. -/
def TreeAttainsStretch : Prop :=
  ∀ (σ : ℕ) (r : ℕ → ℕ), 2 ≤ σ → PolyBounded (fun n => σ ^ r n) →
    ∃ G : Construction fun k => σ * k,
      (∀ n, G.Domain n = Unit ∧ G.keyLength n = n ∧ G.outputLength n = σ ^ r n * n) ∧
      G.Within r (fun n => σ ^ r n) (fun n => n) ∧ G.IsPRGFrom (pseudorandomness _)

/-- **Feeding the generator its own output.** With `r` calls, a fully black-box generator stretches `n` bits to
`m (⋯ (m n))`, as long as this, `m` and `r` are polynomial. From one bit of stretch that is `n + r` bits. -/
def IterationAttainsStretch : Prop :=
  ∀ m r : ℕ → ℕ, (∀ k, k ≤ m k) → PolyBounded m → PolyBounded r → PolyBounded (fun n => m^[r n] n) →
    ∃ G : Construction m, (∀ n, G.Domain n = Unit ∧ G.keyLength n = n ∧ G.outputLength n = m^[r n] n) ∧
      G.Within r (fun _ => 1) (fun n => m^[r n] n) ∧ G.IsPRGFrom (pseudorandomness m)

/-- **The base in Theorem 4.2 is exact**, for every real `σ ≥ 1`. From `⌈σ k⌉` output bits, `r` rounds do stretch `n` bits
to `σ ^ r n`, as long as this and `r` are polynomial. -/
def BaseIsExact : Prop :=
  ∀ (σ : ℝ) (r : ℕ → ℕ), 1 ≤ σ → PolyBounded r → PolyBounded (fun n => ⌈σ ^ r n⌉₊) →
    ∃ G : Construction fun k => ⌈σ * k⌉₊, (∀ n, G.Domain n = Unit ∧ G.keyLength n = n ∧ σ ^ r n * n ≤ G.outputLength n) ∧
      G.HasRounds r ∧ G.IsPRGFrom (pseudorandomness _)

/-- **GGM with Levin's hashing.** Suppose that the generator's output holds `2 ^ b` seeds, that `m` and `r` are polynomial,
and that `r b = ω(log n)`. Then `r` calls of length at most `n` compute a fully black-box pseudorandom function whose keys,
inputs and values have `n` bits. -/
def TreeAttainsDepth : Prop :=
  ∀ m b r : ℕ → ℕ, (∀ k, 2 ^ b k * k ≤ m k) → PolyBounded m → PolyBounded r → Superlogarithmic (fun n => r n * b n) →
    ∃ F : Construction m, (∀ n, F.Domain n = Str n ∧ F.keyLength n = n ∧ F.outputLength n = n) ∧ F.HasPRFSizes ∧
      F.Within r (fun _ => 1) (fun n => n) ∧ F.IsPRFFrom (pseudorandomness m) ∧ F.IsWeakPRFFrom (pseudorandomness m)

/-! ## Polynomial time

Here constructions and reductions are Turing machines that run in polynomial time and have no advice, as in the textbooks. A
machine has to know how deep to go, so `r n` is assumed to be computable in time polynomial in `n`. -/

/-- **The depth of GGM is necessary and sufficient** for machines, with keys of `n` bits. -/
def DepthOfGGMInPolyTime : Prop :=
  ∀ r : ℕ → ℕ, PolyTime r → (PolyTimePRFInRounds (fun k => 2 * k) r ↔ Superlogarithmic r) ∧
    (PolyTimeWeakPRFInRounds (fun k => 2 * k) r ↔ Superlogarithmic r)

/-- From a generator that stretches `k` bits to `k ^ 2`, the condition is again `r = ω(1)`. -/
def DepthOfWideGGMInPolyTime : Prop :=
  ∀ r : ℕ → ℕ, PolyTime r → (PolyTimePRFInRounds (fun k => k ^ 2) r ↔ Tendsto r atTop atTop) ∧
    (PolyTimeWeakPRFInRounds (fun k => k ^ 2) r ↔ Tendsto r atTop atTop)

/-- **In `r` rounds the largest stretch is about `σ ^ r`.** From a generator with `σ k` output bits, machines stretch
`n` bits to `σ ^ r n` and to no more than `(1 + o(1)) σ ^ r n`, as long as this is polynomial. -/
def StretchOfGGMInPolyTime : Prop :=
  ∀ (σ : ℕ) (r : ℕ → ℕ), 2 ≤ σ → PolyTime r → PolyBounded (fun n => σ ^ r n) →
    PolyTimePRGInRounds (fun k => σ * k) (fun n => σ ^ r n * n) r ∧
    ∀ M, PolyTimePRGInRounds (fun k => σ * k) M r → ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop, M n ≤ (1 + γ) * σ ^ r n * n

/-- With `r` calls, machines stretch `n` bits to `m (⋯ (m n))`, as long as this is polynomial and `m` can be computed too.
The proof feeds the generator its own output. -/
def IterationInPolyTime : Prop :=
  ∀ m r : ℕ → ℕ, (∀ k, k ≤ m k) → PolyTime m → PolyTime r → PolyBounded (fun n => m^[r n] n) →
    ∃ g, let G := Construction.generator (m := m) (fun n => m^[r n] n) g
      G.Within r (fun _ => 1) (fun n => m^[r n] n) ∧ G.RunsInPolyTime r ∧ ∀ c, G.prgGame.ReducesInPolyTime c

/-- **GGM with Levin's hashing** for machines, when `m`, `b` and `r` can be computed. -/
def TreeInPolyTime : Prop :=
  ∀ m b r : ℕ → ℕ, (∀ k, 2 ^ b k * k ≤ m k) → PolyTime m → PolyTime b → PolyTime r → Superlogarithmic (fun n => r n * b n) →
    ∃ g, let F := Construction.function (m := m) g
      F.Within r (fun _ => 1) (fun n => n) ∧ F.RunsInPolyTime r ∧
        ∀ c, (F.prfGame (· ^ c)).ReducesInPolyTime c ∧ (F.weakPRFGame (· ^ c)).ReducesInPolyTime c

/-- **The limit `n ^ o(1)` in Theorem 4.2 is exact.** From a generator that adds one bit, `n ^ (1 / d)` rounds nearly double the
seed. -/
def RoundLimitIsExact : Prop :=
  ∀ d : ℕ, ∃ r M : ℕ → ℕ, (∀ n ≥ 1, r n ^ d ≤ n) ∧ (∀ n, 2 * n ≤ M n + 2 * r n) ∧ PolyTimePRGInRounds (· + 1) M r

/-- The lower bounds cover every construction that runs in polynomial time, on keys and inputs of polynomial length. -/
def ConstructionsAreCovered : Prop :=
  ∀ (m r : ℕ → ℕ) (F : Construction m) [∀ n, Coded (F.Domain n)], PolyBounded F.keyLength →
    (∃ P, PolyBounded P ∧ ∀ n (x : F.Domain n), codeLength x ≤ P n) → F.RunsInPolyTime r → F.HasRounds r

/-- For a generator of polynomial stretch they also cover every reduction that is a machine: one list of polynomial reductions
holds all the machines. -/
def ReductionsAreCovered : Prop :=
  ∀ (m : ℕ → ℕ) (G : Game m) [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)], PolyBounded m →
    ∃ R : ℕ → Reduction G (pseudorandomness m), (∀ i, (R i).IsPolynomial) ∧
      ∀ M : Machine G, ∃ i, (R i).advantage = M.advantage

/-- From a one-way function, a machine that is given `k`, fair coins and an image finds a preimage no more often than some
polynomial reduction does. -/
def InvertersAreCovered : Prop :=
  ∀ (G : Game fun k => k) [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] (coins : ℕ → ℕ)
    (M : OracleAlgorithm (ℕ × Point × Point) (Point ⊕ Σ n, G.Input n) (Point ⊕ Σ n, G.Output n) Point),
    PolyTime coins → M.IsPolyTime → ∃ R : Reduction G oneWayness, R.IsPolynomial ∧ ∀ f A k,
      ((unif (Str (coins k))).ex fun c => (unif (Str k)).pr fun z =>
        f.answer (M.run (G.both f A) (k, ⟨_, c⟩, f.answer ⟨k, z⟩)) = f.answer ⟨k, z⟩) ≤ R.advantage f A k

/-! ## Further results of Section 6 -/

/-- **Proposition 6.1.** Let a reduction make at most `2 ^ ⌊k / 32⌋` calls of bounded length, and ask the distinguisher
only at parameters `n` with `8 e n ≤ k`. Then there are an oracle and a distinguisher that accepts all outputs, accepts at
most half of all pairs when the output is long, and is useless to the reduction. -/
def UselessDistinguisher : Prop :=
  ∀ (m r w l e σ L : ℕ → ℕ) (G : Construction m) (R : Reduction G.prgGame (pseudorandomness m)),
    (∀ n, G.keyLength n = n) → G.Within r w l → (∀ n, 2 * (r n * w n) ≤ 2 ^ e n) →
    (∀ n, 1 ≤ σ n) → (∀ n k, 1 ≤ k → k ≤ l n → m k ≤ σ n * k) →
    (∀ k, R.Within k (2 ^ (k / 32)) fun q => q.length ≤ L k ∧ ∀ n u, q = .adversary n u → 8 * e n ≤ k) →
    ∃ (f : Oracle m) (T : G.prgGame.Adversary),
      (∀ n seed c, T n (c, G.eval n f seed c) = true) ∧
      (∀ n ≥ 384, (2 * σ n) ^ r n * (2 * n + r n) ≤ G.outputLength n → (unif _).pr (T n · = true) ≤ 1 / 2) ∧
      ∀ k ≥ 384, |R.advantage f T k| ≤ 1 / 2 ^ (k / 32)

/-- **Remark 6.3.** If the construction in Proposition 6.1 makes polynomially many calls, then one such distinguisher is
useless to a whole list of polynomial reductions. Here "all large `n`" takes the place of `n ≥ 384`. -/
def DistinguisherDefeatsLists : Prop :=
  ∀ (m r w l σ : ℕ → ℕ) (G : Construction m), (∀ n, G.keyLength n = n) → G.Within r w l → PolyBounded (fun n => r n * w n) →
    (∀ n, 1 ≤ σ n) → (∀ n k, 1 ≤ k → k ≤ l n → m k ≤ σ n * k) →
    ∀ R : ℕ → Reduction G.prgGame (pseudorandomness m), (∀ i, (R i).IsPolynomial) →
    ∃ (f : Oracle m) (T : G.prgGame.Adversary),
      (∀ n seed c, T n (c, G.eval n f seed c) = true) ∧
      (∀ᶠ n in atTop, (2 * σ n) ^ r n * (2 * n + r n) ≤ G.outputLength n → (unif _).pr (T n · = true) ≤ 1 / 2) ∧
      ∀ i, Negligible ((R i).advantage f T)

/-- **Remark 6.3.** Theorem 4.1 holds even if the reduction to the generator is chosen from a countable list after the
oracle and the adversary. -/
def NoReductionChosenAfterwards : Prop :=
  ∀ (m : ℕ → ℕ) (F : Construction m), F.HasPRFSizes → F.HasFewRounds →
    ∃ c, (F.weakPRFGame (· ^ c)).Defeats c (pseudorandomness m) ∧ (F.prfGame (· ^ c)).Defeats c (pseudorandomness m)

/-- **Remark 6.3.** So for a generator of polynomial stretch, the reduction may be any machine, chosen after the oracle and
the adversary. -/
def NoMachineChosenAfterwards : Prop :=
  ∀ (m : ℕ → ℕ) (F : Construction m) [∀ n, Coded (F.Domain n)], PolyBounded m → F.HasPRFSizes → F.HasFewRounds →
    ∃ c, (F.weakPRFGame (· ^ c)).DefeatsMachines c ∧ (F.prfGame (· ^ c)).DefeatsMachines c

end PRFDepth

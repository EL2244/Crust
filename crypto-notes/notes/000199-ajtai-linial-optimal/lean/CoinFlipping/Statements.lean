import CoinFlipping.Definitions

/-!
# Statements

The results of "The Ajtai–Linial coin flip is optimal", with the paper's constants. Each is proved as the theorem of
the same name with a small initial, and the README says where.
-/

namespace CoinFlipping

open Filter MeasureTheory Real

/-! ## One round of uniform bits -/

/-- **Theorem 1.1.** For every function of `n` uniform bits, some `O(n / log² n)` players can force one of the two
values with probability `1 - η`. -/
def OneRound : Prop :=
  ∀ (n : ℕ) (η : ℝ), 2 ≤ n → 0 < η → η < 1 / 2 → ∀ f : (Fin n → Bool) → Bool,
    ∃ (b : Bool) (Q : Finset (Fin n)), Q.card ≤ 10 ^ 6 / η ^ 4 * (n / logb 2 n ^ 2) ∧
      1 - η ≤ (unif (Fin n → Bool)).pr (CanForce Q f b)

/-- **Theorem 2.1.** A function of total influence at most `K` has a team of `exp (O(√K))` players whose influence is
at least its variance less `θ`. -/
def InfluentialTeam : Prop :=
  ∀ (n : ℕ) (K θ : ℝ), 1 ≤ K → 0 < θ → θ ≤ 1 → ∀ f : (Fin n → Bool) → Bool,
    let μ := unif (Fin n → Bool)
    totalInfluence μ f ≤ K → ∃ Q : Finset (Fin n), Q.card ≤ exp (112 * √K / θ) ∧
      μ.variance (fun x => if f x then 1 else 0) - θ ≤ influence μ f Q

/-- **Theorem 8.1.** If `A` and `B` are disjoint and `A` has total influence at most `K`, then a team of
`exp (O(√K))` players can often leave `A` or leave `B`. -/
def TwoSets : Prop :=
  ∀ (n : ℕ) (K θ : ℝ), 1 ≤ K → 0 < θ → θ ≤ 1 → ∀ A B : Set (Fin n → Bool), Disjoint A B →
    let μ := unif (Fin n → Bool)
    totalInfluence μ (· ∈ A) ≤ K → ∃ Q : Finset (Fin n), Q.card ≤ exp (112 * √K / θ) ∧
      μ.pr (· ∈ A) * μ.pr (· ∈ B) - θ ≤ μ.pr (CanLeave Q A) + μ.pr (CanLeave Q B)

/-- **Graph properties** (end of Section 7). A function of a graph on `v` vertices that is invariant under permutations
of the vertices has variance `O(I(f) / log² v)`. -/
def GraphProperties : Prop :=
  ∃ C : ℝ, ∀ v ≥ 2, ∀ f : (Edge v → Bool) → Bool, (∀ ρ x, f (x ∘ Edge.map ρ) = f x) →
    let μ := unif (Edge v → Bool)
    μ.variance (fun x => if f x then 1 else 0) ≤ C * totalInfluence μ f / logb 2 v ^ 2

/-! ## One round of long messages

The messages come from arbitrary probability spaces, where the paper takes each to be countable or `[0, 1]`. -/

/-- **Theorem 1.2.** The bound of Theorem 1.1 holds for messages of any length, with a larger constant. -/
def LongMessages : Prop :=
  ∀ (n : ℕ) (η : ℝ), 2 ≤ n → 0 < η → η < 1 / 2 →
  ∀ (X : Fin n → Type) [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → Bool), Measurable f →
    ∃ (b : Bool) (Q : Finset (Fin n)), Q.card ≤ 10 ^ 8 / η ^ 4 * (n / logb 2 n ^ 2) ∧ 1 - η ≤ forceProb μ Q f b

/-- **Theorem 9.1.** A random fraction `β` of the players can force a value with the help of `exp (O(1 / √β))` chosen
ones. -/
def RandomCoalition : Prop :=
  ∀ (n : ℕ) (β η : ℝ), 0 < β → β < 1 → 0 < η → η < 1 →
  ∀ (X : Fin n → Type) [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → Bool), Measurable f →
    ∃ (b : Bool) (H : Finset (Fin n)), H.card ≤ exp (600 / (η ^ 2 * √β)) ∧
      1 - η ≤ (randomSubset (Fin n) β).ex fun R => forceProb μ (H ∪ R) f b

/-- **Theorem 10.1.** With more chosen players, still independent of `n`, they can force one of `M` values. The
logarithm here is the natural one. -/
def ManyValues : Prop :=
  ∀ (n M : ℕ) (β η : ℝ), 0 < β → β ≤ 1 → 0 < η → η ≤ 1 →
  ∀ (X : Fin n → Type) [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → Fin M), Measurable f →
    ∃ (b : Fin M) (H : Finset (Fin n)), H.card ≤ (40 / β) ^ ⌈24 * log (2 * M) / (β * η)⌉₊ ∧
      1 - η ≤ (randomSubset (Fin n) β).ex fun R => forceProb μ (H ∪ R) f b

/-! ## Many rounds -/

/-- **Theorem 1.3.** In every `r`-round protocol, some `O(n / (log⁽ʳ⁾ n)²)` players can force a value of the coin.
The constant does not depend on `r`. -/
def ManyRounds : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ n r : ℕ, 1 ≤ r → 1 ≤ iterLog r n → ∀ (Msg : Type) (P : Protocol n r Msg Bool),
    ∃ (b : Bool) (Q : Finset (Fin n)), Q.card ≤ C * n / iterLog r n ^ 2 ∧ P.CanForce Q (· = b) (1 - η)

/-- **Theorem 1.4, for coin flipping.** With at most `log* n - O(1)` rounds, some `ε n` players can force a value. -/
def CoinNeedsLogStar : Prop :=
  ∀ ε > (0 : ℝ), ∃ c : ℕ, ∀ n r : ℕ, 1 ≤ r → r + c ≤ logStar n → ∀ (Msg : Type) (P : Protocol n r Msg Bool),
    ∃ (b : Bool) (Q : Finset (Fin n)), Q.card ≤ ε * n ∧ P.CanForce Q (· = b) (1 - ε)

/-- **Theorem 1.4, for leader election.** With at most `log* n - O(1)` rounds, some `ε n` players can have one of
themselves elected. -/
def ElectionNeedsLogStar : Prop :=
  ∀ ε > (0 : ℝ), ∃ c : ℕ, ∀ n r : ℕ, 1 ≤ r → r + c ≤ logStar n → ∀ (Msg : Type) (P : Protocol n r Msg (Fin n)),
    ∃ Q : Finset (Fin n), Q.card ≤ ε * n ∧ P.CanForce Q (· ∈ Q) (1 - ε)

/-- **Theorem 11.1.** Within `(1 - ε) log* n` rounds, some `ε n` players can prevent Byzantine agreement with
probability `1 - ε`. -/
def AgreementNeedsLogStar : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ (1 - ε) * logStar n →
    ∀ (Msg : Type) (P : AgreementProtocol n Msg),
      ∃ (input : Fin n → Bool) (Q : Finset (Fin n)) (σ : Strategy Q (Fin n → Msg)),
        Q.card ≤ ε * n ∧ 1 - ε ≤ prob (P.outputs input σ r) fun output => ¬Agreed Q input output

/-! ## The bounds are optimal

The paper quotes or sketches these constructions. They are proved here too. -/

/-- **Equation (2.1), the theorem of Ajtai and Linial.** There is a nearly balanced function on which every coalition
`Q` has influence `O(|Q| log² n / n)`. -/
def AjtaiLinial : Prop :=
  ∃ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool,
    let μ := unif (Fin n → Bool)
    |μ.pr (f · = true) - 1 / 2| ≤ δ ∧ ∀ Q, influence μ f Q ≤ C * Q.card * logb 2 n ^ 2 / n

/-- **Theorem 1.1 is optimal.** For some function of `n` uniform bits, no coalition of `c n / log² n` players can force
a value with probability `1 - η`. -/
def OneRoundIsOptimal : Prop :=
  ∀ η < (1 / 2 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool, ∀ (b : Bool) (Q : Finset (Fin n)),
    Q.card ≤ c * (n / logb 2 n ^ 2) → (unif (Fin n → Bool)).pr (CanForce Q f b) < 1 - η

/-- **Remark 10.6.** Once `log⁽ʳ⁾ n` is large, there is an `r`-round protocol, with messages of about `log n` bits, in
which a coalition `Q`, whatever it sends, biases the coin by `O(|Q| (log⁽ʳ⁾ n)² / n) + o(1)`. The constants do not
depend on `r`. -/
def Committees : Prop :=
  ∃ C : ℝ, ∀ δ > (0 : ℝ), ∃ L : ℝ, ∀ n r : ℕ, 1 ≤ r → L ≤ iterLog r n → ∃ P : Protocol n r ℕ Bool,
    (∀ t i, ∀ m ∈ (P.message t i).support, m ≤ n) ∧
    ∀ (Q : Finset (Fin n)) (σ : Strategy Q ℕ) (b : Bool),
      prob (P.outcome σ) (· = b) ≤ 1 / 2 + δ + C * Q.card * iterLog r n ^ 2 / n

/-- **The best `r`-round protocols tolerate `Θ(n / (log⁽ʳ⁾ n)²)` corrupted players.** One protocol withstands whatever a
small coalition sends, and every protocol falls to a larger one that sends only messages of positive probability. -/
def OptimalTolerance : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ r ≥ 1, ∀ᶠ n : ℕ in atTop,
    (∃ P : Protocol n r ℕ Bool, ∀ (Q : Finset (Fin n)) (σ : Strategy Q ℕ) (b : Bool),
      Q.card ≤ c * n / iterLog r n ^ 2 → prob (P.outcome σ) (· = b) < 1 - η) ∧
    ∀ (Msg : Type) (P : Protocol n r Msg Bool), ∃ (b : Bool) (Q : Finset (Fin n)),
      Q.card ≤ C * n / iterLog r n ^ 2 ∧ P.CanForce Q (· = b) (1 - η)

/-- **`log* n` rounds suffice** for a nearly fair coin when a small constant fraction of the players is corrupted. -/
def LogStarSuffices : Prop :=
  ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ r ≤ logStar n, ∃ P : Protocol n r ℕ Bool,
    ∀ (Q : Finset (Fin n)) (σ : Strategy Q ℕ) (b : Bool), Q.card ≤ ε * n → prob (P.outcome σ) (· = b) ≤ 1 / 2 + δ

/-- **Theorem 1.1 cannot prescribe the value** (Section 2.2). There is a nearly balanced function on which it takes
`Ω(n / log n)` players to make `false` noticeably more likely. -/
def ValueCannotBePrescribed : Prop :=
  ∀ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → Bool,
    let μ := unif (Fin n → Bool)
    1 / 2 - δ ≤ μ.pr (f · = false) ∧
      ∀ Q : Finset (Fin n), Q.card ≤ c * n / logb 2 n → μ.pr (CanForce Q f false) ≤ 1 / 2 + δ

/-- **The exponent `√K` in Theorem 2.1 is optimal** (Section 2.2). -/
def SquareRootIsOptimal : Prop :=
  ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ K : ℝ in atTop, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let μ := unif (Fin n → Bool)
    totalInfluence μ f ≤ K ∧ |μ.pr (f · = true) - 1 / 2| ≤ δ ∧
      ∀ Q : Finset (Fin n), Q.card ≤ exp (c * √K) → influence μ f Q ≤ δ

/-- **The nations of tribes** (Section 2.2). There are `2 ^ h` nations, each with `m` tribes of `t` players, and the coin
is `true` if in every nation some tribe votes `true` unanimously. Suppose that the coin is roughly fair, as it is for some
`m` (`NationsOfTribes.exists_fair`). Then `m = Θ(h 2ᵗ)`, the total influence is `K = Θ(h t)`, and some `exp (O(√K))`
players can always force a value. -/
def NationsOfTribes : Prop :=
  ∃ C > (0 : ℝ), ∀ h m t : ℕ, 1 ≤ h → 1 ≤ t →
    let f (x : Fin (2 ^ h) × Fin m × Fin t → Bool) : Bool := ∀ nation, ∃ tribe, ∀ member, x (nation, tribe, member)
    let K := totalInfluence (unif _) f
    |(unif _).pr (f · = true) - 1 / 2| ≤ 1 / 4 →
      (h * 2 ^ t / C ≤ m ∧ m ≤ C * (h * 2 ^ t)) ∧ (h * t / C ≤ K ∧ K ≤ C * (h * t)) ∧
      ∃ b Q, Q.card ≤ exp (C * √K) ∧ ∀ x, CanForce Q f b x

end CoinFlipping

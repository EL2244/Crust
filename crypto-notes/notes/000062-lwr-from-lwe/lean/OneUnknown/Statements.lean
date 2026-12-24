import OneUnknown.Definitions.Reductions
import Shared.Probability.Gaussian.Definitions

/-!
# The results of the paper

Most have the form `Reduces source target budget bound`. The letters are the paper's: `n` unknowns, `m` samples, and
rounding from the modulus `q` to the modulus `p` with the offset `o`. The paper promises only polynomial time, so no
effort has gone into the factor 100 in some of the step counts. A name that ends in `.Numerical` is the numerical case
printed after the result.
-/

noncomputable section
namespace OneUnknown
open Matrix Cryptography

/-! ## Section 3: the theorem -/

/-- **Theorem 3.4.** LWE with errors uniform on a rounding interval reduces to LWR with one more unknown and as many
samples, for decision and for search. -/
def Rounding : Prop :=
  ∀ (n m q k p : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ), q = k * p →
    let ξ := roundingError k p o
    let budget : Budget := { modulus := q, steps := (2 * m + 1) * (n + 3) }
    Reduces (LWE n m q ξ) (LWR (n + 1) m q p o) budget (fun ε => ε + ν q ^ n) ∧
    Reduces (searchLWE n m q ξ) (searchLWR (n + 1) m q p o) budget (fun ε => ε + ν q ^ n)

/-- Rounding from `2 ^ 13` to the nearest value modulo `2 ^ 10`. The errors are uniform on `[-3, 4]`. -/
def Rounding.Numerical : Prop :=
  Reduces (LWE 768 1536 (2 ^ 13) (interval 8 4)) (LWR 769 1536 (2 ^ 13) (2 ^ 10) (2 ^ 12))
    { modulus := 2 ^ 13, steps := 2 ^ 23 } fun ε => ε + 2⁻¹ ^ 768

/-! ## Section 4: the way back -/

/-- **Proposition 4.1.** For search, the converse holds up to a factor `q`. -/
def Converse : Prop :=
  ∀ (n m q k p : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ), q = k * p →
    Reduces (searchLWR (n + 1) m q p o) (searchLWE n m q (roundingError k p o))
      { modulus := q, steps := 4 * m + 1 } fun ε => q * ε

/-! ## Section 5: from the theorem to a key exchange -/

/-- **Theorem 5.1.** If an error is added before rounding, then it and the rounding error both count. -/
def NoiseThenRounding : Prop :=
  ∀ (n m q k p : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ) (ψ : Law ℤ), q = k * p →
    Reduces (LWE n m q (convolution (roundingError k p o) ψ)) (roundedLWE (n + 1) m q p o (unif _) ψ)
      { modulus := q, steps := (2 * m + 1) * (n + 3) } fun ε => ε + ν q ^ n

/-- Rounding off one bit of each label takes the place of one of the 16 coins of `Bin_8`. -/
def NoiseThenRounding.Numerical : Prop :=
  Reduces (LWE 640 1280 (2 ^ 15) (centeredBinomial 8))
    (roundedLWE 641 1280 (2 ^ 15) (2 ^ 14) (2 ^ 14) (unif _) (fairBits 15 8))
    { modulus := 2 ^ 15, steps := 2 ^ 21 } fun ε => ε + 2⁻¹ ^ 640

/-- **Theorem 5.2.** The secret may be short, if it is drawn like the errors of the source. If `ψ` is always 0, the
target is LWR with a secret that is drawn like the rounding error. -/
def ShortSecretRounding : Prop :=
  ∀ (n m q k p g : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ) (ψ : Law ℤ), q = k * p → IsPrimePow q → 1 ≤ g →
    let φ := convolution (roundingError k p o) ψ
    Reduces (LWE n (n + 2 * g + m) q φ) (roundedLWE (n + 1) m q p o ((modulo q φ).iid _) ψ)
      { modulus := q, steps := 100 * (n + g + m) ^ 3 }
      fun ε => (ε + nonUnit (modulo q φ) ^ n) / (1 - 2⁻¹ ^ g) ^ 2

/-- **Theorem 5.3.** In the key exchange, `(A, C, B, K)` looks uniform. -/
def RoundedBothSides : Prop :=
  ∀ (n m q k p t l l' g : ℕ) [NeZero q] [NeZero k] [NeZero p] [NeZero t] (o o' : ℤ),
    q = k * p → IsPrimePow q → k * t ∣ p → (k : ℤ) ∣ o' / t - o / p → 1 ≤ g → 2 * n + l + 1 + 2 * g ≤ m →
    let ξ := roundingError k p o
    Reduces (LWE n m q ξ)
      (versusUniform ((exchange (n + 1) l l' q p t o o' ξ).map fun (_X, A, C, B, K) => (A, C, B, K)))
      { modulus := q, steps := 100 * (m + l') ^ 3, programs := l + l' }
      fun ε => (l + l') * (ε + nonUnit (modulo q ξ) ^ n) / (1 - 2⁻¹ ^ g) ^ 2

/-- The numerical case of the exchange, in which Bob sends a key of 128 bits, written as a matrix `M` (Section 7.3).
The result is what the eavesdropper sees, followed by the key that Alice reads. -/
def sendKey (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) := do
  let (X, A, C, B, K) ← exchange 977 8 8 (2 ^ 15) (2 ^ 12) (2 ^ 6) (2 ^ 14) 2304 (interval 8 4)
  let masked := K + M.map fun x => (16 * x.val : ZMod (2 ^ 6))
  let estimate := masked.map (fun x => (64 * x.val : ZMod (2 ^ 12))) - X.map (Int.cast : ℤ → ZMod (2 ^ 12)) * B
  pure ((A, C, B, masked), estimate.map (roundTo 4 (2 ^ 11)))

/-- Whatever the key, all that the eavesdropper sees looks uniform. (For `M = 0` she sees `(A, C, B, K)`.) -/
def RoundedBothSides.Numerical : Prop :=
  ∀ M, Reduces (LWE 976 1985 (2 ^ 15) (interval 8 4)) (versusUniform ((sendKey M).map fun (seen, _read) => seen))
    { modulus := 2 ^ 15, steps := 2 ^ 40, programs := 16 } fun ε => 16.01 * (ε + 2⁻¹ ^ 976)

/-- **Section 7.3.** Alice reads the key that Bob sent, except with probability `2⁻⁷⁸`. -/
def AliceRecoversKey : Prop := ∀ M, (sendKey M).pr (fun (_seen, read) => read ≠ M) ≤ 2⁻¹ ^ 78

/-! ## Section 6: starting from narrow errors -/

/-- **Proposition 6.1.** Narrower errors cost `J` unknowns besides that of Theorem 3.4. Each sample needs one of them
with probability `2 η / k`, and `τ` is the probability that they run out. -/
def FewMoreUnknowns : Prop :=
  ∀ (n m q k p J η : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ) (ψ : Law ℤ),
    q = k * p → 1 ≤ J → J ≤ n → Narrow η ψ → 2 * η < k →
    let τ := (binomial m (2 * η / k)).pr (J < ·)
    let budget : Budget := { modulus := q, steps := 100 * (n + m) ^ 3 }
    let bound (ε : ℝ) := ε + τ + (2 * J + 1) * ν q ^ (n - J + 1)
    Reduces (LWE n m q ψ) (LWR (n + J + 1) m q p o) budget bound ∧
    Reduces (searchLWE n m q ψ) (searchLWR (n + J + 1) m q p o) budget bound

/-- Rounding from 22 bits to 8 costs 35 unknowns, if the errors are from `Bin_2`. -/
def FewMoreUnknowns.Numerical : Prop :=
  ∀ o, Reduces (LWE 1024 4096 (2 ^ 22) (centeredBinomial 2)) (LWR (1024 + 35) 4096 (2 ^ 22) (2 ^ 8) o)
    { modulus := 2 ^ 22, steps := 2 ^ 44 } fun ε => ε + 2⁻¹ ^ 134

/-- **Theorem 6.2.** If the rounding is coarse enough, it costs no unknown, whether or not `p` divides `q`, but the
bound has a square root. Part (a) uses three more samples, and part (b) uses none. The largest modulus is written
`max q p` because `η = 0` allows `p > q`. -/
def SameDimensionRounding : Prop :=
  ∀ (n m q p η : ℕ) [NeZero q] [NeZero p] (o : ℤ) (ψ : Law ℤ),
    2 ≤ n → 1 ≤ m → Narrow η ψ → MedianZero ψ → 2 * m * η * p ≤ q →
    let budget : Budget := { modulus := max q p, steps := 100 * (m + 1) * (n + 1), calls := 2 }
    let bound (θ ε : ℝ) := (√(8 * θ ^ 3 * (ε + 2 * ν q ^ (n - 1))) + ν q ^ n) / (1 - ν q)
    (∀ θ > 0, (∃ x, 1 / θ ≤ (modulo q ψ).mass x) → Reduces (LWE n (m + 3) q ψ) (LWR n m q p o) budget (bound θ)) ∧
    Reduces (LWE n m q ψ) (LWR n m q p o) budget (bound q)

/-- The same example in the same dimension. -/
def SameDimensionRounding.Numerical : Prop :=
  ∀ o, Reduces (LWE 1024 4099 (2 ^ 22) (centeredBinomial 2)) (LWR 1024 4096 (2 ^ 22) (2 ^ 8) o)
    { modulus := 2 ^ 22, steps := 2 ^ 29, calls := 2 } fun ε => 25 * √ε + 2⁻¹ ^ 500

/-- The paper cuts the tails of a Gaussian. This is Theorem 6.2 for the uncut one, with the weights `exp (-x² / 2σ²)` on
all integers. For any cutoff `η`, an error lies outside `[-η, η]` with probability at most `tail`, and each sample adds
that to `ε`. Part (a) takes `θ = 2 η + 1`. -/
def SameDimensionRounding.FromGaussian : Prop :=
  ∀ (n m q p η : ℕ) [NeZero q] [NeZero p] (o : ℤ) (σ : ℝ), 2 ≤ n → 1 ≤ m → 0 < σ → 2 * m * η * p ≤ q →
    let gaussianLWE (samples : ℕ) := versusUniform (lwe q n samples (discreteGaussianMod q σ)).sample
    let tail := 2 * Real.exp (-(η + 1) ^ 2 / (2 * σ ^ 2))
    let budget : Budget := { modulus := max q p, steps := 100 * (m + 1) * (n + 1), calls := 2 }
    let bound (θ ε : ℝ) := (√(8 * θ ^ 3 * (ε + 2 * ν q ^ (n - 1))) + ν q ^ n) / (1 - ν q)
    Reduces (gaussianLWE (m + 3)) (LWR n m q p o) budget (fun ε => bound (2 * η + 1) (ε + (m + 3) * tail)) ∧
    Reduces (gaussianLWE m) (LWR n m q p o) budget (fun ε => bound q (ε + m * tail))

/-! ## Tests of the definitions -/

/-- `ξ` deserves its name: it is the law of `k ⌊x⌉ - x` for a uniform `x`. -/
def RoundingErrorLaw : Prop :=
  ∀ (q k p : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ), q = k * p →
    (unif (ZMod q)).map (fun x => k * (roundTo p o x).val - x) = modulo q (roundingError k p o)

/-- If anything is rounded off, then the paper's `ν_ξ` and `ν_φ` are at most one half. So their `n`th powers, in
Theorems 5.2 and 5.3, are exponentially small. -/
def ErrorsAreOftenUnits : Prop :=
  ∀ (q k p : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ) (ψ : Law ℤ), q = k * p → IsPrimePow q → 2 ≤ k →
    let ξ := roundingError k p o
    nonUnit (modulo q ξ) ≤ 2⁻¹ ∧ nonUnit (modulo q (convolution ξ ψ)) ≤ 2⁻¹

/-- Binomial errors, and Gaussian errors of any width with their tails cut at `η`, meet the hypotheses of Section 6. -/
def StandardErrors : Prop :=
  ∀ (η : ℕ) (σ : ℝ), ∀ ψ ∈ [centeredBinomial η, truncatedGaussian σ η], Narrow η ψ ∧ MedianZero ψ

attribute [local instance] Data.bits in
/-- A program can do no more than a circuit. A reduction carries hardness against Boolean circuits from the source to
the target, for decision and for search, and each step costs a number of gates that is cubic in the length of the
modulus. -/
def ReductionsPreserveHardness : Prop :=
  ∀ {X' X : Type} [Data X'] [Data X] (budget : Budget) (bound : ℝ → ℝ) (S : ℕ) (ε : ℝ),
    let S' := budget.calls * S + budget.steps * gatesPerStep budget.modulus
    (∀ (real' random' : Law X') (real random : Law X),
      Reduces (distinguish real' random') (distinguish real random) budget bound →
      real' ≈[S', ε] random' → real ≈[S, bound ε] random) ∧
    (∀ {Y' Y : Type} [Data Y'] [Data Y] (source : Law (X' × Y')) (target : Law (X × Y)),
      Reduces (find source) (find target) budget bound →
      Unpredictable source S' ε → Unpredictable target S (bound ε))

/-- For example, here is the decision half of Theorem 3.4 with no mention of programs. If circuits of size
`S + O(m n log³ q)` have advantage at most `ε` on LWE, then those of size `S` have advantage at most `ε + ν ^ n` in
telling an LWR instance from uniform. -/
def Rounding.ForCircuits : Prop :=
  ∀ (n m q k p S : ℕ) [NeZero q] [NeZero k] [NeZero p] (o : ℤ) (ε : ℝ), q = k * p →
    (lwe q n m (modulo q (roundingError k p o))).DecisionHard (S + (2 * m + 1) * (n + 3) * gatesPerStep q) ε →
    (plantedLWR (n + 1) m q p o).map Prod.fst ≈[S, ε + ν q ^ n] unif _

/-- And here is the numerical case of the key exchange, in which the reduction costs `2 ^ 59` gates. -/
def RoundedBothSides.ForCircuits : Prop :=
  ∀ (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) (S : ℕ) (ε : ℝ),
    (lwe (2 ^ 15) 976 1985 (modulo (2 ^ 15) (interval 8 4))).DecisionHard (S + 2 ^ 59) ε →
    (sendKey M).map (fun (seen, _read) => seen) ≈[S, 16.01 * (ε + 2⁻¹ ^ 976)] unif _

end OneUnknown

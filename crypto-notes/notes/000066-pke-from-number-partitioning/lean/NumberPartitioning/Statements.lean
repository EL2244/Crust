import NumberPartitioning.Definitions.Problems
import NumberPartitioning.Definitions.Encryption
import NumberPartitioning.Definitions.Scheme
import NumberPartitioning.Definitions.Relations
import NumberPartitioning.Definitions.BlockReduction

/-!
# Public-key encryption from number partitioning: the statements

`AtSize (2 ^ ·)` means that for all large `ℓ` the error, and the advantage of every circuit of size `2 ^ ℓ`, are at most
`2 ^ (-ℓ)`. `Polynomially` means the same with every polynomial in place of `2 ^ ℓ`.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Filter Real

/-! ## The three results -/

/-- **Theorem 4.2(a).** If for some `C` it is hard to cancel `C log² N` bits in a random list, then public-key encryption
exists. -/
def EncryptionFromPartitioning : Prop :=
  ∀ C : ℝ, PartitioningIsHard (fun N => C * logb 2 N ^ 2) → PostQuantumEncryptionExists (AtSize (2 ^ ·))

/-- **Theorem 4.2(b).** Against circuits of polynomial size, it is enough that `g N` bits are hard to cancel for some
`g = o(log³ N / log log N)`. -/
def EncryptionFromWeakerPartitioning : Prop :=
  ∀ g : ℕ → ℝ, g =o[atTop] (fun N => logb 2 N ^ 3 / logb 2 (logb 2 N)) → PartitioningIsHard g →
    PostQuantumEncryptionExists Polynomially

/-- **Theorem 6.1, last claim.** Given the published theorem on block reduction, it is also enough that balancing is hard in
the worst case. -/
def EncryptionFromBalancing : Prop :=
  BlockReduction → ∀ C : ℝ, BalancingIsHard C → PostQuantumEncryptionExists (AtSize (2 ^ ·))

/-! ## The scheme and the reduction (the body of Theorem 4.2) -/

/-- The numbers `P_t(b)` are the probabilities of a distribution. -/
def NoiseIsADistribution : Prop := ∀ (P : Parameters) (t : ℝ), (P.noise t).mass = P.blur t

/-- The scheme errs with probability at most `e ^ (-m)`, and rounding adds at most `4 ^ (-m)`. -/
def SchemeIsCorrect : Prop :=
  ∀ P : Parameters, P.scheme.Correct (exp (-P.m)) ∧ ∀ E, P.IsRounding E → E.Correct (exp (-P.m) + 1 / 4 ^ P.m)

/-- Some Turing machines run in time `poly(R, m)` and, whenever `R ≤ 2 ^ m`, carry out the scheme up to rounding. They then
also have Boolean circuits of size `R poly(m)`. -/
def SchemeIsEfficient : Prop :=
  ∃ (E : ∀ P : Parameters, P.Scheme) (c : ℕ),
    (Samplable fun P => (E P).gen) ∧ (PPT fun P => Function.uncurry (E P).enc) ∧
    (Efficient fun P => Function.uncurry (E P).dec) ∧
    ∀ P : Parameters, P.R ≤ 2 ^ P.m → P.IsRounding (E P) ∧ (E P).HasSize (P.R * P.m ^ c)

/-- An adversary of size `B` with advantage `1 / B` gives a circuit of size `N poly(m)` that almost always cancels `m / 2`
bits in a random list of `N ≥ B ^ 35` numbers. -/
def AdversaryGivesPartition : Prop :=
  ∃ c : ℕ, ∀ (P : Parameters) (E : P.Scheme) (B N : ℕ), P.IsRounding E →
    max P.R (P.m ^ P.k) ≤ B → (B : ℝ) ≤ 2 ^ (P.m / 100 : ℝ) → BrokenAtSize E B → B ^ 35 ≤ N → N ≤ 2 ^ P.m →
      CanPartition N (precision := 3 * P.m + 1) (size := N * P.m ^ c) (discrepancy := 2 ^ (-(P.m / 2 : ℝ)))
        (probability := 1 - 1 / 2 ^ P.m)

/-! ## The scheme at the parameters of Section 5.6 -/

/-- The modulus has `m` bits, and both `R` and `m ^ k` are at most `2 ^ ℓ`. -/
def Parameters.Fits (P : Parameters) (m ℓ : ℕ) : Prop := P.m = m ∧ max P.R (P.m ^ P.k) ≤ 2 ^ ℓ

/-- Some parameters fit, and with any that do, circuits of size `S` have advantage at most `ε` against the scheme. -/
def SchemeIsSecure (m ℓ S : ℕ) (ε : ℝ) : Prop :=
  (∃ P : Parameters, P.Fits m ℓ) ∧ ∀ (P : Parameters) (E : P.Scheme), P.Fits m ℓ → P.IsRounding E → QuantumSecure E S ε

/-- The scheme of part (a) has `m = 2450 C ℓ²`. -/
def SchemeOfPartA : Prop :=
  ∀ C : ℕ, 1 ≤ C → PartitioningIsHard (fun N => C * logb 2 N ^ 2) →
    AtSize (2 ^ ·) fun ℓ => SchemeIsSecure (2450 * C * ℓ ^ 2) ℓ

/-- It needs only polynomially many copies, but the degree of that polynomial is at least `68000 C`. -/
def DegreeIsEnormous : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ᶠ ℓ : ℕ in atTop,
    (∃ P : Parameters, P.Fits (2450 * C * ℓ ^ 2) ℓ ∧ P.R ≤ ℓ ^ (290000 * C)) ∧
    ∀ P : Parameters, P.Fits (2450 * C * ℓ ^ 2) ℓ → ℓ ^ (68000 * C) ≤ P.R

/-- The scheme of part (b) is the same for all `g`. For the security parameter `n` it has `m = L³ / (400 log L)`, where
`L = ⌈log n⌉`, and at most `2 ^ L < 2 n` copies. -/
def SchemeOfPartB : Prop :=
  ∀ g : ℕ → ℝ, g =o[atTop] (fun N => logb 2 N ^ 3 / logb 2 (logb 2 N)) → PartitioningIsHard g →
    Polynomially fun n => let L := Nat.clog 2 n; SchemeIsSecure (L ^ 3 / (400 * Nat.clog 2 L)) L

/-- Machines that are given only the security parameter `n` carry out the scheme in time `poly(n)`, up to rounding and with
parameters that fit. -/
def RunsInPolynomialTime (m ℓ : ℕ → ℕ) : Prop :=
  ∃ (P : ℕ → Parameters) (E : ∀ n, (P n).Scheme),
    Encryption.IsEfficient E ∧ ∀ᶠ n in atTop, (P n).Fits (m n) (ℓ n) ∧ (P n).IsRounding (E n)

/-- The schemes of both parts run in polynomial time. The machines of part (b) do not depend on `g`. -/
def BothSchemesAreEfficient : Prop :=
  (∀ C : ℕ, 1 ≤ C → RunsInPolynomialTime (fun ℓ => 2450 * C * ℓ ^ 2) fun ℓ => ℓ) ∧
  RunsInPolynomialTime (fun n => let L := Nat.clog 2 n; L ^ 3 / (400 * Nat.clog 2 L)) (Nat.clog 2)

/-! ## From random lists to all lists -/

/-- **Theorem 6.1,** given block reduction. A solver that finds relations with coefficients 0 and ±1 among `N₀ ≤ N ^ d`
uniform residues can be used to find them among *any* `N` residues, with probability `1 - o(1)`. The reduction is a classical
circuit of size `N polylog N` that makes `N ^ (1/5) polylog N` calls. -/
def RandomListsSuffice : Prop :=
  BlockReduction → ∀ c : ℝ, ∃ (d : ℝ) (k : ℕ), 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ (m N₀ : ℕ) (q : Modulus m), logb 2 N ^ 2 ≤ m → m ≤ c * logb 2 N ^ 2 → N₀ ≤ (N : ℝ) ^ d →
      ∃ T : Reduction (Fin N → ZMod q) (Fin N → Coeff 1) (Fin N₀ → ZMod q) (Fin N₀ → Coeff 1),
        T.calls ≤ (N : ℝ) ^ (1 / 5 : ℝ) * Nat.log 2 N ^ k ∧ T.HasSize (N * Nat.log 2 N ^ k) ∧
        ∀ S : Solver q (Fin N₀) 1, 0.95 ≤ successRate S → ∀ a, 1 - ε ≤ (T.run S a).pr (IsRelation a)

end NumberPartitioning

import BlockCiphers.SchemeSecurity.Encryption.SufficientSaving
import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import Foundations.PolyTime.Calculus.Budget

/-! Three statements assert that primitives computable in exponential time are secure at level `2 ^ n ^ β`. They
concern generators given by parity branching programs (`DrawnSteps`), compressed tables (`TablesInTimeAt`) and
encryption secure against chosen ciphertexts (`CcaInTime`). The first two are computed from a random string that
passes a test. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Unif

/-- Generators indexed by the `w n`-bit strings that pass a test `Q`; parity branching programs for their bits
are written from such a string in time `2 ^ O(m n)`. With `S = 2 ^ n ^ β`, every string outside a fraction
`1 / S` passes the test and yields a generator secure at level `S`. -/
def DrawnSteps (m : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ (w : ℕ → ℕ) (Q : (Σ n, V (w n)) → Prop) (N c : {a // Q a} → ℕ) (G : ∀ a, V (N a) → V (N a) × F2),
    PTime (budget m) w ∧ PDec (ext (budget m) fun n => V (w n)) Q ∧
    UStep (sub (ext (budget m) fun n => V (w n)) Q) G c ∧
    ∀ᶠ n in atTop, ((unif (V (w n))).pr fun y => ¬∃ h : Q ⟨n, y⟩,
      Pseudorandom (level β n) (1 / level β n) (G ⟨⟨n, y⟩, h⟩)) ≤ 1 / level β n

/-- Tables computed in time `2 ^ O(n)` from any `w n`-bit string that passes a test `Q`. With `S = 2 ^ n ^ β`,
every string outside a fraction `1 / S` passes the test and yields tables that are correct, are secure at
level `S`, and have saving `ℓ`. -/
def TablesInTimeAt (p ℓ : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ (w : ℕ → ℕ) (Q : (Σ n, V (w n)) → Prop) (n₁ n₂ d σ : {a // Q a} → ℕ) (Ω K K' A R : Spaces {a // Q a})
    (X : ∀ a, SeededTables (V (n₁ a)) (V (n₂ a)) (Ω.1 a) (K.1 a) (K'.1 a) (A.1 a) (R.1 a) (d a)),
    Saves p ℓ ∧ PTime (budget id) w ∧ PTime (budget id) (fun n => 2 ^ p n) ∧
    PDec (ext (budget id) fun n => V (w n)) Q ∧ UTables (sub (ext (budget id) fun n => V (w n)) Q) X σ ∧
    ∀ᶠ n in atTop, ((unif (V (w n))).pr fun y => ¬∃ h : Q ⟨n, y⟩, let a : {a // Q a} := ⟨⟨n, y⟩, h⟩
      (X a).Correct (2 ^ p n) (1 / 2 ^ p n) ∧ (X a).Secure (level β n) (1 / level β n) ∧ 0 < σ a ∧
        σ a * (len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω.1 a)) + len (R.1 a) + d a) * 2 ^ ℓ n ≤ 2 ^ (n₁ a + n₂ a)) ≤
      1 / level β n

/-- Encryption systems computed in time `2 ^ O(n)` that are correct and secure at level `2 ^ n ^ β` for large `n`. -/
def CcaInTime (β : ℝ) : Prop :=
  ∃ (ω k r c : ℕ → ℕ) (E : ∀ n, Cca.System (V (ω n)) (V (k n)) (V (r n)) F2 (V (c n))), UCca (budget id) E ∧
    ∀ᶠ n in atTop, (E n).Correct (1 / level β n) ∧ (E n).Secure (level β n) (1 / level β n)

end Pke.IndependentFactors

import LowDegreeSharing.Definitions

/-!
# What is proved

Each statement here is proved with no hypothesis. `LowDegreeSharing.lean` says where.
-/

namespace LowDegreeSharing

open Real Filter

/-! ## The main results -/

/-- **The theorem of the introduction.** Fix a degree `d ≥ 1` and the errors. For almost every access structure, shares
that are polynomials of degree `d` in uniformly random elements of a finite field have a total length of at least
`2 ^ (n / (d + 1) - log n)` bits. The field and the number of random elements may depend on the access structure. -/
def ExponentialShares : Prop :=
  ∀ (d : ℕ) (δ ε : ℝ), 1 ≤ d → SmallErrors δ ε →
    AlmostAll fun n Γ => ∀ (F : Type) [Field F] [Finite F] (P : Scheme n), P.IsPolynomial F d → P.Realizes Γ δ ε →
      2 ^ (n / (d + 1) - logb 2 n : ℝ) ≤ P.size

/-- **The exponent is tight for linear and quadratic dealers.** Almost every access structure has a perfect scheme of
degree `d` for one bit, over the field of two elements, with `2 ^ (n / (d + 1) + o(n))` bits of shares. The paper cites
these schemes from Beimel and Farràs (`d = 1`) and from Beimel, Othman and Peter (`d = 2`). -/
def ExponentIsTight : Prop :=
  ∀ d : ℕ, d = 1 ∨ d = 2 → ∀ η : ℝ, 0 < η →
    AlmostAll fun n Γ => ∃ P : Scheme n, P.IsJointlyPolynomial (ZMod 2) d ∧ P.Realizes Γ 0 0 ∧
      P.size ≤ 2 ^ (n / (d + 1) + η * n : ℝ)

/-- **Theorem 4.4.** The lower bound with explicit constants, for dealers over any abelian groups and for all degrees
at once. -/
def ExplicitLowerBound : Prop :=
  ∀ (n : ℕ) (δ ε : ℝ), 13 ≤ n → SmallErrors δ ε →
    1 - n * 2 ^ (-(n.choose (n / 2) : ℝ) / 2) ≤ fraction n fun Γ =>
      ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 * logb 2 n - 4 → ∀ P : Scheme n, P.HasDegree d → P.Realizes Γ δ ε →
        d / 4 * (2 ^ n / (12 * √n)) ^ (1 / (d + 1) : ℝ) - 2 * logb 2 (1 / gap δ ε) - 8 ≤ P.size

/-- **A typical access structure on 100 parties costs a quadratic dealer over a billion bits.** The paper says this of
perfect schemes. Here both errors may be as large as `1/4`. -/
def HundredParties : Prop :=
  1 - 2 ^ (-10 ^ 28 : ℝ) ≤ fraction 100 fun Γ => ∀ δ ε : ℝ, δ ≤ 1 / 4 → ε ≤ 1 / 4 →
    ∀ P : Scheme 100, P.HasDegree 2 → P.Realizes Γ δ ε → 10 ^ 9 < P.size

/-- **Proposition 4.8.** The count behind the lower bound: few access structures have short schemes of low degree. -/
def FewShortSchemes : Prop :=
  ∀ (n d B : ℕ) (δ ε : ℝ), 1 ≤ d → SmallErrors δ ε →
    Nat.card {Γ : AccessStructure n // ∃ P : Scheme n, P.HasDegree d ∧ P.Realizes Γ δ ε ∧ P.size ≤ B} ≤
      2 ^ (3 * B * (∑ j ∈ Finset.range (d + 1), (B + extraBits δ ε).choose j) + 2 * n + 2)

/-! ## Degrees that grow, and long secrets (Section 3) -/

/-- The bound is superpolynomial throughout the range `d = o(n / log n)`. -/
def SuperpolynomialShares : Prop :=
  ∀ (d : ℕ → ℕ) (c : ℕ) (δ ε : ℝ), (fun n => (d n : ℝ)) =o[atTop] (fun n => n / logb 2 n) → SmallErrors δ ε →
    AlmostAll fun n Γ => ∀ P : Scheme n, P.HasDegree (d n) → P.Realizes Γ δ ε → n ^ c ≤ P.size

/-- A dealer who gets by with `2 ^ O(√n log n)` bits has degree `Ω(√n / log n)`. -/
def ShortSharesNeedHighDegree : Prop :=
  ∀ C δ ε : ℝ, SmallErrors δ ε → ∃ c > 0,
    AlmostAll fun n Γ => ∀ (d : ℕ) (P : Scheme n), P.HasDegree d → P.Realizes Γ δ ε →
      P.size ≤ 2 ^ (C * √n * logb 2 n) → c * √n / logb 2 n ≤ d

/-- A dealer who gets by with `2 ^ O(log² n)` bits has degree `Ω(n / log² n)`. -/
def QuasipolynomialSharesNeedHighDegree : Prop :=
  ∀ C δ ε : ℝ, SmallErrors δ ε → ∃ c > 0,
    AlmostAll fun n Γ => ∀ (d : ℕ) (P : Scheme n), P.HasDegree d → P.Realizes Γ δ ε →
      P.size ≤ 2 ^ (C * logb 2 n ^ 2) → c * n / logb 2 n ^ 2 ≤ d

/-- A dealer of constant degree whose cost per bit of the secret is polynomial has an exponentially long secret. -/
def CheapSharingNeedsLongSecrets : Prop :=
  ∀ (d c : ℕ) (δ ε : ℝ), 1 ≤ d → SmallErrors δ ε →
    AlmostAll fun n Γ => ∀ P : Scheme n, P.HasDegree d → P.Realizes Γ δ ε →
      P.size ≤ n ^ c * logb 2 (Nat.card P.Secret) →
        2 ^ (n / (d + 1) - (c + 1) * logb 2 n : ℝ) ≤ logb 2 (Nat.card P.Secret)

/-! ## Conditional disclosure of secrets (Section 5) -/

/-- **Theorem 5.2.** If the server with the database has degree `d`, then conditional disclosure for `INDEX_N` takes
`Ω(N ^ (1 / (d + 1)))` bits. -/
def DisclosureLowerBound : Prop :=
  ∀ (k N d M : ℕ) (δ ε : ℝ) (X : Fin (k + 1) → Type) (f : (∀ i, X i) → Bool) (P : Disclosure X),
    1 ≤ d → SmallErrors δ ε → IsIndexFunction f N → P.Realizes f δ ε → P.ServersHaveDegree {0} d → P.size ≤ M →
      (N / 8 : ℝ) ^ (1 / (d + 1) : ℝ) ≤ M + extraBits δ ε

/-- Two servers of degree 1 or 2 meet that bound. The paper cites these protocols from Gay, Kerenidis and Wee
(`d = 1`) and from Liu, Vaikuntanathan and Wee (`d = 2`). -/
def DisclosureIsTight : Prop :=
  ∀ (N d : ℕ) (X : Fin 2 → Type) (f : (∀ i, X i) → Bool), 1 ≤ N → d = 1 ∨ d = 2 → IsIndexFunction f N →
    ∃ P : Disclosure X, P.Realizes f 0 0 ∧ P.ServersHaveDegree Set.univ d ∧ P.size ≤ 14 * (N : ℝ) ^ (1 / (d + 1) : ℝ)

/-! ## Coins in another characteristic (Section 6) -/

/-- **Theorem 6.1.** A dealer of degree `d` who also tosses coins still needs exponential shares, with `2 d + 1` in the
place of `d + 1`. -/
def CoinsLowerBound : Prop :=
  ∀ (d : ℕ) (δ ε : ℝ), 1 ≤ d → SmallErrors δ ε → ∃ c > 0,
    AlmostAll fun n Γ => ∀ P : Scheme n, P.HasDegreeWithCoins d → P.Realizes Γ δ ε →
      c * (2 ^ n / √n) ^ (1 / (2 * d + 1) : ℝ) ≤ P.size

/-! ## The definitions do what they should -/

/-- The remark after Definition 4.2. A map whose coordinates are polynomials of degree `d` over a commutative ring has
functional degree at most `d`, and so does a direct product of such maps over different rings. So the lower bounds cover
polynomial servers, and dealers whose parts use different fields. -/
def PolynomialsHaveLowDegree : Prop :=
  ∀ (ι : Type) (R : ι → Type) [∀ i, CommRing (R i)] (m ℓ : ι → ℕ) (d : ℕ) (g : ∀ i, (Fin (m i) → R i) → Fin (ℓ i) → R i),
    (∀ i j, HasDegreeLE (fun r => g i r j) d) → (∀ i, DegreeLE (g i) d) ∧ DegreeLE (Pi.map g) d

/-- Each kind of dealer is a case of the next. So the lower bounds cover polynomials over any commutative ring, and
in particular the schemes of `ExponentIsTight`. -/
def KindsOfDealers : Prop :=
  ∀ (n d : ℕ) (P : Scheme n) (F : Type) [CommRing F],
    (P.IsJointlyPolynomial F d → P.IsPolynomial F d) ∧ (P.IsPolynomial F d → P.HasDegree d) ∧
      (P.HasDegree d → P.HasDegreeWithCoins d)

/-- Theorem 6.1 covers shares that are polynomials of degree `d` in `m` uniform ring elements and `ℓ` random 0s and 1s. -/
def PolynomialsInCoins : Prop :=
  ∀ (n d m ℓ : ℕ) (length : Fin n → ℕ) (P : Scheme n) (F : Type) [CommRing F]
    (randomness : (Fin m → F) × (Fin ℓ → Bool) ≃ P.Randomness) (share : ∀ i, P.Share i ≃ (Fin (length i) → F)),
    (∀ s i j, ∃ p : MvPolynomial (Fin m ⊕ Fin ℓ) F, p.totalDegree ≤ d ∧ ∀ r z,
      share i (P.deal s (randomness (r, z)) i) j = MvPolynomial.eval (Sum.elim r fun k => if z k then 1 else 0) p) →
    P.HasDegreeWithCoins d

/-- The lower bounds are never vacuous: every access structure has a perfect linear scheme. -/
def LinearSchemesExist : Prop :=
  ∀ (n : ℕ) (Γ : AccessStructure n), ∃ P : Scheme n, P.IsJointlyPolynomial (ZMod 2) 1 ∧ P.Realizes Γ 0 0

/-- There are index functions for any number of servers. With `k = 1`, the database can have any length. -/
def IndexFunctionsExist : Prop := ∀ k t : ℕ, ∃ (X : Fin (k + 1) → Type) (f : (∀ i, X i) → Bool), IsIndexFunction f (t ^ k)

/-! ## Two examples that explain the shape of the proof -/

/-- Why the copy of the dealer has to be rough (Section 2.1). The bit `r₁r₂ + r₃r₄ + …` with `k` terms is 1 with
probability `1/2 - 2⁻ᵏ⁻¹`, and no function of `k` random bits has the same distribution. -/
def NoExactShortSeed : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let bit (r : Fin k → ZMod 2 × ZMod 2) := ∑ i, (r i).1 * (r i).2
    (law bit).mass 1 = 1 / 2 - 1 / 2 ^ (k + 1) ∧ ∀ copy : (Fin k → Bool) → ZMod 2, law copy ≠ law bit

/-- Why coins need their own argument (Section 6). A random sign in the field of three elements has no finite degree. -/
def SignHasNoDegree : Prop := ∀ d, ¬DegreeLE (fun z : ZMod 2 => ((-1) ^ z.val : ZMod 3)) d

end LowDegreeSharing

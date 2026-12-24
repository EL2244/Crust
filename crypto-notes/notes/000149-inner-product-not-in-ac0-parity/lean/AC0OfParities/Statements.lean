import AC0OfParities.Definitions

/-!
# Statements

`∀ᶠ m in atTop` means "for all large `m`". Polynomial size is size `m ^ k`, for a constant `k`. `bitSign b` is `(-1) ^ b`.
-/

namespace AC0OfParities

open Complexity Filter Finset

/-! ## Section 1: the main theorem -/

/-- **Theorem 1.2(a).** In depth `h`, inner product needs size `2 ^ Ω(m ^ (1 / (4h)))`. -/
def SizeLowerBound : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
    HasCircuit (parities _) (IP m) s h → (2 : ℝ) ^ (c * (m : ℝ) ^ (1 / (4 * h) : ℝ)) ≤ s

/-- **Theorem 1.2(a).** Inner product is not in `AC⁰ ∘ ⊕`. -/
def InnerProductNotInAC0Parity : Prop := innerProductLanguage ∉ AC0Parity

/-- **Theorem 1.2(a).** `AC⁰ ∘ ⊕` is a proper subclass of `AC⁰[2]`. -/
def ProperSubclass : Prop := AC0Parity ⊂ AC0Mod 2

/-- **Theorem 1.2(b).** For some `ℓ = Ω(m ^ (1 / (4h + 1)))`, size `2 ^ ℓ` gives advantage at most `2 ^ (1 - ℓ)`. -/
def ExponentialSizeAdvantage : Prop :=
  ∀ h : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∃ ℓ : ℕ, c * (m : ℝ) ^ (1 / (4 * h + 1) : ℝ) ≤ ℓ ∧
    ∀ C, HasCircuit (parities _) C (2 ^ ℓ) h → advantage C (IP m) ≤ 2 / 2 ^ ℓ

/-- **Theorem 1.2(c).** Polynomial size gives advantage at most `2 ^ (-m ^ (1/3 - o(1)))`. -/
def PolynomialSizeAdvantage : Prop :=
  ∀ (h k : ℕ) (β : ℝ), β < 1 / 3 → ∀ᶠ m : ℕ in atTop,
    ∀ C, HasCircuit (parities _) C (m ^ k) h → advantage C (IP m) ≤ 2 ^ (-(m : ℝ) ^ β)

/-- A majority vote of polynomially many such circuits does not compute inner product. -/
def NoMajorityVote : Prop :=
  ∀ h k : ℕ, ∀ᶠ m : ℕ in atTop, ∀ t ≤ m ^ k, ∀ C : Fin t → (Fin m ⊕ Fin m → ZMod 2) → ZMod 2,
    (∀ i, HasCircuit (parities _) (C i) (m ^ k) h) → ¬∀ z, IP m z = 1 ↔ t < 2 * #{i | C i z = 1}

/-- Rothblum's assumption holds for affine maps `g` and `g'`, with the bound of Theorem 1.2(c). -/
def LinearPreprocessing : Prop :=
  ∀ (h k : ℕ) (β : ℝ), β < 1 / 3 → ∀ᶠ m : ℕ in atTop,
    ∀ (n n' : ℕ) (g : (Fin m → ZMod 2) → Fin n → ZMod 2) (g' : (Fin m → ZMod 2) → Fin n' → ZMod 2),
    (∀ i, (g · i) ∈ parities _) → (∀ i, (g' · i) ∈ parities _) →
    ∀ C, HasCircuit (preprocessedBits g g') C (m ^ k) h → distinguishingAdvantage C (IP m) ≤ 2 ^ (-(m : ℝ) ^ β)

/-- It holds for `l ≤ m ^ β` outputs at a time: their law hardly depends on the inner product. -/
def LinearPreprocessingManyOutputs : Prop :=
  ∀ (h k : ℕ) (β : ℝ), β < 1 / 3 → ∀ᶠ m : ℕ in atTop,
    ∀ (n n' : ℕ) (g : (Fin m → ZMod 2) → Fin n → ZMod 2) (g' : (Fin m → ZMod 2) → Fin n' → ZMod 2),
    (∀ i, (g · i) ∈ parities _) → (∀ i, (g' · i) ∈ parities _) →
    ∀ l : ℕ, l ≤ (m : ℝ) ^ β → ∀ C : _ → Fin l → ZMod 2, (∀ i, HasCircuit (preprocessedBits g g') (C · i) (m ^ k) h) →
    statDist (lawGiven C (IP m) 1) (lawGiven C (IP m) 0) ≤ 2 ^ (-(m : ℝ) ^ β)

/-! ## Sections 2 and 3: denominators in place of degree -/

/-- **Lemma 2.2.** A small circuit has a probabilistic polynomial in parities of low degree. -/
def CircuitsHavePolynomials : Prop :=
  ∀ (V : Type) (C : (V → ZMod 2) → ZMod 2) (ℓ h : ℕ), 1 ≤ ℓ → HasCircuit (parities V) C (2 ^ ℓ) h →
    HasProbabilisticPolynomial (parities V) C ((10 * ℓ ^ 2) ^ h) (1 / 2 ^ ℓ)

/-- A polynomial in parities of degree `w` is `w`-granular. -/
def PolynomialsAreGranular : Prop :=
  ∀ (V : Type) [Fintype V] (P : (V → ZMod 2) → ℤ) (w : ℕ), IsPolynomialIn (parities V) P w → Granular w fun z => P z

/-- **Lemma 2.3.** A granular function differs from the sign of inner product almost half of the time. -/
def GranularAgreement : Prop :=
  ∀ (m w : ℕ) (F : (Fin m ⊕ Fin m → ZMod 2) → ℝ), Granular w F →
    ∑ i ∈ Ioc (m + w) (2 * m), (2 * m).choose i ≤ {z | F z ≠ bitSign (IP m z)}.ncard ∧
    ((unif _).pr fun z => F z = bitSign (IP m z)) ≤ 1 / 2 + (w + 1 / 2) / √(2 * m + 1)

/-- **Lemma 3.1.** It equals inner product itself, read as 0 or 1, with probability at most 1/2 plus an exponentially small
term. The division in the exponent rounds down. -/
def GranularXorLemma : Prop :=
  ∀ (m w : ℕ) (P : (Fin m ⊕ Fin m → ZMod 2) → ℝ), Granular w P →
    ((unif _).pr fun z => P z = (IP m z).val) ≤ 1 / 2 + 1 / 2 ^ (1 + m / (32 * (w + 1) ^ 2) : ℕ)

/-! ## Sections 6 and 7: the explicit bounds -/

/-- **Theorem 6.1.** -/
def HardForParities : Prop := ∀ m : ℕ, 1 ≤ m → Hard (parities _) (IP m) (2 * m)

/-- **Theorem 7.1(i).** The inputs are polynomials of degree `D`. -/
def HardForPolynomials : Prop :=
  ∀ m D : ℕ, 1 ≤ m → 1 ≤ D → Hard (polynomials _ D) (GIP m (D + 1)) (m / (2 ^ D * D ^ 2))

/-- **Theorem 7.1(ii).** The inputs are sums of a polynomial of degree `D` in `x` and a parity of `y`. -/
def HardForSplitPolynomials : Prop :=
  ∀ m D : ℕ, 1 ≤ m → 1 ≤ D → Hard (splitPolynomials m D 1) (IP m) (2 * m / D ^ 2)

/-- **Lemma 7.2**, inequality (7.1). The weights in each block add up to `D + 1`. -/
def WeightedMask : Prop :=
  ∀ (m r D κ : ℕ) (ω : Fin m × Fin r → ℕ) (F : (Fin m × Fin r → ZMod 2) → ℝ),
    1 ≤ D → (∀ i, ∑ j, ω (i, j) = D + 1) → ϖ D ^ κ • F ∈ weightedSpan D ω →
    ((unif _).pr fun z => F z = bitSign (GIP m r z)) ≤ (walk (Fin r) m).pr (· ≤ κ)

/-- **Lemma 7.2**, inequality (7.2). The subtraction stops at zero, which makes the condition `κ ≥ D` unnecessary. -/
def WeightedMatching : Prop :=
  ∀ (m r D κ : ℕ) (ω : Fin m × Fin r → ℕ) (P : (Fin m × Fin r → ZMod 2) → ℝ) (parts : List ℕ),
    1 ≤ D → (∀ i, ∑ j, ω (i, j) = D + 1) → ϖ D ^ κ • P ∈ weightedSpan D ω → parts.sum = m →
    ((unif _).pr fun z => P z = (GIP m r z).val) ≤
      1 / 2 + (parts.map fun n => (walk (Fin r) n).pr (|·| ≤ (2 * κ + 1 - D : ℕ))).prod / 2

/-! ## Section 4: how large the degree may be -/

/-- In case (i), polynomial size gives advantage `2 ^ (-m ^ Ω(1))` up to degree `(1 - ε) log m`. -/
def LogarithmicDegree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ β : ℝ, 0 < β ∧ ∀ h k : ℕ, ∀ᶠ m : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → 2 ^ D ≤ (m : ℝ) ^ (1 - ε) →
    ∀ C, HasCircuit (polynomials _ D) C (m ^ k) h → advantage C (GIP m (D + 1)) ≤ 2 ^ (-(m : ℝ) ^ β)

/-- In case (ii), the same holds up to degree `m ^ (1/2 - ε)`. -/
def SquareRootDegree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ β : ℝ, 0 < β ∧ ∀ h k : ℕ, ∀ᶠ m : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D ≤ (m : ℝ) ^ (1 / 2 - ε) →
    ∀ C, HasCircuit (splitPolynomials m D 1) C (m ^ k) h → advantage C (IP m) ≤ 2 ^ (-(m : ℝ) ^ β)

/-! ## Section 8: three corollaries -/

/-- **Corollary 8.1.** Rothblum's assumption holds if `g` is computed in `AC⁰[2]` and `g'` is affine. -/
def OneSidedPreprocessing : Prop :=
  ∀ h : ℕ, ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (n n' : ℕ) (g : (Fin m → ZMod 2) → Fin n → ZMod 2) (g' : (Fin m → ZMod 2) → Fin n' → ZMod 2),
    MapInSizeDepth (.andOrMod 2) (fun x i => toBool (g (ofBool ∘ x) i)) (m ^ k) h → (∀ i, (g' · i) ∈ parities _) →
    ∀ C, HasCircuit (preprocessedBits g g') C (m ^ k) h → distinguishingAdvantage C (IP m) ≤ 2 ^ (-(m : ℝ) ^ β)

/-- Here too it holds for `l ≤ m ^ β` outputs at a time. -/
def OneSidedPreprocessingManyOutputs : Prop :=
  ∀ h : ℕ, ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (n n' : ℕ) (g : (Fin m → ZMod 2) → Fin n → ZMod 2) (g' : (Fin m → ZMod 2) → Fin n' → ZMod 2),
    MapInSizeDepth (.andOrMod 2) (fun x i => toBool (g (ofBool ∘ x) i)) (m ^ k) h → (∀ i, (g' · i) ∈ parities _) →
    ∀ l : ℕ, l ≤ (m : ℝ) ^ β → ∀ C : _ → Fin l → ZMod 2, (∀ i, HasCircuit (preprocessedBits g g') (C · i) (m ^ k) h) →
    statDist (lawGiven C (IP m) 1) (lawGiven C (IP m) 0) ≤ 2 ^ (-(m : ℝ) ^ β)

/-- **Corollary 8.2**, first claim. A quadratic polynomial of rank `n` is as hard as inner product on `n` variables. -/
def QuadraticsAreHard : Prop :=
  ∀ N : ℕ, ∀ f ∈ polynomials (Fin N) 2, 0 < (symplecticMatrix f).rank → Hard (parities _) f (symplecticMatrix f).rank

/-- **Corollary 8.2**, second claim. A quadratic polynomial with a small circuit has a large Fourier coefficient. -/
def LargeFourierCoefficient : Prop :=
  ∀ N ℓ h : ℕ, 2 ≤ ℓ → ∀ f ∈ polynomials (Fin N) 2, HasCircuit (parities _) f (2 ^ ℓ) h →
    ∃ a, 1 / 2 ^ (8 * (10 * ℓ ^ 2) ^ (2 * h)) ≤ |Cube.coeffAt (fun z => bitSign (f z)) a|

/-- So the conjecture of Akavia, Bogdanov, Guo, Kamath and Rosen holds for quadratic polynomials. -/
def FourierConjectureForQuadratics : Prop :=
  ∀ h : ℕ, ∃ c : ℕ, ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ f ∈ polynomials (Fin N) 2, HasCircuit (parities _) f (N ^ k) h →
    ∃ a, 1 / 2 ^ (Nat.log 2 N ^ c) ≤ |Cube.coeffAt (fun z => bitSign (f z)) a|

/-- `sumProductSum` has a small `AC⁰[2]` circuit of depth 3. That is at most two layers of parity gates, since a parity gate
that reads another can absorb it. -/
def TwoLayersSuffice : Prop := ∀ m r : ℕ, InSizeDepth (.andOrMod 2) (sumProductSum m r) (m * r + m + 1) 3

/-- **Corollary 8.3.** For `r = ⌊(log m) / 2⌋`, it has no circuit of polynomial size and constant depth with one layer of
parity gates, wherever the layer is. -/
def OneLayerIsWeaker : Prop :=
  ∀ h k : ℕ, ∀ᶠ m : ℕ in atTop, ∀ C : Circuit (Fin m × Fin (Nat.log 2 m / 2) × Fin m) Unit,
    C.Over (.andOrMod 2) → C.size ≤ m ^ k → C.DepthAtMost h → OneParityLayer C →
    ¬∀ x, C.eval x () = sumProductSum m (Nat.log 2 m / 2) x

/-! ## Section 5: where the method stops -/

/-- Twice the sign of inner product is an integer combination of the signs of sums `p(x) + q(y)` of quadratic polynomials. -/
def TwoSidedBarrier : Prop :=
  ∀ m : ℕ, (fun z => 2 * bitSign (IP m z)) ∈ AddSubgroup.closure ((fun a z => bitSign (a z)) '' splitPolynomials m 2 2)

/-- **Proposition 5.1.** Granularity `O(√m)` is enough to approximate inner product. -/
def GranularityIsTight : Prop :=
  ∃ c : ℝ, ∀ m : ℕ, ∃ (w : ℕ) (F : (Fin m ⊕ Fin m → ZMod 2) → ℤ),
    w ≤ c * √m ∧ Granular w (fun z => F z) ∧ 99 / 100 ≤ (unif _).pr fun z => F z = bitSign (IP m z)

/-- From depth 2 on, the exponent in Theorem 1.2(a) improves to `1 / (4h - 4)`. -/
def SharperSizeLowerBound : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
    HasCircuit (parities _) (IP m) s h → (2 : ℝ) ^ (c * (m : ℝ) ^ (1 / (4 * h - 4) : ℝ)) ≤ s

end AC0OfParities

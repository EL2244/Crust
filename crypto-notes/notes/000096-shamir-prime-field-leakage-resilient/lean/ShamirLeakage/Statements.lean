import ShamirLeakage.Definitions.Leakage
import ShamirLeakage.Definitions.Relations

/-!
# What is proved

Every statement here is proved outright in `ShamirLeakage.Main`. Each constant `a` is absolute and may be increased,
so any number above 50 and above all of them serves as the paper's `a_*`. No statement about Shamir's scheme needs to
say that `p > n`, since that follows from `ValidPoints z`.
-/

namespace ShamirLeakage

open Filter Finset Polynomial Real

/-! ## Shamir's scheme survives a leak from every share -/

/-- **Theorem 1.1(a).** At any constant ratio `t / n`, one bit from each share gives advantage at most
`(2 / π + o(1)) ^ t`, for every prime and all evaluation points. -/
def OneBit : Prop :=
  ∀ α : ℝ, 0 < α → ∀ base : ℝ, 2 / π < base → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, α * n ≤ t → t ≤ n →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
    ∀ (L : Leakage (ZMod p) n 1) (s s' : ZMod p), (shamir t z).advantage L s s' ≤ base ^ t

/-- **The conjecture of Benhamouda, Degwekar, Ishai and Rabin,** with `0.64` for the base. -/
def Conjecture : Prop :=
  ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, α * n ≤ t → t ≤ n →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
    ∀ (L : Leakage (ZMod p) n 1) (s s' : ZMod p), (shamir t z).advantage L s s' < 0.64 ^ t

/-- **Theorem 1.1(b).** The advantage is still negligible with `c log n` bits from each share. -/
def LogarithmicallyManyBits : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t m : ℕ, α * n ≤ t → t ≤ n → 1 ≤ m → m ≤ c * logb 2 n →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
    ∀ (L : Leakage (ZMod p) n m) (s s' : ZMod p), (shamir t z).advantage L s s' ≤ exp (-(n : ℝ) ^ (0.9 : ℝ))

/-! ## The exact statements

Here `k` is the number of random field elements that the dealer has left when the secret and `θ` shares are fixed, and
`d` is best taken to be `⌈9 n / k⌉`. -/

/-- **Theorem 8.2.** Local leakage resilience, with corrupted parties. -/
def LocalLeakage : Prop :=
  ∃ a : ℕ, ∀ n t θ k d m : ℕ, t ≤ n → k + θ + 1 = t → 1 ≤ k → 9 * n ≤ d * k → 1 ≤ m →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
      (m * 2 ^ (a * d) ≤ logb 2 k → (shamir t z).Resilient θ m (exp (-k / 4 ^ m))) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → m / γ * 2 ^ (a * d) ≤ logb 2 k → (shamir t z).Resilient θ m ((arcFactor m + γ) ^ k)

/-- **Corollary 8.3(b) and (a).** If `k ≥ α n`, the number of parties need only be doubly exponential in `1 / α`. -/
def ConstantRatio : Prop :=
  ∃ a : ℕ, ∀ (α : ℝ) (n t θ k m : ℕ), 0 < α → t ≤ n → k + θ + 1 = t → α * n ≤ k → 1 ≤ m →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
      (m * 2 ^ (a / α) ≤ logb 2 n → (shamir t z).Resilient θ m (exp (-k / 4 ^ m))) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → m / γ * 2 ^ (a / α) ≤ logb 2 n → (shamir t z).Resilient θ m ((arcFactor m + γ) ^ k)

/-- **Corollary 8.3(c).** The threshold may be as low as a constant times `n / log log n`. -/
def VanishingRatio : Prop :=
  ∃ a : ℕ, ∀ n t θ k m : ℕ, 4 ≤ n → t ≤ n → k + θ + 1 = t → a * n / logb 2 (logb 2 n) ≤ k →
    1 ≤ m → m ≤ √(logb 2 n) / 2 →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z → (shamir t z).Resilient θ m (exp (-k / 4 ^ m))

/-- **Theorem 8.5.** Security against an adversary who chooses her corruptions and her `C k` questions as she goes. -/
def AdaptiveLeakage : Prop :=
  ∃ a : ℕ, ∀ (n t θ k d : ℕ) (C : ℝ), t ≤ n → k + θ + 1 = t → 1 ≤ k → 9 * n ≤ d * k →
    1 ≤ C → C * 2 ^ (a * d) ≤ logb 2 k →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
      (shamir t z).AdaptivelyResilient θ (C * k) (4 * exp (-k / (48 * 16 ^ C)))

/-- **Section 5.** She may ask `c n log n` questions, if she stays a constant fraction of `n` short of the threshold. -/
def AdaptiveConstantRatio : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t θ : ℕ, θ + α * n ≤ t → t ≤ n →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
      (shamir t z).AdaptivelyResilient θ (c * n * logb 2 n) (exp (-(n : ℝ) ^ (0.9 : ℝ)))

/-- **Section 5.** A scheme that repairs the symbol at `z₀` of a Reed–Solomon code of constant rate over a prime field,
by interactively downloading bits from the other symbols, downloads `Ω(n log n)` bits for some codeword. -/
def RepairBandwidth : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, α * n ≤ t → t ≤ n →
    ∀ (p : ℕ) [Fact p.Prime] (z₀ : ZMod p) (z : Fin n → ZMod p), Function.Injective z → (∀ i, z i ≠ z₀) →
    ∀ (A : Adversary (ZMod p) n) (decode : List Bool → ZMod p),
      (∀ f : (ZMod p)[X], f.natDegree < t →
        A.shares (fun i => f.eval (z i)) = [] ∧ decode (A.bits fun i => f.eval (z i)) = f.eval z₀) →
      ∃ f : (ZMod p)[X], f.natDegree < t ∧ c * n * logb 2 n ≤ (A.bits fun i => f.eval (z i)).length

/-- **Theorem 8.6.** A coset of a generalized Reed–Solomon code is spread evenly over product sets. -/
def ProductSets : Prop :=
  ∃ a : ℕ, ∀ (n k d : ℕ) (C : ℝ), 1 ≤ k → k ≤ n → 9 * n ≤ d * k → 1 ≤ C → C * 2 ^ (a * d) ≤ logb 2 k →
    ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ z v y : Fin n → ZMod p, Function.Injective z → (∀ i, v i ≠ 0) →
    ∀ A : Fin n → Finset (ZMod p),
      let density : ℝ := ∏ i, (#(A i) / p : ℝ)
      2 ^ (-(C * k)) ≤ density →
        |(grsCoset k z v y).pr (fun x => ∀ i, x i ∈ A i) - density| ≤ exp (-k / (3 * 16 ^ C)) * density

/-- **After Theorem 8.6.** At constant rate, some polynomial passes through any given sets of constant density. That is,
the optimal polynomial intersection problem has a perfect solution. -/
def PolynomialIntersection : Prop :=
  ∀ α μ : ℝ, 0 < α → 0 < μ → ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], n < p →
    ∀ z : Fin n → ZMod p, Function.Injective z → ∀ A : Fin n → Finset (ZMod p), (∀ i, μ * p ≤ #(A i)) →
      ∃ f : (ZMod p)[X], f.natDegree < α * n ∧ ∀ i, f.eval (z i) ∈ A i

/-- **Proposition 10.2.** Above one half, the advantage is at most a polynomial times `c_m ^ t`. -/
def AboveOneHalf : Prop :=
  ∀ (α : ℝ) (m : ℕ), 1 / 2 < α → 1 ≤ m → ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, α * n ≤ t → t ≤ n →
    ∀ (p : ℕ) [Fact p.Prime] (z : Fin n → ZMod p), ValidPoints z →
    ∀ (L : Leakage (ZMod p) n m) (s s' : ZMod p), (shamir t z).advantage L s s' ≤ n ^ D * arcFactor m ^ t

/-! ## Nothing beyond polynomial relations, and few of those -/

/-- **Theorem 13.2, the expansion.** Polynomial relations explain all the dependence among functions of the shares, up
to an error of `2 ^ (-C k)`. -/
def Expansion : Prop :=
  ∃ a : ℕ, ∀ (d k : ℕ) (C : ℝ), 1 ≤ C → C * 2 ^ (a * d) ≤ logb 2 k → ExpansionHolds d C k

/-- **Lemma 11.14(b), as it is used.** A leakage can use few relations. If each party has `2 ^ C` functions to choose
from, one list of at most `exp (k ^ (1/3))` relations serves in the expansion for all the choices. -/
def FewLargeRelations : Prop :=
  ∃ a : ℕ, ∀ (d k : ℕ) (C : ℝ), 1 ≤ d → 1 ≤ C → C * 2 ^ (a * d) ≤ logb 2 k →
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k →
    ∀ Ψ : ZMod p → Finset (ZMod p → ℂ), (∀ z, #(Ψ z) ≤ (2 : ℝ) ^ C) → (∀ z, ∀ φ ∈ Ψ z, ∀ x, ‖φ x‖ ≤ 1) →
      ∃ 𝓡 : Finset (Relation I d k), #𝓡 ≤ exp ((k : ℝ) ^ (1 / 3 : ℝ)) ∧
        ∀ ψ : ZMod p → ZMod p → ℂ, (∀ z, ψ z ∈ Ψ z) → ListsLarge 𝓡 C ψ

/-- **Proposition 13.3, as it is used.** The few relations are all long, and each share in one costs a factor. Each
party has at most `2 ^ C` sets to choose from. For every choice, the chance that all shares lie in their sets is the
product of the densities `μ i`, up to one term for each relation. The `j`-th relation involves the parties in `W j`,
and at each of them the density gives way to `sin (π μ) / π`, the correlation of an arc with a phase.

The error in that correlation is `2 ^ (-C / γ)`. The paper has the smaller `3 d / √p`, from Weil's bound. -/
def FewLongRelations : Prop :=
  ∃ a : ℕ, ∀ (n k d : ℕ) (C γ : ℝ), 1 ≤ k → k ≤ n → 9 * n ≤ d * k → 1 ≤ C → 0 < γ → γ ≤ 1 →
    C / γ * 2 ^ (a * d) ≤ logb 2 k →
    ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ z v y : Fin n → ZMod p, Function.Injective z → (∀ i, v i ≠ 0) →
    ∀ (B : Type) [Fintype B], Fintype.card B ≤ (2 : ℝ) ^ C → ∀ A : Fin n → B → Finset (ZMod p),
      ∃ (r : ℕ) (W : Fin r → Finset (Fin n)), r ≤ exp ((k : ℝ) ^ (1 / 3 : ℝ)) ∧ (∀ j, (1 - γ) * k ≤ #(W j)) ∧
        ∀ b : Fin n → B,
          let μ (i : Fin n) : ℝ := #(A i (b i)) / p
          |(grsCoset k z v y).pr (fun x => ∀ i, x i ∈ A i (b i)) - ∏ i, μ i| ≤ 2 ^ (-(C * k)) +
            ∑ j, ∏ i, if i ∈ W j then min (μ i) (sin (π * μ i) / π + 2 ^ (-(C / γ))) else μ i

/-- **Theorem 13.4.** The leakage from a coset is close to the leakage from a uniform vector. Here `Δ` is the `ℓ₁`
distance, which is twice the statistical distance. -/
def CosetLeakage : Prop :=
  ∃ a : ℕ, ∀ n k d m : ℕ, 1 ≤ k → k ≤ n → 9 * n ≤ d * k → 1 ≤ m →
    ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ z v y : Fin n → ZMod p, Function.Injective z → (∀ i, v i ≠ 0) →
    ∀ L : Leakage (ZMod p) n m,
      let leak (x : Fin n → ZMod p) (i : Fin n) := L i (x i)
      let Δ := 2 * statDist ((grsCoset k z v y).map leak) (law leak)
      (m * 2 ^ (a * d) ≤ logb 2 k → Δ ≤ exp (-k / 4 ^ m)) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → m / γ * 2 ^ (a * d) ≤ logb 2 k → Δ ≤ (arcFactor m + γ) ^ k

/-! ## List recovery -/

/-- **Theorem 10.1,** which the paper cites from Jeronimo and from Dao, Kominers and Thaler. Over a prime field, only
polynomially many words of a Reed–Solomon code of rate `ρ` take a larger fraction `ρ'` of their entries from given lists
of constant size. -/
def ReedSolomonListRecovery : Prop :=
  ∀ (ρ ρ' : ℝ) (ℓ : ℕ), 0 < ρ → ρ < ρ' → ∃ D : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), #I = n → n < p →
    ∀ S : ZMod p → Finset (ZMod p), (∀ z, #(S z) ≤ ℓ) →
    ∀ Φ : Finset (ZMod p)[X], (∀ g ∈ Φ, g.natDegree ≤ ρ * n ∧ ρ' * n ≤ #{z ∈ I | g.eval z ∈ S z}) → #Φ ≤ n ^ D

/-- **Proposition 11.2, list recovery for rational functions.** Few rational functions of low degree take values in
given short lists at `τ` or more points. A pair `(g, q)` stands for `g / q`, and is best taken in lowest terms. -/
def ListRecovery : Prop :=
  ∀ (δ ℓ τ : ℝ) (D a b p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)),
    0 < δ → δ ≤ 1 / 3 → 1 ≤ ℓ → D = ⌈(2000 * ℓ / δ ^ 3) ^ (2 / δ)⌉₊ → 12 * D ^ 4 < #I → #I < p →
    #I / 2 ≤ τ → (1 + 3 * δ) * (a + b + 2 * D) ≤ τ →
    ∀ S : ZMod p → Finset (ZMod p), (∀ z, #(S z) ≤ ℓ) →
    ∀ Φ : Finset ((ZMod p)[X] × (ZMod p)[X]),
      (∀ φ ∈ Φ, ∀ φ' ∈ Φ, φ.1 * φ'.2 = φ'.1 * φ.2 → φ = φ') →
      (∀ φ ∈ Φ, φ.1.natDegree ≤ a ∧ φ.2.natDegree ≤ b ∧
        τ ≤ #{z ∈ I | φ.2.eval z ≠ 0 ∧ φ.1.eval z / φ.2.eval z ∈ S z}) →
      #Φ ≤ #I ^ (7 * D)

/-! ## The attacks, and where the theorem stops -/

/-- The relations that the adversary has: the `j`-th power of the secret is a weighted sum of the `j`-th powers of any
`j (t - 1) + 1` shares. For `j = 1` this says that any `t` shares determine the secret. -/
def PowerRelations : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n t j : ℕ) (z : Fin n → F), ValidPoints z →
    ∀ T : Finset (Fin n), j * (t - 1) < #T →
      ∃ w : Fin n → F, ∀ s, ∀ x ∈ (shamir t z s).support, ∑ i ∈ T, w i * x i ^ j = s ^ j

/-- Over a field of characteristic two, one bit from each share reveals any additive bit of the secret, such as its
last: two secrets that differ in that bit are told apart with certainty. -/
def BinaryFieldsFail : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 2] (n t : ℕ), 1 ≤ t → t ≤ n → ∀ z : Fin n → F, ValidPoints z →
    ∀ bit : F →+ ZMod 2, ∃ L : Leakage F n 1, ∀ s s', bit s ≠ bit s' → (shamir t z).advantage L s s' = 1

/-- The base `2 / π` is the best possible. -/
def BaseIsSharp : Prop :=
  ∀ (n t p : ℕ) [Fact p.Prime], 1 ≤ t → t ≤ n → ∀ z : Fin n → ZMod p, ValidPoints z →
    ∃ (L : Leakage (ZMod p) n 1) (s s' : ZMod p), (2 / π) ^ t ≤ (shamir t z).advantage L s s'

/-- The order `log n` is the best possible: `log t + 2` bits from each share tell two secrets apart with certainty. -/
def LogarithmIsSharp : Prop :=
  ∀ (n t m p : ℕ) [Fact p.Prime], 1 ≤ t → t ≤ n → 4 * t ≤ 2 ^ m → ∀ z : Fin n → ZMod p, ValidPoints z →
    ∃ (L : Leakage (ZMod p) n m) (s s' : ZMod p), (shamir t z).advantage L s s' = 1

/-- **Section 6,** after Nielsen and Simkin. Modulo a small prime, such as the least above `n`, the threshold cannot be
much below `n / log n`. At such a threshold the leaked bits outnumber the dealer's random bits, and one bit from each
share tells any two secrets apart. -/
def LowThresholdsFail : Prop :=
  ∀ β ε : ℝ, β < 1 → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ β * n / logb 2 n →
    ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 * n → ∀ z : Fin n → ZMod p, ValidPoints z →
      ∃ L : Leakage (ZMod p) n 1, ∀ s s', s ≠ s' → 1 - ε ≤ (shamir t z).advantage L s s'

/-- **Theorem A.1.** The theorem is false for some linear threshold schemes. Coordinate `0` of a codeword is the secret
and the others are the shares, and no sharing of `0` leaks the same bits as a sharing of `(p - 1) / 2`. -/
def OtherCodesFail : Prop :=
  ∀ n t : ℕ, 1 ≤ t → t ≤ (6 / 10 ^ 7 * n : ℝ) → ∀ (p : ℕ) [Fact p.Prime], (n + 1).choose t + 1 < p →
    ∃ (code : LinearCode (ZMod p) (Fin (n + 1))) (L : Fin n → ZMod p → Bool), IsMDS code t ∧
      ∀ x ∈ code, ∀ x' ∈ code, x 0 = 0 → x' 0 = ((p - 1) / 2 : ℕ) → ∃ i, L i (x i.succ) ≠ L i (x' i.succ)

end ShamirLeakage

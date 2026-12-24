import AnyHardCode.Definitions
import AnyHardCode.Definitions.Advice
import AnyHardCode.Definitions.Quantum
import Shared.Cryptography.Definitions.KeyAgreement

/-! # Key agreement from any one hard code: the statements

There is one section for each row of the paper's Table 1. -/

noncomputable section
namespace AnyHardCode.Statements
open Complexity Cryptography Filter Real
open scoped RightActions

/-! ## Prime fields larger than the length -/

/-- One machine turns any eavesdropper with advantage `η` on the protocol of a code into a solver for that code, with
`N = poly(p) / η²` calls to her and one call to graph isomorphism. It is given the code, the copy, and `N` in binary, so
it takes time poly(p, log N) for each call. -/
def MachineReduction (P : (Σ s : Shape, s.Code) → BitAgreement) : Prop :=
  ∃ (C : ℕ) (M : ∀ i : Σ s : Shape, s.Code × s.Code × Binary ℕ, Solver i.1.Code),
    Solver.IsUniform M ∧ (∀ i, (M i).vertices ≤ 3 * (i.1.n * i.1.p) ^ 2) ∧
    ∀ (s : Shape) (x : s.Code) (E : Eve) (η : ℝ), 0 < η → η ≤ E.advantage (P ⟨s, x⟩) →
      ∀ (iso : IsoFinder) (N : ℕ), s.p ^ C / η ^ 2 ≤ N → Solves x fun x' => (M ⟨s, x, x', ⟨N⟩⟩).run E iso N

/-- The same for circuits, with `G` gates for graph isomorphism: a code whose protocol is broken is not hard. -/
def CircuitReduction (P : (Σ s : Shape, s.Code) → BitAgreement) : Prop :=
  ∃ C : ℕ, ∀ (s : Shape) (x : s.Code) (S G : ℕ) (η : ℝ), Broken (P ⟨s, x⟩) S η →
    (∀ v ≤ 3 * (s.n * s.p) ^ 2, IsoCircuit v G) → ¬Hard x (S * s.p ^ C / η ^ 2 + G)

/-- The crude bounds of the introduction: `O((np)^8)` messages, and `O((np)^41)` bits where the paper allows that many codes. -/
def CrudeBounds (P : (Σ s : Shape, s.Code) → BitAgreement) : Prop :=
  ∃ C : ℕ, ∀ (s : Shape) (x : s.Code),
    (P ⟨s, x⟩).messages ≤ C * (s.n * s.p) ^ 8 ∧ SendsAtMost (P ⟨s, x⟩) (C * (s.n * s.p) ^ 41)

/-- **Theorems 1.2 and 6.1.** Every code of length `n` over a prime field with `p > n` elements defines a bit agreement,
in time poly(p) and with error `2^(-n)`. An eavesdropper who breaks it can unmask any copy of the code by solving one
instance of graph isomorphism. -/
def EveryCode : Prop :=
  ∃ P : (Σ s : Shape, s.Code) → BitAgreement,
    IsUniform P ∧ (∀ x, (P x).error ≤ 1 / 2 ^ x.1.n) ∧ MachineReduction P ∧ CircuitReduction P ∧ CrudeBounds P

/-- **Corollary 6.2(a): key agreement from any one hard code.** Every code defines an efficient and correct bit agreement. If
the code is `T`-hard, then by Babai's theorem an attack of size `S` with advantage `η` needs `S / η²` to be as large as `T`,
up to a polynomial factor and a quasi-polynomial term. -/
def OneHardCode : Prop :=
  ∃ P : (Σ s : Shape, s.Code) → BitAgreement, IsUniform P ∧ (∀ x, (P x).error ≤ 1 / 2 ^ x.1.n) ∧
    (Babai → ∃ C : ℕ, ∀ (s : Shape) (x : s.Code) (T : ℝ), Hard x T →
      ∀ S η, Broken (P ⟨s, x⟩) S η → T < S * s.p ^ C / η ^ 2 + 2 ^ logb 2 s.p ^ C)

/-- **The remark after Theorem 1.2.** The machine of `EveryCode` does nothing with the eavesdropper but call her. So if the
code is hard for quantum circuits, then the same bound holds for quantum attacks on its protocol. -/
def QuantumEavesdroppers : Prop :=
  Babai → ∀ P, MachineReduction P → ∀ advice, ∃ C : ℕ, ∀ (s : Shape) (x : s.Code) (T : ℝ), QuantumHard advice x T →
    ∀ S η, QuantumBroken advice (P ⟨s, x⟩) S η → T < S * s.p ^ C / η ^ 2 + 2 ^ logb 2 s.p ^ C

/-- **Corollary 6.2(b).** If weakly hard codes of each length `n` can be sampled in polynomial time, the parties need no
common input but `n`. (The sampler writes `p` in unary, so `p` is polynomial in `n`.) -/
def SampledCodes : Prop :=
  ∀ (D : ℕ → Law (Σ s : Shape, s.Code)) (b : ℕ), Samplable D → (∀ n ≥ 2, ∀ x ∈ (D n).support, x.1.n = n) →
    ∃ P : ℕ → BitAgreement, IsUniform P ∧ (∀ᶠ n : ℕ in atTop, (P n).error ≤ 2 * n ^ (b + 1) / 2 ^ n) ∧
      (Babai → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, WeaklyHard (D n) T (1 / n ^ b) →
        ∀ S η, Broken (P n) S η → 1 / 2 ^ n ≤ η → T < S * n ^ C / η ^ 3 + 2 ^ logb 2 n ^ C)

/-- So if the sampled codes are weakly hard for every quasi-polynomial size, then key agreement exists, as it is usually
defined. -/
def KeyAgreementFromCodes : Prop :=
  Babai → ∀ (D : ℕ → Law (Σ s : Shape, s.Code)) (b : ℕ), Samplable D → (∀ n ≥ 2, ∀ x ∈ (D n).support, x.1.n = n) →
    (∀ c : ℕ, ∀ᶠ n : ℕ in atTop, WeaklyHard (D n) (2 ^ Nat.log 2 n ^ c) (1 / n ^ b)) → KeyAgreementExists Polynomially

/-! ## Fixed fields, with advice

From here on, the elements of the field may be written as any distinct strings of one length (`Bits F` and `Faithful F`). -/

section
variable (P : Word → BitAgreement) (G X : Type) [Group G] [Bits G] [Bits X] [MulAction Gᵐᵒᵖ X] (S ℓ T : ℕ)

/-- Let the eavesdropper be any function `D` of what she is shown and of at most `S` coins. If no string of length `ℓ` is
`S`-secure against her, then a circuit of size `T` with gates for `D` answers the search problem for every pair of objects. The
circuit may depend on `D`. If `D` has size `S`, then it needs no such gates. -/
def EavesdropperSolvesSearch : Prop := ∀ m, ∀ r ≤ S, ∀ D : Str m × Str r → F2,
  (∀ z : Word, z.length = ℓ → ¬SecureAgainst P S z (.ofFun D)) →
    ∃ A : (Str m × Str r → F2) → X × X → Option G,
      (∀ x y, Answers ⊤ x y (A D (x, y))) ∧ HasOracleCirc A T ∧ (HasCirc D S → HasCirc (A D) T)

/-- For each object, either one string of length `ℓ` is `S`-secure against every eavesdropper of size `S`, or a circuit of size
`T` unmasks every copy of the object. -/
def SecureOrSolvable : Prop := ∀ x : X,
  (∃ z : Word, z.length = ℓ ∧ ∀ E : Eve, E.HasSize S → SecureAgainst P S z E) ∨
    ∃ f : X → G, HasCirc f T ∧ ∀ g : G, x <• f (x <• g) = x <• g

end

/-- **Theorem 11.2: a secure protocol or a solver.** These two claims, its parts (a) and (b), hold for every efficient action of
the masks, from a quasi-polynomial length on. -/
def SecureProtocolOrSolver : Prop := Maroti → BabaiForStrings → ∃ P : Word → BitAgreement, IsUniform P ∧
  ∀ (F : Type) [Field F] [Finite F] [Bits F] [Faithful F] (b : ℕ), ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (X : Type) [Bits X] [Faithful X] [MulAction (Mon F n)ᵐᵒᵖ X], EfficientAction (Mon F n) X (n ^ b) (quasiPoly b n) →
      ∀ S ≥ 2, ∀ ℓ ≥ quasiPoly C n * Nat.log 2 S ^ C,
        EavesdropperSolvesSearch P (Mon F n) X S ℓ ((S * ℓ) ^ C) ∧ SecureOrSolvable P (Mon F n) X S ℓ ((S * ℓ) ^ C)

/-- **Corollary 11.3: one hard code, with advice.** Let a code be hard for size `poly(S)` times a quasi-polynomial. Then with some
advice `z` the parties agree on a bit that is secret from all eavesdroppers of size `S`. The advice and the parties' work are
quasi-polynomial in `n`, and only polylogarithmic in `S`. Each eavesdropper is chosen after `z`, and can wire it into her
circuit at no cost. -/
def OneHardCodeWithAdvice : Prop := Maroti → BabaiForStrings → Luks → ∃ P : Word → BitAgreement, IsUniform P ∧
  ∀ (F : Type) [Field F] [Finite F] [Bits F] [Faithful F], ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ x : Mat F n, ∀ S : ℕ, 2 ≤ S → Hard x (S ^ C * quasiPoly C n) →
      ∃ z : Word, z.length ≤ quasiPoly C n * Nat.log 2 S ^ C ∧
        (P z).error ≤ 1 / S ∧ ∀ E : Eve, E.HasSize S → E.advantage (P z) ≤ 1 / S

open Classical in
/-- **Corollary 11.4: the worst case.** If no circuits of quasi-polynomial size decide, at all large lengths, whether two
codes are equivalent, then auxiliary-input key agreement exists. -/
def KeyAgreementFromWorstCase : Prop := Maroti → BabaiForStrings → Luks →
  ∀ (F : Type) [Field F] [Finite F] [Bits F] [Faithful F],
    (∀ C, ∃ᶠ n in atTop, ¬HasCirc (fun x : Mat F n × Mat F n => decide (∃ h, Unmasks x.1 x.2 h)) (quasiPoly C n)) →
      AuxiliaryInputKeyAgreement

/-! ## Fixed fields, without advice -/

/-- **Theorem 12.1.** Over a fixed field, each code defines a polynomial-time bit agreement with error `2^(-l)`. If the code is
`2^(cn)`-hard, then the agreement is secure: an attack of size `S` with advantage `η ≥ 2^(-σ)` needs `S / η² > 2^(c'n)`. Here `n`
is large, and the paper takes `c' = 0.99 c`. The common input is the code, `l` (the paper's λ) and `σ`. -/
def ExponentiallyHardCode : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (c c' : ℝ), 0 < c' → c' < c →
    ∃ (C : ℕ) (P : (Σ n, Mat F n) × ℕ × ℕ → BitAgreement), IsUniform P ∧
      ∀ᶠ n : ℕ in atTop, ∀ x : Mat F n, ∀ l ∈ Finset.Icc 1 n, ∀ σ ∈ Finset.Icc 1 n,
        let Q := P (⟨n, x⟩, l, σ)
        Q.messages ≤ (n : ℝ) ^ 2 * logb 2 n ^ C ∧ SendsAtMost Q (l * σ * (n : ℝ) ^ (6.5 : ℝ) * logb 2 n ^ C) ∧
        Q.error ≤ 1 / 2 ^ l ∧
        (Hard x (2 ^ (c * n)) → ∀ S η, Broken Q S η → 1 / 2 ^ σ ≤ η → 2 ^ (c' * n) < S / η ^ 2)

end AnyHardCode.Statements

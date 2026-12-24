import TensorIsomorphism.Definitions.ThreeLadders
import TensorIsomorphism.Definitions.Walk

/-!
# The walk on a ladder: the theorems of Part II

These statements are about the printed protocol on the printed ladders. Where the paper assumes hardness at size `S` and
concludes security at size `S - W`, they assume it at size `S + W` and conclude it at size `S`.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter Ladder Real

/-! ## Any ladder (Section 7) -/

/-- **Theorem 7.4.** The walk on a ladder has `2 L + 1` messages, sends `N (L + D)` objects and has error at most
`e ^ (-λ)`. If masks hide at every level `j ≥ 1`, it is secure. The reduction runs one preimage sampler and computes one
of Alice's lists, and its output is Eve's input. -/
def LadderTheorem : Prop :=
  ∀ (𝓛 : Ladder) (ζ δ : ℝ) (sampler answers lam : ℕ), 𝓛.Valid ζ δ sampler → 𝓛.AnswersIn answers → 1 ≤ lam →
    let P := 𝓛.walk lam
    P.messages = 2 * 𝓛.L + 1 ∧
    (∀ bob alice, total Message.objects (P.transcript bob alice) = 𝓛.N lam * (𝓛.L + 𝓛.D)) ∧
    P.error ≤ exp (-lam) ∧
    ∀ 𝒜 (S : ℕ) (ε : ℝ),
      let W := 𝒜.cost (sampler + answers) (len ((Fin P.messages → Fin (𝓛.N lam) → 𝓛.Message) × F2))
      (∀ j ∈ Set.Icc 1 𝓛.L, MasksHide 𝒜 (𝓛.μ j) (𝓛.mask j) (S + W) ε) →
      Secure 𝒜 P S (4 * lam * 𝓛.Λ * (𝓛.D * (ε + 2 * ζ) + 2 * (𝓛.L - 1) * ε + δ))

/-- On an efficient family of ladders, the walk runs in polynomial time, and Alice's lists have circuits of polynomial
size. -/
def WalkIsEfficient : Prop :=
  ∀ (α : Type) [Coded α] (𝓛 : α → Ladder), Ladder.IsEfficient 𝓛 →
    WalkRunsInPolyTime 𝓛 ∧ ∃ c : ℕ, ∀ a, (𝓛 a).AnswersIn ((codeLength a + 1) ^ c)

/-- **Key agreement from a ladder** (Section 3). An efficient family of ladders with negligible `ζ` and `δ` produces a
key, if masks hide at its levels. -/
def KeysFromLadders : Prop :=
  ∀ (𝒜 : Adversaries) (𝓛 : ℕ → Ladder) (ζ δ : ℕ → ℝ) (c : ℕ), Ladder.IsEfficient 𝓛 →
    (∀ᶠ n in atTop, (𝓛 n).Valid (ζ n) (δ n) (n ^ c)) → Negligible ζ → Negligible δ →
    (Polynomially fun n S ε => ∀ j ∈ Set.Icc 1 (𝓛 n).L, MasksHide 𝒜 ((𝓛 n).μ j) ((𝓛 n).mask j) S ε) →
    KeyAgreement 𝒜 fun n => 2 * (𝓛 n).L + 1

/-! ## Codes (Section 8.1) -/

/-- Generator matrices form an efficient ladder with `ζ = 0` and `δ = q ^ (k - n)`. -/
def CodesFormALadder : Prop :=
  (Ladder.IsEfficient fun (F, k, n) => codeLadder F k n) ∧
  ∃ c : ℕ, ∀ (F : GF) (k n : ℕ), 1 ≤ k → k < n → (codeLadder F k n).Valid 0 (1 / F.q ^ (n - k)) ((n + F.q) ^ c)

/-- **Example 8.1.** The walk on that ladder has `2 (n - k) + 3` messages and sends `O(λ q n⁴)` matrices. Eve's
advantage is `O(λ q n³ ε + λ n q ^ (k - n))`, where `ε` bounds the distinguishing advantage on matrices. -/
def CodeTheorem : Prop :=
  (WalkRunsInPolyTime fun (F, k, n) => codeLadder F k n) ∧
  ∃ c : ℕ, ∀ (F : GF) (k n lam : ℕ), 1 ≤ k → k < n → 1 ≤ lam →
    let P := (codeLadder F k n).walk lam
    P.messages = 2 * (n - k) + 3 ∧
    (∀ bob alice, total Message.objects (P.transcript bob alice) ≤ c * lam * F.q * n ^ 4) ∧
    P.error ≤ exp (-lam) ∧
    ∀ 𝒜 (S : ℕ) (ε : ℝ), MasksHide 𝒜 (unif (Mat F k n)) maskMatrix (S + (n + F.q + lam) ^ c) ε →
      Secure 𝒜 P S (c * (lam * F.q * n ^ 3 * ε + lam * n / F.q ^ (n - k)))

/-- The advantage changes by at most `3 q ^ (k - n)` between the assumption on matrices and decisional code
equivalence. -/
def MatricesAndCodes : Prop :=
  ∃ c : ℕ, ∀ 𝒜 (F : GF) (k n S : ℕ) (ε : ℝ), k < n →
    let OnMatrices := MasksHide 𝒜 (unif (Mat F k n)) maskMatrix
    (DCE 𝒜 F k n (S + (n + F.q) ^ c) ε → OnMatrices S (ε + 3 / F.q ^ (n - k))) ∧
    (OnMatrices (S + (n + F.q) ^ c) ε → DCE 𝒜 F k n S (ε + 3 / F.q ^ (n - k)))

/-! ## Tensors (Section 8.2) -/

/-- Tensors form an efficient ladder with `ζ = δ = q ^ (-n)`. Its levels `1, …, L` have exactly the formats of Theorem
1.1. -/
def TensorsFormALadder : Prop :=
  (Ladder.IsEfficient fun (F, n) => tensorLadder F n) ∧
  ∃ c : ℕ, ∀ (F : GF) (n : ℕ), 3 ≤ n →
    let 𝓛 := tensorLadder F n
    𝓛.Valid (1 / F.q ^ n) (1 / F.q ^ n) ((n + F.q) ^ c) ∧
    𝓛.D = (F.q + 1) * (𝓛.L - n + n ^ 2) ∧
    tensorFormat F n '' Set.Icc 1 𝓛.L = formats n

/-- **Theorem 8.2.** The walk on that ladder runs in time `poly(n, q, λ)`, has `O(n³)` messages, sends `O(λ q n⁹)`
tensors and has error at most `e ^ (-λ)`. If decisional tensor isomorphism holds with advantage `ε` at all the formats,
then Eve's advantage is `O(λ q n⁶ (ε + q ^ (-n)))`. -/
def TensorTheorem : Prop :=
  (WalkRunsInPolyTime fun (F, n) => tensorLadder F n) ∧
  ∃ c : ℕ, ∀ (F : GF) (n lam : ℕ), 3 ≤ n → 1 ≤ lam →
    let P := (tensorLadder F n).walk lam
    P.messages ≤ c * n ^ 3 ∧
    (∀ bob alice, total Message.objects (P.transcript bob alice) ≤ c * lam * F.q * n ^ 9) ∧
    P.error ≤ exp (-lam) ∧
    ∀ 𝒜 (S : ℕ) (ε : ℝ), (∀ f ∈ formats n, DTI 𝒜 F f (S + (n + F.q + lam) ^ c) ε) →
      Secure 𝒜 P S (c * lam * F.q * n ^ 6 * (ε + 1 / F.q ^ n))

/-- **The figures of the introduction.** Over the field with two elements, with `n = 256` and `λ = 28`, the error is at
most `2 ^ (-40)`, there are 34 million messages, and they hold `2 ^ 108` bytes to within one per cent. The factor of
`ε` in the bound of Theorem 7.4 is `2 ^ 59` to within eleven per cent. -/
def Figures : Prop :=
  ∀ F : GF, F.q = 2 →
    let 𝓛 := tensorLadder F 256
    let P := 𝓛.walk 28
    P.error ≤ 1 / 2 ^ 40 ∧ P.messages = 33684995 ∧
    (∀ bob alice, |(total Message.bits (P.transcript bob alice) : ℝ) / 8 / 2 ^ 108 - 1| ≤ 1 / 100) ∧
    |(4 * 28 * 𝓛.Λ * (𝓛.D + 2 * (𝓛.L - 1)) : ℝ) / 2 ^ 59 - 1| ≤ 11 / 100

/-! ## Forms (Section 8.3) -/

/-- Lists of each type form an efficient ladder with `ζ = δ = q ^ (-n)`, whose levels have the formats of Theorem
8.3. -/
def FormsFormALadder : Prop :=
  ∀ τ : FormType, (Ladder.IsEfficient fun (F, n) => formLadder F τ n) ∧
  ∃ c : ℕ, ∀ (F : GF) (n : ℕ), 5 ≤ n →
    (formLadder F τ n).Valid (1 / F.q ^ n) (1 / F.q ^ n) ((n + F.q) ^ c) ∧ ∀ j, formFormat F τ n j ∈ formFormats n

/-- **Theorem 8.3.** The bounds of Theorem 8.2 hold for each type of form. -/
def FormTheorem : Prop :=
  ∀ τ : FormType, (WalkRunsInPolyTime fun (F, n) => formLadder F τ n) ∧
  ∃ c : ℕ, ∀ (F : GF) (n lam : ℕ), 5 ≤ n → 1 ≤ lam →
    let P := (formLadder F τ n).walk lam
    P.messages ≤ c * n ^ 3 ∧
    (∀ bob alice, total Message.objects (P.transcript bob alice) ≤ c * lam * F.q * n ^ 9) ∧
    P.error ≤ exp (-lam) ∧
    ∀ 𝒜 (S : ℕ) (ε : ℝ), (∀ k v, (k, v) ∈ formFormats n → DFI 𝒜 F τ k v (S + (n + F.q + lam) ^ c) ε) →
      Secure 𝒜 P S (c * lam * F.q * n ^ 6 * (ε + 1 / F.q ^ n))

/-! ## Every format is needed (Section 9) -/

/-- **Proposition 9.1.** Let any randomized function distinguish with advantage `η + 3 q ^ (-n)` at the format of a
level `i + 1`. Then one call to it gives Eve the advantage `η / (2 Λ)`, and `N` calls give her the key except with
probability `e ^ (-4 λ η²)`. By `TensorsFormALadder`, every format of Theorem 8.2 is that of such a level. -/
def EveryFormatIsNeeded : Prop :=
  ∀ (F : GF) (n lam : ℕ), 3 ≤ n →
    let 𝓛 := tensorLadder F n
    ∀ (i : 𝓛.Round) (u : 𝓛.Child i),
      let T := Tensor F (tensorFormat F n (i + 1))
      ∀ (distinguisher : T × T → Law F2) (η : ℝ), 0 < η →
        η + 3 / F.q ^ n ≤ ((maskedPair (unif T) maskTensor).bind distinguisher).pr (· = 1) -
          (((unif T).prod (unif T)).bind distinguisher).pr (· = 1) →
        (∀ r, 1 / 2 + η / (2 * 𝓛.Λ) ≤ success (𝓛.walk lam) (oneCall i u distinguisher r)) ∧
        1 - exp (-(4 * lam * η ^ 2)) ≤ success (𝓛.walk lam) (manyCalls i u distinguisher)

/-- The eavesdropper with one call is a circuit of the distinguisher's kind, and only polynomially larger. So the
security of the walk implies the assumption at every format. -/
def SecurityImpliesAssumption : Prop :=
  ∃ c : ℕ, ∀ 𝒜 (F : GF) (n lam S : ℕ) (ε : ℝ), 3 ≤ n → 1 ≤ lam →
    Secure 𝒜 ((tensorLadder F n).walk lam) (S + (n + F.q + lam) ^ c) ε →
    ∀ f ∈ formats n, DTI 𝒜 F f S (2 * (tensorLadder F n).Λ * ε + 3 / F.q ^ n)

/-- **The protocol is exactly as secure as its weakest format.** With `λ = n`, the walk is secure against polynomial
size if and only if the hypothesis of Theorem 1.1 holds. -/
def SecureIffAssumption : Prop :=
  ∀ 𝒜 (F : GF), (Polynomially fun n => Secure 𝒜 ((tensorLadder F n).walk n)) ↔ TensorAssumption 𝒜 F

end TensorIsomorphism

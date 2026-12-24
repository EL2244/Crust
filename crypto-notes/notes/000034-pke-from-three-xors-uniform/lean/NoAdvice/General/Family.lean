import NoAdvice.General.Assumption
import NoAdvice.General.TestedString
import NoAdvice.PublicKeys.Compressing

/-! # Noisy tables and generators at every scale

This file says what the construction supplies at one scale. `OneScale` builds such a family from the three objects, and
`TwoScales` turns it into a compressing obfuscator.

One family serves all choices of the constants. So the exponents of its running time are known before the constants are
chosen, and the constants can be chosen to beat them. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif

variable {α : Type}

/-- From every public string that passes the test, a generator G with one bit of stretch is computed, together with
branching programs of size c for its bits. It is pseudorandom for algorithms in every context that is `ok`. -/
structure DrawnGenerator (e : α → Unif.Tree) (J : α → ℕ) (ok : Premise α) : Type extends string : TestedString e J where
  (N c : string.Passed → ℕ)
  G : ∀ x, V (N x) → V (N x) × F2
  time : UStep string.code G c
  secure : ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → string.Passed),
    (PTree e' fun x => string.code (ψ x)) → (ok e' fun x => (ψ x).1.1) → LooksUniform e' fun x => G (ψ x)

/-- From every public string that passes the test, noisy tables X are computed. They have at most 2^n entries and the
bias 2^-p, and they are secure against algorithms in every context that is `ok`. -/
structure DrawnTables (e : α → Unif.Tree) (n p ℓ J : α → ℕ) (ok : Premise α) : Type 1
    extends string : TestedString e J where
  (n₁ n₂ d σ : string.Passed → ℕ)
  (Ω K K' A R : Spaces string.Passed)
  X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x)
  time : UTables string.code X σ
  entries : ∀ x, n₁ x + n₂ x ≤ n x.1.1
  correct : ∀ x, (X x).Correct (2 ^ p x.1.1) (1 / 2 ^ p x.1.1)
  cost_pos : ∀ x, 0 < σ x
  /-- The cost σ of one entry, times the length of its inputs plus the dimension d, is 2^ℓ times below the number of
  entries. -/
  saves : ∀ x,
    σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ x.1.1 ≤ 2 ^ (n₁ x + n₂ x)
  secure : ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → string.Passed),
    (PTree e' fun x => string.code (ψ x)) → (ok e' fun x => (ψ x).1.1) → SecureTables e' fun x => X (ψ x)

/-- Every parameter has a scale z, noisy tables and a generator. Both are computed in time 2^O(n), and their tests fail
with probability at most 2^-2^z. -/
structure ScaleFamily : Type 1 where
  Param : Type
  e : Param → Unif.Tree
  (z n p ℓ : Param → ℕ)
  (tablesOk generatorOk : Premise Param)
  tables : DrawnTables e n p ℓ (fun a => 2 ^ z a) tablesOk
  generator : DrawnGenerator e (fun a => 2 ^ z a) generatorOk
  scale : PTime e fun a => 2 ^ z a
  points : PTime e fun a => 2 ^ n a
  bias : PTime e fun a => 2 ^ p a
  size : ExpSize e n
  p_pos : ∀ a, 0 < p a
  n_le : ∀ a, n a ≤ 2 ^ p a

/-- A choice of the constants, with Λ/P above κ. It has one parameter for every scale y + z₀. Wherever the `Objects` are
secure at that scale, so are its tables and its generator. -/
structure ScaleFamily.Scales (F : ScaleFamily) (κ : ℕ) (Objects : Assumption) : Type where
  (U P Λ z₀ : ℕ)
  U_pos : 0 < U
  ratio : κ * (P + 1) ≤ Λ
  param : ℕ → F.Param
  time : PTree (budget id) fun y => F.e (param y)
  z_eq : ∀ y, F.z (param y) = y + z₀
  n_eq : ∀ y, F.n (param y) = U * (y + z₀)
  p_eq : ∀ y, F.p (param y) = P * (y + z₀)
  ℓ_eq : ∀ y, F.ℓ (param y) = Λ * (y + z₀)
  secure : ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (y : γ → ℕ), (PTree e' fun a => budget id (y a)) →
    (Objects e' fun a => y a + z₀) → ∀ {δ : Type} [HasInput δ] {e'' : δ → Unif.Tree} {χ : δ → γ}, Extends e'' e' χ →
      (UpToCode F.e F.tablesOk e'' fun a => param (y (χ a))) ∧ UpToCode F.e F.generatorOk e'' fun a => param (y (χ a))

end NoAdvice

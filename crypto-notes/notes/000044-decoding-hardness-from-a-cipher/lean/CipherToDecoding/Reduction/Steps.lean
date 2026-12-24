import CipherToDecoding.Reduction.Setting

/-!
# What each step of the reduction delivers

The cipher gives `Masks` and a `TableEncryption` (Section 10.4). The cycle of masks gives a `Planted` system (Section
11), and garbling gives `FewChecks` (Section 13). The steps are put together in `Reduction.lean`.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Matrix

/-- `Z_κ(X)`: the sum of the monomials of the plaintexts of a *group* `X` of ciphertexts. -/
def Cipher.plainSum (E : Cipher) (d : ℕ) {m : ℕ} (κ : E.Instance) (X : Fin m → Block E.n) : Monomial E.n d → F2 :=
  ∑ j, mon d (E.decrypt κ (X j))

/-- **Masks** (Lemma 10.6). The vectors `Z_κ(X)` are pseudorandom given the groups, and yet one linear form `ψ κ` of
them is nearly always a sparse sum `σ κ` of public features `Γ X`. The error rate falls in proportion to the number of
features. -/
structure Masks (E : Secure) where
  /-- The numbers `d_P`, `m` and `W` of the paper, and the numerator of the error rate. -/
  (degree size weight loss : ℕ → ℕ)
  [few_mon : Few fun s => Monomial (E.cipher s).n (degree s)]
  [few_size : Few fun s => Fin (size s)]
  small_mon : Small fun s => Fintype.card (Monomial (E.cipher s).n (degree s))
  small_weight : Small weight
  small_loss : Small loss
  ψ : ∀ s, (E.cipher s).Instance → Monomial (E.cipher s).n (degree s) → F2
  /-- A fixed vector on which every `ψ κ` is 1. It marks the place of the mask among the entries of `Z_κ(X)`. -/
  unit : ∀ s, Monomial (E.cipher s).n (degree s) → F2
  unit_ψ : ∀ s κ, unit s ⬝ᵥ ψ s κ = 1
  easy : ∀ κ : ∀ s, (E.cipher s).Instance,
    Easy fun s (X : Fin (size s) → Block (E.cipher s).n) => (E.cipher s).plainSum (degree s) (κ s) X
  hidden : ∀ (I : ℕ → Type) [∀ s, Fintype (I s)] [Few I], Hidden fun s => (E.instances s).bind fun κ =>
    law fun X : I s → Fin (size s) → Block (E.cipher s).n => (X, fun i => (E.cipher s).plainSum (degree s) κ (X i))
  relation : ∀ (F : ℕ → Type) [∀ s, Fintype (F s)] [Few F],
    ∃ (Γ : ∀ s, (Fin (size s) → Block (E.cipher s).n) → F s → F2) (σ : ∀ s, (E.cipher s).Instance → F s → F2),
      Easy Γ ∧ (∀ s κ, hammingNorm (σ s κ) ≤ weight s) ∧ ∀ᶠ s in atTop, ∀ κ,
        ((unif _).pr fun X => (E.cipher s).plainSum (degree s) κ X ⬝ᵥ ψ s κ ≠ Γ s X ⬝ᵥ σ s κ) ≤
          loss s / Fintype.card (F s)

attribute [instance] Masks.few_mon Masks.few_size

/-- **The cipher encrypts** a table of vectors of weight at most `W`, one for each name. `enc` draws a key and a text.
The text hides the table, and for each name a small program decrypts its vector. -/
structure TableEncryption (E : Secure) (Name F : ℕ → Type) [∀ s, Fintype (F s)] (W : ℕ → ℕ) where
  Text : ℕ → Type
  [bits : ∀ s, Bits (Text s)]
  [short : Short Text]
  enc : ∀ s, (Name s → F s → F2) → Law (Block (E.cipher s).n × Text s)
  dec : ∀ s, Name s → Block (E.cipher s).n × Text s → F s → F2
  program : ∃ cost width, Small cost ∧ Feasible width ∧
    ∀ᶠ s in atTop, ∀ name, HasProgram (dec s name) (cost s) (width s)
  sparse : ∀ s name z, hammingNorm (dec s name z) ≤ W s
  correct : ∀ s table, ∀ z ∈ (enc s table).support, ∀ name, hammingNorm (table name) ≤ W s → dec s name z = table name
  hides : ∀ table : ∀ s, Name s → F s → F2, (fun s => (enc s (table s)).map Prod.snd) ≋ fun s => (enc s 0).map Prod.snd

attribute [instance] TableEncryption.bits TableEncryption.short

/-- **A planted system** with the rows `R` (Proposition 11.1 and Corollary 11.2): a matrix `H` and a column `w` that
look uniform, although `w = H e` for a vector `e` of small weight. They still look uniform to someone who is told one
position, or none, that is chosen in any way from `e`. -/
structure Planted (R : ℕ → Type) [∀ s, Fintype (R s)] where
  Col : ℕ → Type
  [fintype : ∀ s, Fintype (Col s)]
  [few : Few Col]
  weight : ℕ → ℕ
  small_weight : Small weight
  joint : ∀ s, Law ((Matrix (R s) (Col s) F2 × (R s → F2)) × (Col s → F2))
  solves : ∀ᶠ s in atTop, ∀ p ∈ (joint s).support, p.1.1 *ᵥ p.2 = p.1.2 ∧ hammingNorm p.2 ≤ weight s
  hidden : ∀ share : ∀ s, (Col s → F2) → Col s → F2, (∀ s e, hammingNorm (share s e) ≤ 1) →
    Hidden fun s => (joint s).map fun p => (share s p.2, p.1)

attribute [instance] Planted.fintype Planted.few

/-- A uniform matrix `H` with the rows `R` and the syndrome `H e`, together with `e`. -/
def syndrome (R : Type) {C : Type} [Finite R] [Fintype C] (error : Law (C → F2)) :
    Law ((Matrix R C F2 × (R → F2)) × (C → F2)) :=
  error.bind fun e => law fun H : Matrix R C F2 => ((H, H *ᵥ e), e)

/-- **Decoding with few parity checks is hard** (Corollary 13.3, at a scale): some random vector of feasible length and
small weight is hard to find from `2 ^ s` uniform parity checks. -/
structure FewChecks where
  Col : ℕ → Type
  [fintype : ∀ s, Fintype (Col s)]
  [few : Few Col]
  weight : ℕ → ℕ
  small_weight : Small weight
  error : ∀ s, Law (Col s → F2)
  sparse : ∀ᶠ s in atTop, ∀ e ∈ (error s).support, hammingNorm e ≤ weight s
  hard : Hard fun s => syndrome (Fin (2 ^ s)) (error s)

attribute [instance] FewChecks.fintype FewChecks.few

end CipherToDecoding

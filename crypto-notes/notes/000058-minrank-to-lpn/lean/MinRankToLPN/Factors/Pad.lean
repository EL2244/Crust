import MinRankToLPN.Factors.Thin

/-!
# Pads with two modes

The tensors here have two modes `X` and `Y`, on which secrets will act, and between them a position `(a, ℓ, b)` made of two column
indices and a slice index. Proposition 7.5 gives a pseudorandom tensor that is a sum of four terms. In three of them the mode `X`
appears only in a few binary coefficients: linear forms `U`, bilinear forms `P`, and the left factors `Υ` of a few products. The
fourth term is thin along `Y`.

At first these coefficients have an unknown distribution. The next files make all three uniform. Then `U` and `P` can be replaced by
forms that vanish on the secret, and `Υ` by a pad with one factor less.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K X A S B Y Q R : Type} [Field K] [Algebra F2 K] [Fintype Q] [Fintype R] {u f : ℕ}

/-- Linear forms on `Y`, multiplied by the public vectors `Γ`. -/
def forms (Γ : Q → A × S × B → K) : (Q → Y → F2) →+ (A × S × B → Y → K) :=
  .mk' (fun P c j => ∑ q, P q j • Γ q c) fun _ _ => by ext; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- In each slice, a sum of products of a binary left factor and a right factor `β`. -/
def mix (β : S → R → B → Y → K) : (A × S × R → F2) →+ (A × S × B → Y → K) :=
  .mk' (fun Υ c => ∑ ι, Υ (c.1, c.2.1, ι) • β c.2.1 ι c.2.2) fun _ _ => by
    funext c; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem forms_apply (Γ : Q → A × S × B → K) (P : Q → Y → F2) (c j) : forms Γ P c j = ∑ q, P q j • Γ q c := rfl

theorem mix_apply (β : S → R → B → Y → K) (Υ : A × S × R → F2) (c) :
    mix β Υ c = ∑ ι, Υ (c.1, c.2.1, ι) • β c.2.1 ι c.2.2 := rfl

theorem forms_mem_vanishingOn [Fintype Y] (Γ : Q → A × S × B → K) {P : Q → Y → F2} {V : Submodule F2 (Y → F2)}
    (h : ∀ y ∈ V, ∀ q, P q ⬝ᵥ y = 0) (c) : forms Γ P c ∈ vanishingOn K V := by
  rw [show forms Γ P c = ∑ q, fun j => P q j • Γ q c from funext fun j => by rw [Finset.sum_apply]; rfl]
  exact Submodule.sum_mem _ fun q _ y hy => by rw [codeword_smul_const, h y hy, zero_smul]

/-- The parts of a tensor, other than its coefficients. -/
structure Pad (K X A S B Y : Type) (u f : ℕ) (R : Type) where
  /-- What multiplies the linear forms. -/
  left : Fin u → A × S × B → Y → K
  /-- What multiplies the bilinear forms. -/
  Γ : Fin f → A × S × B → K
  /-- The right factors of the products. -/
  right : S → R → B → Y → K
  /-- The thin term. -/
  rest : X → A × S × B → Y → K

namespace Pad
variable (p : Pad K X A S B Y u f R)

/-- The tensor with the given coefficients. -/
def tensor (U : X → Fin u → F2) (P : X → Fin f → Y → F2) (Υ : X → A × S × R → F2) : X → A × S × B → Y → K :=
  fun i => codeword p.left (U i) + forms p.Γ (P i) + mix p.right (Υ i) + p.rest i

/-- The last term lies in a thin space. -/
def Thin [Fintype Y] (n w : ℕ) : Prop := ∃ N : Submodule K (Y → K), IsThin N n w ∧ ∀ i c, p.rest i c ∈ N

theorem affineIn_tensor {Ω V : Type} [AddCommGroup V] {σ : Ω → V} {U : Ω → X → Fin u → F2} {P : Ω → X → Fin f → Y → F2}
    {Υ : Ω → X → A × S × R → F2} (hU : AffineIn σ U) (hP : AffineIn σ P) (hΥ : AffineIn σ Υ) :
    AffineIn σ fun ω => p.tensor (U ω) (P ω) (Υ ω) :=
  .pi fun i => (((hU.additive (fun U => codeword p.left (U i)) fun _ _ => codeword_add ..).add
    (hP.additive (fun P => forms p.Γ (P i)) fun _ _ => map_add ..)).add
    (hΥ.additive (fun Υ => mix p.right (Υ i)) fun _ _ => map_add ..)).add (.const _)

variable [Fintype X]

/-- Contraction on the mode `X` acts on the coefficients. -/
theorem codeword_tensor (U P Υ) (x : X → F2) : codeword (p.tensor U P Υ) x =
    codeword p.left (codeword U x) + forms p.Γ (codeword P x) + mix p.right (codeword Υ x) + codeword p.rest x := by
  unfold tensor
  rw [codeword_fun_add, codeword_fun_add, codeword_fun_add, codeword_codeword, map_codeword, map_codeword]

/-- Where the forms vanish, only the products and the thin term are left. -/
theorem contract_mem [Fintype Y] {U P} (Υ) {x : X → F2} {V : Submodule F2 (Y → F2)} {N : Submodule K (Y → K)}
    (hN : ∀ i c, p.rest i c ∈ N) (hU : codeword U x = 0) (hP : ∀ y ∈ V, ∀ q, codeword (V := Fin f → Y → F2) P x q ⬝ᵥ y = 0)
    (c : A × S × B) : codeword (p.tensor U P Υ) x c + mix p.right (codeword Υ x) c ∈ vanishingOn K V ⊔ N := by
  have thin : codeword p.rest x c ∈ N := by
    rw [codeword_at]
    exact N.sum_mem fun i _ => N.smul_of_tower_mem _ (hN i c)
  rw [codeword_tensor, hU, codeword_zero, zero_add, add_right_comm, Pi.add_apply, add_add_cancel_right]
  exact Submodule.add_mem_sup (forms_mem_vanishingOn p.Γ hP c) thin

end Pad

variable (K X A S B Y u f R) in
/-- What we use of **Proposition 7.5**: such a tensor is pseudorandom given `Γ`, for some distribution of its parts and coefficients.
`Factors.Split` derives this form. -/
def HasSplit [Finite K] [Finite X] [Finite A] [Finite S] [Finite B] [Fintype Y] (n w : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (p : Ω → Pad K X A S B Y u f R) (U : Ω → X → Fin u → F2) (P : Ω → X → Fin f → Y → F2)
    (Υ : Ω → X → A × S × R → F2),
    (∀ ω, (p ω).Thin n w) ∧ 𝒟.Pseudorandom ε μ (fun ω => (p ω).Γ) fun ω => (p ω).tensor (U ω) (P ω) (Υ ω)

/-- Such pads exist for all sizes up to `t`, with `n` products and the density `1 / d`. -/
def Splits (d n t : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∀ (K X A S B Y : Type) [Field K] [Algebra F2 K] [Finite K] [Fintype X] [Fintype A] [Fintype S] [Fintype B] [Fintype Y],
    finrank F2 K ≤ t → card X ≤ t → card S ≤ t → card B ≤ t → card Y ≤ t → n ≤ card X → n * card A ≤ card X → n ≤ card Y →
    ∀ u f k, card X ≤ d * u → card X * card Y ≤ d * f → card Y ≤ d * k → HasSplit K X A S B Y (Fin n) u f k (n * card B) 𝒟 ε

end MinRankToLPN.Factors

import AnyHardCode.Calculus.Literals
import AnyHardCode.Calculus.Products
import AnyHardCode.Calculus.Sizes.Linear

/-! # The sizes of the rules of logic

Each of them costs no more than the lines and derivations that it handles. In particular, a premise that is copied to
`Õ(2^j)` cases is paid for that many times. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α F : Type} [Field F] [Fintype F] [Coded F] {Λ j k : α → ℕ} {ι ι' τ : α → Type} [∀ a, Fintype (ι a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι' a)] [∀ a, Coded (ι' a)] [∀ a, Fintype (τ a)] [∀ a, Coded (τ a)]

/-! ## Messages -/

attribute [size] Line.Small.soft

@[size] theorem Soft.pair {X X' : α → Type} [∀ a, Finite (X a)] [∀ a, Coded (X a)] [∀ a, Finite (X' a)]
    [∀ a, Coded (X' a)] (h : Soft Λ (fun a => width (X a)) k) (h' : Soft Λ (fun a => width (X' a)) k) :
    Soft Λ (fun a => width (X a × X' a)) k := ((h.add h').add (.const' 1)).of_le fun _ => width_prod ..

@[size] theorem Soft.tuple {D : ∀ a, ι a → Type} [∀ a i, Finite (D a i)] [∀ a i, Coded (D a i)] (count : Count Λ ι j)
    (h : Soft (fun p : Σ a, ι a => Λ p.1) (fun p => width (D p.1 p.2)) fun p => k p.1) :
    Soft Λ (fun a => width (Tuple (D a))) fun a => j a + k a :=
  ((count.divides.soft_sum (h.add (.const' 1))).add (.const' 1)).of_le fun _ => width_tuple _

@[size] theorem Line.Small.literal {G X : α → Type} [∀ a, Group (G a)] [∀ a, Finite (G a)] [∀ a, Coded (G a)]
    [∀ a, MulAction (G a) (X a)] [∀ a, Finite (X a)] [∀ a, Coded (X a)] {H : ∀ a, Masking (G a)} {y₀ y₁ : ∀ a, X a}
    (h : Soft Λ (fun a => width (X a)) k) : Line.Small Λ (fun a => literal F (H a) (y₀ a) (y₁ a)) k :=
  ⟨show Soft Λ (fun a => width (Tuple fun _ : F => X a)) k by size⟩

namespace Derivation.Small

/-! ## Two inputs -/

section
variable {Γ Θ A A' B B' : α → Line F}

@[size] theorem left (h : Line.Small Λ A k) (h' : Line.Small Λ B k) :
    Small Λ (fun a => (left : A a ⋏ B a ⊢ A a)) k := by size

@[size] theorem right (h : Line.Small Λ A k) (h' : Line.Small Λ B k) :
    Small Λ (fun a => (right : A a ⋏ B a ⊢ B a)) k := by size

@[size] theorem inLeft (h : Line.Small Λ A k) (h' : Line.Small Λ B k) :
    Small Λ (fun a => (inLeft : A a ⊢ A a ⋎ B a)) k := by size

@[size] theorem inRight (h : Line.Small Λ A k) (h' : Line.Small Λ B k) :
    Small Λ (fun a => (inRight : B a ⊢ A a ⋎ B a)) k := by size

@[size] theorem both {d : ∀ a, Γ a ⊢ A a} {d' : ∀ a, Γ a ⊢ B a} (h : Small Λ d k) (h' : Small Λ d' k) :
    Small Λ (fun a => both (d a) (d' a)) k := by have := h.source; size

@[size] theorem either {d : ∀ a, A a ⊢ Θ a} {d' : ∀ a, B a ⊢ Θ a} (h : Small Λ d k) (h' : Small Λ d' k) :
    Small Λ (fun a => either (d a) (d' a)) k := by have := h.target; size

@[size] theorem inAnd {d : ∀ a, A a ⊢ A' a} {d' : ∀ a, B a ⊢ B' a} (h : Small Λ d k) (h' : Small Λ d' k) :
    Small Λ (fun a => inAnd (d a) (d' a)) k := by size

@[size] theorem inOr {d : ∀ a, A a ⊢ A' a} {d' : ∀ a, B a ⊢ B' a} (h : Small Λ d k) (h' : Small Λ d' k) :
    Small Λ (fun a => inOr (d a) (d' a)) k := by size

/-! ## Gadgets and products -/

@[size] theorem ofGadget {M Q R : α → Type} [∀ a, Coded (M a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)]
    [∀ a, Finite (Q a)] [∀ a, Finite (R a)] {ask : ∀ a, F → Law (M a × Q a)} {relay : ∀ a, (A a).Data → Law (Q a)}
    {reply : ∀ a, F → Q a → Law (R a)} {read : ∀ a, M a → R a → Law (B a).Data}
    {gadget : ∀ a, IsGadget (A a) (B a) (ask a) (relay a) (reply a) (read a)} (hQ : Soft Λ (fun a => width (Q a)) k)
    (hR : Soft Λ (fun a => width (R a)) k) (hA : Line.Small Λ A k) (hB : Line.Small Λ B k) :
    Small Λ (fun a => ofGadget (A a) (B a) (ask a) (relay a) (reply a) (read a) (gadget a)) k :=
  have round : Soft Λ (fun a => width (Tuple fun _ : F => Q a) + width (F × Tuple fun _ : F => R a)) k := by size
  trans (B := fun a => ⋁ _ : F, B a) (ofRound round hA (by size)) (by size)

end

variable {Γ Θ : α → Line F} {Ξ : ∀ a, Gate F (ι a)} {A B : ∀ a, ι a → Line F}

@[size] theorem products {Ξ' : ∀ a, Gate F (ι' a)} {Ξ'' : ∀ a, Gate F (τ a)} {A' : ∀ a, ι' a → Line F}
    {l : ∀ a, τ a → ι a} {r : ∀ a, τ a → ι' a}
    {maps : ∀ a s c s' c', (Ξ a).Shares s c → (Ξ' a).Shares s' c' →
      (Ξ'' a).Shares (s * s') fun t => c (l a t) * c' (r a t)}
    (count : Count Λ ι j) (count' : Count Λ ι' j) (terms : Count Λ τ j)
    (h : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1)
    (h' : Line.Small (fun p : Σ a, ι' a => Λ p.1) (fun p => A' p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => products (Ξ a) (Ξ' a) (Ξ'' a) (A a) (A' a) (l a) (r a) (maps a)) fun a => j a + k a := by size

/-! ## Many inputs -/

@[size] theorem conjunct {i : ∀ a, ι a} (count : Count Λ ι j)
    (h : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => conjunct (A a) (i a)) fun a => j a + k a := by size

@[size] theorem disjunct {i : ∀ a, ι a} (count : Count Λ ι j)
    (h : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => disjunct (A a) (i a)) fun a => j a + k a := by size

@[size] theorem each {d : ∀ a i, Γ a ⊢ B a i} (count : Count Λ ι j) (premise : Line.Small Λ Γ k)
    (h : Small (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => each (d a)) fun a => j a + k a := by size

@[size] theorem usingIn {d : ∀ a i, Γ a ⋏ A a i ⊢ B a i} (count : Count Λ ι j) (premise : Line.Small Λ Γ k)
    (inputs : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1)
    (h : Small (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => usingIn (Ξ a) (d a)) fun a => j a + k a := by size

@[size] theorem usingEither {A B : α → Line F} {d : ∀ a, Γ a ⋏ A a ⊢ Θ a} {d' : ∀ a, Γ a ⋏ B a ⊢ Θ a}
    (premise : Line.Small Λ Γ k) (hA : Line.Small Λ A k) (hB : Line.Small Λ B k) (h : Small Λ d k) (h' : Small Λ d' k) :
    Small Λ (fun a => usingEither (d a) (d' a)) k := by have := h.target; size

end Derivation.Small

end AnyHardCode

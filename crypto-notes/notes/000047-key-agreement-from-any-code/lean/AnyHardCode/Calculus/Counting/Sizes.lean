import AnyHardCode.Calculus.Counting.Merge
import AnyHardCode.Calculus.Sizes.Trees

/-! # The size of a merge

A merge handles the line of each hole a few times, and the alternative once for each hole and each moment. -/

noncomputable section
namespace AnyHardCode
open Complexity Derivation

variable {α F : Type} [Field F] [Fintype F] [Coded F] {Λ K : α → ℕ}

/-- A bound that holds in each of two cases. -/
theorem Soft.of_cover {β γ : Type} {f : α → ℕ} (φ : β → α) (ψ : γ → α) (h : Soft (Λ ∘ φ) (f ∘ φ) (K ∘ φ))
    (h' : Soft (Λ ∘ ψ) (f ∘ ψ) (K ∘ ψ)) (cover : ∀ a, (∃ b, φ b = a) ∨ ∃ b, ψ b = a) : Soft Λ f K := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c', fun a => ?_⟩
  rcases cover a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact (h b).trans (by dsimp; gcongr <;> omega)
  · exact (h' b).trans (by dsimp; gcongr <;> omega)

attribute [size] Soft.two_pow

section
variable {ι ι' κ τ σ : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι' a)] [∀ a, Coded (ι' a)]
  [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Fintype (τ a)] [∀ a, Coded (τ a)]
  [∀ a, Fintype (σ a)] [∀ a, Coded (σ a)] {E : α → Extension F} {Ξ : ∀ a, Gate F (ι a × Fin (E a).dim)}
  {Ξ' : ∀ a, Gate F (ι' a × Fin (E a).dim)} {Θ : ∀ a, Gate F (κ a × Fin (E a).dim)} {A : ∀ a, ι a → Line F}
  {A' : ∀ a, ι' a → Line F} {B : ∀ a, κ a → Line F} {C : ∀ a, τ a → Line F} {l : ∀ a, τ a → ι a} {r : ∀ a, τ a → ι' a}
  {source : ∀ a, σ a → τ a} {target : ∀ a, σ a → κ a} {coef : ∀ a, σ a → (E a).K}
  {d : ∀ a t, A a (l a t) ⋏ A' a (r a t) ⊢ C a t} {same : ∀ a u, C a (source a u) = B a (target a u)} {j k : α → ℕ}

/-- The products all have one size, and each of their sums may have a size `2^w` of its own. -/
theorem Extension.quadratic_small {maps : ∀ a, _} (w : ∀ a, κ a → ℕ) (field : Soft Λ (fun a => (E a).dim) fun _ => 0)
    (count : Count Λ ι j) (count' : Count Λ ι' j) (products : Count Λ τ j)
    (hA : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1)
    (hA' : Line.Small (fun p : Σ a, ι' a => Λ p.1) (fun p => A' p.1 p.2) fun p => k p.1)
    (hd : Small (fun p : Σ a, τ a => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1)
    (hB : Line.Small (fun p : Σ a, κ a => Λ p.1) (fun p => B p.1 p.2) fun p => w p.1 p.2) (le : ∀ a i, w a i ≤ K a)
    (total : Soft Λ (fun a => ∑ u, 2 ^ w a (target a u) + ∑ i, 2 ^ w a i) K) :
    Small Λ (fun a => (E a).quadratic (Ξ a) (Ξ' a) (Θ a) (A a) (A' a) (C a) (B a) (l a) (r a) (source a) (target a) (coef a)
      (d a) (fun u => .ofEq (same a u)) (maps a)) fun a => max (j a + k a) (K a) := by
  have hC := hd.target
  have outputs := hB.pull (fun p : Σ a, κ a × Fin (E a).dim => ⟨p.1, p.2.1⟩) _ fun _ => le_rfl
  have terms := hB.pull (fun p : Σ a, σ a × (Fin (E a).dim × Fin (E a).dim) × Fin (E a).dim => ⟨p.1, target p.1 p.2.1⟩) _
    fun _ => le_rfl
  have first := total.of_le fun _ => Nat.le_add_right ..
  have second := total.of_le fun _ => Nat.le_add_left ..
  simp only [Extension.quadratic]
  refine .trans (by size) (.trans (by size) ?_)
  refine .linear' (A := fun a (t : τ a × Fin (E a).dim × Fin (E a).dim) => C a t.1)
    (B := fun a (i : κ a × Fin (E a).dim) => B a i.1) (fun p => w p.1 p.2.1) (fun _ => le_max_of_le_right (le _ _))
    ?_ (by size) ?_ ?_
  · simp only [Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    size
  · exact outputs
  · exact .ofEq terms

end

/-- There are `2^p` holes, with lines of size `2^z`, and `2^m` moments, and the alternative has size `2^k`. -/
@[size] theorem Holes.merge_small {P : α → Type} [∀ a, Fintype (P a)] [∀ a, Coded (P a)] [∀ a, DecidableEq (P a)]
    {H : ∀ a, Holes F (P a)} {i j p m k z : α → ℕ} {pos : ∀ a, 0 < i a ∧ 0 < j a} {Z Z' Z'' : ∀ a, P a → Line F}
    {Ψ : α → Line F} {d : ∀ a p, Z a p ⊢ Z'' a p} {d' : ∀ a p, Z' a p ⊢ Z'' a p} {clash : ∀ a p, Z a p ⋏ Z' a p ⊢ Ψ a}
    (holes : Count Λ P p) (field : Soft Λ (fun a => (H a).E.dim) fun _ => 0) (hi : Soft Λ i m) (hj : Soft Λ j m)
    (hΨ : Line.Small Λ Ψ k) (hd : Small (fun x : Σ a, P a => Λ x.1) (fun x => d x.1 x.2) fun x => z x.1)
    (hd' : Small (fun x : Σ a, P a => Λ x.1) (fun x => d' x.1 x.2) fun x => z x.1)
    (hclash : Small (fun x : Σ a, P a => Λ x.1) (fun x => clash x.1 x.2) fun x => z x.1) :
    Small Λ (fun a => (H a).merge (i a) (j a) (pos a) (d a) (d' a) (clash a))
      fun a => max (max (p a) (2 * m a) + max (z a) (k a)) (max (p a + z a) (max (p a) (m a) + m a + k a)) := by
  have hZ := hd.source
  have hZ' := hd'.source
  have hZ'' := hd.target
  have outputs : Line.Small (fun x : Σ a, P a ⊕ Fin (i a + j a) => Λ x.1) (fun x => Sum.elim (Z'' x.1) (fun _ => Ψ x.1) x.2)
      fun x => x.2.elim (fun _ => z x.1) fun _ => k x.1 :=
    ⟨.of_cover (fun x : Σ a, P a => ⟨x.1, .inl x.2⟩) (fun x : Σ a, Fin (i a + j a) => ⟨x.1, .inr x.2⟩) hZ''.soft
      (hΨ.soft.use Sigma.fst) fun
        | ⟨a, .inl p⟩ => .inl ⟨⟨a, p⟩, rfl⟩
        | ⟨a, .inr p⟩ => .inr ⟨⟨a, p⟩, rfl⟩⟩
  simp only [Holes.merge]
  refine .trans (by size) (Extension.quadratic_small (κ := fun a => P a ⊕ Fin (i a + j a))
    (fun a => Sum.elim (fun _ => z a) fun _ => k a) field ?_ ?_ ?_ ?_ ?_ ?_ (by exact outputs) ?le ?total)
  case le => rintro a (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
  case total =>
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    size
  all_goals size

end AnyHardCode

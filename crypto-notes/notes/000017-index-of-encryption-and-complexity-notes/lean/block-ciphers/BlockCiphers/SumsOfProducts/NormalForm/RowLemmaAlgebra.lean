import Mathlib
import Foundations.Bits.Degree
import Foundations.Extra

/-! Each row is divided into cells, and its bit into parts. By the shift identity, the bit of a row equals a sum of
functions of its shifted masks, which are sums of parts, plus pieces that depend on the row only through few cells
and few hash values (`Rows.add_sum_piece`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

variable {Ω ι P Row Cell S Q V : Type}

/-- Monomial coefficients for a function of `(z, α)` whose degree in `α` is at most `r`. -/
theorem exists_coeff₂ [Fintype ι] [Fintype P] {r : ℕ} {G : (P → F2) → (ι → F2) → F2} (hG : ∀ z, DegLE (G z) r) :
    ∃ c : Finset ι → Finset P → F2, ∀ z α,
      G z α = ∑ I : {I : Finset ι // #I ≤ r}, ∑ T, c I T * monom T z * monom I.1 α := by
  choose b hb hGb using fun z => (hG z).exists_coeff
  choose c hc using fun I => exists_eq_sum_monom fun z => b z I
  refine ⟨c, fun z α => ?_⟩
  simp only [← sum_mul, ← hc]
  rw [hGb, ← sum_subtype (univ.filter fun I : Finset ι => #I ≤ r) (by simp) fun I => b z I * monom I α]
  refine (sum_filter_of_ne fun I _ hI => not_lt.1 fun h => hI ?_).symm
  rw [hb z I h, zero_mul]

/-- An assignment of values to at most `r` cells, and for some of the labels a hash function and a value. -/
abbrev RowView (ι P Cell Q V : Type) (r : ℕ) : Type :=
  (Σ I : {I : Finset ι // #I ≤ r}, I.1 → Cell) × Σ T : Finset P, T → Q × V

theorem card_rowView_le [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [Fintype Cell] [Fintype Q]
    [Fintype V] [Nonempty Cell] [Nonempty Q] [Nonempty V] (r : ℕ) :
    Fintype.card (RowView ι P Cell Q V r) ≤ 2 ^ Fintype.card ι * Fintype.card Cell ^ r *
      (2 ^ Fintype.card P * (Fintype.card Q * Fintype.card V) ^ Fintype.card P) := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_sigma]
  refine Nat.mul_le_mul ((sum_le_card_nsmul _ _ (Fintype.card Cell ^ r) fun I _ => ?_).trans ?_)
    ((sum_le_card_nsmul _ _ ((Fintype.card Q * Fintype.card V) ^ Fintype.card P) fun T _ => ?_).trans ?_)
  · rw [Fintype.card_fun, Fintype.card_coe]
    exact Nat.pow_le_pow_right Fintype.card_pos I.2
  · rw [← Fintype.card_finset]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  · rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod]
    exact Nat.pow_le_pow_right (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (card_le_univ T)
  · rw [card_univ, Fintype.card_finset, smul_eq_mul]

namespace Rows

section Defs

variable [DecidableEq Cell] [DecidableEq S] [DecidableEq V] [Fintype Q]
  (cell : Row → ι → Cell) (lab : Row → P → S) (H : Q → S → V) (part : Row → P → Q → Ω → F2)

/-- The agreement bits `α_i = [τ and τ₀ agree on cell i]`. -/
def agree (τ τ₀ : Row) (i : ι) : F2 := if cell τ i = cell τ₀ i then 1 else 0

/-- The mask `z_p(τ)`: the sum of the parts whose hash function collides on the labels of `τ` and `τ₀`. -/
def mask (τ τ₀ : Row) (p : P) : Ω → F2 := ∑ q with H q (lab τ p) = H q (lab τ₀ p), part τ₀ p q

/-- The shifted mask `ζ_p(τ)`: zero if `τ` and `τ₀` have the same label at `p`, otherwise the mask. -/
def shifted (τ τ₀ : Row) (p : P) : Ω → F2 := if lab τ p = lab τ₀ p then 0 else mask lab H part τ τ₀ p

/-- The coefficient that multiplies the indicator of the values `v`. -/
def piece [Fintype Row] {r : ℕ} (c : Finset ι → Finset P → F2) (v : RowView ι P Cell Q V r) : Ω → F2 :=
  ∑ τ₀ with (∀ i : v.1.1.1, v.1.2 i = cell τ₀ i) ∧ ∀ p : v.2.1, (v.2.2 p).2 = H (v.2.2 p).1 (lab τ₀ p),
    c v.1.1 v.2.1 • ∏ p : v.2.1, part τ₀ p (v.2.2 p).1

end Defs

variable [DecidableEq Cell] [DecidableEq S] [DecidableEq V] [Fintype Q]
  {cell : Row → ι → Cell} {lab : Row → P → S} {H : Q → S → V} {part : Row → P → Q → Ω → F2}
  {set : P → Finset ι} {σ : Row → Ω → F2} {G : (P → F2) → (ι → F2) → F2}

theorem monom_agree (τ τ₀ : Row) (I : Finset ι) :
    monom I (agree cell τ τ₀) = if ∀ i : I, cell τ i = cell τ₀ i then 1 else 0 := by
  rw [monom, ← prod_coe_sort]
  convert Fintype.prod_boole (p := fun i : I => cell τ i = cell τ₀ i) using 1
  rfl

theorem shifted_apply (hlab : ∀ τ τ₀ p, lab τ p = lab τ₀ p ↔ ∀ i : set p, cell τ i = cell τ₀ i)
    (hσ : ∀ τ₀ p, σ τ₀ = ∑ q, part τ₀ p q) (τ τ₀ : Row) (p : P) (x : Ω) :
    shifted lab H part τ τ₀ p x = mask lab H part τ τ₀ p x + σ τ₀ x * monom (set p) (agree cell τ τ₀) := by
  simp only [monom_agree, ← hlab, shifted]
  split_ifs with h
  · simp [mask, h, hσ τ₀ p, ZModModule.add_self]
  · simp

/-- The sum of the shift identity over all rows. -/
theorem sum_shift [Fintype Row] [Fintype ι] (hcell : Function.Injective cell)
    (hlab : ∀ τ τ₀ p, lab τ p = lab τ₀ p ↔ ∀ i : set p, cell τ i = cell τ₀ i)
    (hG : ∀ a α z, G (fun p => z p + a * monom (set p) α) α + G z α = a * ∏ i, α i)
    (hσ : ∀ τ₀ p, σ τ₀ = ∑ q, part τ₀ p q) (τ : Row) (x : Ω) :
    σ τ x + ∑ τ₀, G (fun p => mask lab H part τ τ₀ p x) (agree cell τ τ₀) =
      ∑ τ₀, G (fun p => shifted lab H part τ τ₀ p x) (agree cell τ τ₀) := by
  classical
  have h (τ₀ : Row) : G (fun p => shifted lab H part τ τ₀ p x) (agree cell τ τ₀) =
      (if τ = τ₀ then σ τ₀ x else 0) + G (fun p => mask lab H part τ τ₀ p x) (agree cell τ τ₀) := by
    have h₁ := hG (σ τ₀ x) (agree cell τ τ₀) fun p => mask lab H part τ τ₀ p x
    have h₂ : ∏ i, agree cell τ τ₀ i = if τ = τ₀ then 1 else 0 :=
      (monom_agree τ τ₀ univ).trans (if_congr (by simp [← hcell.eq_iff, funext_iff]) rfl rfl)
    rw [h₂, mul_boole] at h₁
    simp only [shifted_apply hlab hσ]
    rw [← h₁, add_add_cancel_right]
  simp [h, sum_add_distrib]

omit [DecidableEq S] in
/-- The row enters the sum over the masks only through few cells and few hash values. -/
theorem sum_mask [Fintype Row] [Fintype ι] [Fintype P] [DecidableEq P] {r : ℕ} {c : Finset ι → Finset P → F2}
    (hc : ∀ z α, G z α = ∑ I : {I : Finset ι // #I ≤ r}, ∑ T, c I T * monom T z * monom I.1 α) (τ : Row) (x : Ω) :
    ∑ τ₀, G (fun p => mask lab H part τ τ₀ p x) (agree cell τ τ₀) =
      ∑ I : {I : Finset ι // #I ≤ r}, ∑ T : Finset P, ∑ o : T → Q,
        piece cell lab H part c (⟨I, fun i => cell τ i⟩, ⟨T, fun p => (o p, H (o p) (lab τ p))⟩) x := by
  simp only [hc]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => sum_comm.trans (sum_congr rfl fun T _ => ?_)
  simp only [piece, Finset.sum_apply, sum_filter]
  refine (sum_congr rfl fun τ₀ _ => ?_).trans sum_comm
  have h : monom T (fun p => mask lab H part τ τ₀ p x) = ∑ o : T → Q,
      if ∀ p : T, H (o p) (lab τ p) = H (o p) (lab τ₀ p) then ∏ p : T, part τ₀ p (o p) x else 0 := by
    simp only [monom, mask, Finset.sum_apply, sum_filter]
    rw [← prod_coe_sort, Fintype.prod_sum]
    refine sum_congr rfl fun o _ => ?_
    convert Fintype.prod_ite_zero
  rw [h, monom_agree, mul_sum, sum_mul]
  refine sum_congr rfl fun o _ => ?_
  by_cases h₁ : ∀ i : I.1, cell τ i = cell τ₀ i <;>
    by_cases h₂ : ∀ p : T, H (o p) (lab τ p) = H (o p) (lab τ₀ p) <;>
    simp [-Subtype.forall, h₁, h₂, Finset.prod_apply]

/-- Adding the pieces that fit `τ` to the bit of row `τ` gives a sum of functions of the shifted masks. -/
theorem add_sum_piece [Fintype Row] [Fintype ι] [Fintype P] [DecidableEq P] (hcell : Function.Injective cell)
    (hlab : ∀ τ τ₀ p, lab τ p = lab τ₀ p ↔ ∀ i : set p, cell τ i = cell τ₀ i)
    (hG : ∀ a α z, G (fun p => z p + a * monom (set p) α) α + G z α = a * ∏ i, α i)
    {r : ℕ} {c : Finset ι → Finset P → F2}
    (hc : ∀ z α, G z α = ∑ I : {I : Finset ι // #I ≤ r}, ∑ T, c I T * monom T z * monom I.1 α)
    (hσ : ∀ τ₀ p, σ τ₀ = ∑ q, part τ₀ p q) (τ : Row) :
    σ τ + ∑ I : {I : Finset ι // #I ≤ r}, ∑ T : Finset P, ∑ o : T → Q,
        piece cell lab H part c (⟨I, fun i => cell τ i⟩, ⟨T, fun p => (o p, H (o p) (lab τ p))⟩) =
      ∑ τ₀, fun x => G (fun p => shifted lab H part τ τ₀ p x) (agree cell τ τ₀) := by
  ext x
  simp only [Pi.add_apply, Finset.sum_apply, ← sum_mask hc, sum_shift hcell hlab hG hσ]

end Rows

end Pke.NormalForm

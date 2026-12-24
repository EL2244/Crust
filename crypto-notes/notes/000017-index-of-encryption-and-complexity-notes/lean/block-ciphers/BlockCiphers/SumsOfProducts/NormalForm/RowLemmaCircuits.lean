import BlockCiphers.SumsOfProducts.NormalForm.ComputableCircuitsOnWindows
import BlockCiphers.SumsOfProducts.NormalForm.RowLemmaAlgebra

/-! A function of constantly many XORs of small circuits is again an XOR of small circuits (`UXC.comp`). If the
parts in the row lemma are such XORs, then so are its pieces (`uxc_piece`) and its sums of functions of shifted
masks (`uxc_sum_shifted`). All data are computable in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm Finset

universe u

variable {α : Type u} {e : α → Unif.Tree} {Ω Ans Row Cell S Q V : α → Type} {ι P : Type} [∀ a, Coded (Ω a)]
  [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] [Coded ι] [Fintype ι] [Coded P] [Fintype P] {D j : ℕ} {m s : α → ℕ}
  {ans : ∀ a, Ans a → Ω a → F2} {U : ∀ a, Submodule F2 (Ω a → F2)}

/-- Applying a computed function to constantly many XORs of `(j + 1)`-circuits. -/
theorem UXC.comp (hs : ∀ a, 1 ≤ s a) {Φ : α → (P → F2) → F2} (hΦ : PTime e Φ) {f : ∀ a, P → Ω a → F2}
    (h : UXC D (j + 1) (ext e fun _ => P) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => f p.1 p.2) :
    UXC D (j + 1) e (fun a => Fintype.card P * m a) (fun a => 2 ^ Fintype.card P * s a ^ Fintype.card P) ans U
      fun a x => Φ a fun p => f a p x := by
  choose c hc using fun Φ : (P → F2) → F2 => exists_eq_sum_monom Φ
  rw [← Fintype.card_finset]
  refine UXC.congr (UXC.sum_univ (f := fun a (T : Finset P) => c (Φ a) T • ∏ p : T, f a p) (.const _)
    (.smul (by ptime) (.prod_univ (by ptime) (fun _ => Fintype.card_subtype_le _) (fun _ => hs _) ?_)))
    fun a => funext fun x => ?_
  · exact h.pull (fun p : Σ p : Σ _, Finset P, p.2 => ⟨p.1.1, p.2.1⟩) (PTree.self.fst.fst.node PTree.self.snd)
  · rw [hc (Φ a)]
    simp [monom, Finset.sum_apply, Finset.prod_apply, prod_attach _ fun p => f a p x]

variable [∀ a, Coded (Row a)] [∀ a, Fintype (Row a)] [∀ a, Coded (Cell a)] [∀ a, DecidableEq (Cell a)]
  [∀ a, Coded (S a)] [∀ a, Finite (S a)] [∀ a, DecidableEq (S a)] [∀ a, Coded (Q a)] [∀ a, Fintype (Q a)]
  [∀ a, Coded (V a)] [∀ a, DecidableEq (V a)] {cell : ∀ a, Row a → ι → Cell a} {lab : ∀ a, Row a → P → S a}
  {H : ∀ a, Q a → S a → V a} {part : ∀ a, Row a → P → Q a → Ω a → F2}

omit [∀ a, DecidableEq (S a)] in
/-- Circuits for the pieces of the row lemma. -/
theorem uxc_piece (hcell : PTime e cell) (hlab : PTime e lab) (hH : PTime e H) (hs : ∀ a, 1 ≤ s a)
    (h : UXC D (j + 1) (ext e fun a => Row a × P × Q a) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1)
      (fun p => U p.1) fun p => part p.1 p.2.1 p.2.2.1 p.2.2.2)
    {r : ℕ} (c : Finset ι → Finset P → F2) {v : ∀ a, RowView ι P (Cell a) (Q a) (V a) r} (hv : PTime e v) :
    UXC D (j + 1) e (fun a => Fintype.card P * m a) (fun a => Fintype.card (Row a) * s a ^ Fintype.card P) ans U
      fun a => Rows.piece (cell a) (lab a) (H a) (part a) c (v a) := by
  have hRow := hcell.listed
  unfold Rows.piece
  have prod : UXC D (j + 1) (ext e Row) (fun p => Fintype.card P * m p.1) (fun p => s p.1 ^ Fintype.card P)
      (fun p => ans p.1) (fun p => U p.1) fun p => ∏ x : (v p.1).2.1, part p.1 p.2 x ((v p.1).2.2 x).1 :=
    .prod_univ (by ptime) (fun _ => Fintype.card_subtype_le _) (fun _ => hs _)
      (h.pull (fun p : Σ p : Σ a, Row a, (v p.1).2.1 => ⟨p.1.1, p.1.2, p.2.1, ((v p.1.1).2.2 p.2).1⟩)
        (PTree.self.fst.fst.node (show PTime _ _ by ptime)))
  exact (UXC.sum (by ptime) (.smul (by ptime) (prod.pull _ ptree_sub))).mono le_rfl
    (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (card_le_univ _)) fun _ => le_rfl

omit [Fintype ι] in
/-- Circuits for the shifted masks of two rows. -/
theorem uxc_shifted (hlab : PTime e lab) (hH : PTime e H) {τ τ₀ : ∀ a, Row a} {p : α → P} (hτ : PTime e τ)
    (hτ₀ : PTime e τ₀) (hp : PTime e p)
    (h : UXC D j (sub (ext e Q) fun x => lab x.1 (τ x.1) (p x.1) ≠ lab x.1 (τ₀ x.1) (p x.1) ∧
        H x.1 x.2 (lab x.1 (τ x.1) (p x.1)) = H x.1 x.2 (lab x.1 (τ₀ x.1) (p x.1)))
      (fun x => m x.1.1) (fun x => s x.1.1) (fun x => ans x.1.1) (fun x => U x.1.1)
      fun x => part x.1.1 (τ₀ x.1.1) (p x.1.1) x.1.2) :
    UXC D j e m (fun a => Fintype.card (Q a) * s a) ans U
      fun a => Rows.shifted (lab a) (H a) (part a) (τ a) (τ₀ a) (p a) := by
  have hQ := hH.listed
  unfold Rows.shifted Rows.mask
  refine UXC.dite (by ptime) .zero (UXC.mono (UXC.sum (s := fun a => s a.1) (by ptime) ?_) le_rfl
    (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (card_le_univ _)) fun _ => le_rfl)
  exact h.pull (fun x : {x : Σ a : {a // ¬lab a (τ a) (p a) = lab a (τ₀ a) (p a)}, Q a.1 // x.2 ∈ univ.filter _} =>
    ⟨⟨x.1.1.1, x.1.2⟩, x.1.1.2, (mem_filter.1 x.2).2⟩) PTree.self

/-- Circuits for the functions of the shifted masks of row `τ`, summed over all rows. -/
theorem uxc_sum_shifted [∀ a, Nonempty (Q a)] (hcell : PTime e cell) (hlab : PTime e lab) (hH : PTime e H)
    (hs : ∀ a, 1 ≤ s a) (G : (P → F2) → (ι → F2) → F2) {τ : ∀ a, Row a} (hτ : PTime e τ)
    (h : UXC D (j + 1) (sub (ext e fun a => Row a × P × Q a) fun x =>
        lab x.1 (τ x.1) x.2.2.1 ≠ lab x.1 x.2.1 x.2.2.1 ∧
          H x.1 x.2.2.2 (lab x.1 (τ x.1) x.2.2.1) = H x.1 x.2.2.2 (lab x.1 x.2.1 x.2.2.1))
      (fun x => m x.1.1) (fun x => s x.1.1) (fun x => ans x.1.1) (fun x => U x.1.1)
      fun x => part x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) :
    UXC D (j + 1) e (fun a => Fintype.card P * m a)
      (fun a => Fintype.card (Row a) * (2 ^ Fintype.card P * (Fintype.card (Q a) * s a) ^ Fintype.card P)) ans U
      fun a => ∑ τ₀, fun x => G (fun p => Rows.shifted (lab a) (H a) (part a) (τ a) τ₀ p x)
        (Rows.agree (cell a) (τ a) τ₀) := by
  refine UXC.sum_univ hcell.listed (UXC.comp (e := ext e Row)
    (Φ := fun p z => G z (Rows.agree (cell p.1) (τ p.1) p.2)) (fun _ => Nat.mul_pos Fintype.card_pos (hs _)) ?_ ?_)
  · unfold Rows.agree
    ptime
  refine uxc_shifted (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) ?_
  exact h.pull (fun x : {_x : Σ p : Σ _ : Σ a, Row a, P, Q p.1.1 // _} => ⟨⟨x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2⟩, x.2⟩)
    (PTree.self.fst.fst.fst.node (PTree.self.fst.fst.snd.node (PTree.self.fst.snd.node PTree.self.snd)))

end Pke.UNormalForm

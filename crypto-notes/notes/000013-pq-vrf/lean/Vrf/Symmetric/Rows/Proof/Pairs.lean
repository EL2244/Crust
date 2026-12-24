import Vrf.Vole.Gadget.Depths
import Vrf.Vole.Count.Statement.Tree
/-! # The tables behind residue masks, at the sets of the rows -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Vole Fintype

def pairs : List (ℕ × ℕ) := [(9, 112), (9, 114), (12, 118), (17, 121), (9, 115), (14, 120), (11, 114), (11, 115), (7, 109), (7, 110),
  (10, 114), (14, 117)]
theorem fits_pairs : ∀ s ∈ pairs, (∀ i, 7 ≤ Crt.depth s.1 s.2 i ∧ Crt.depth s.1 s.2 i ≤ 22) ∧
    ∑ i, Crt.depth s.1 s.2 i = s.2 ∧ s.1 ≤ 20 ∧ 100 ≤ s.2 ∧ s.2 ≤ 121 ∧ ∀ i, Crt.depth s.1 s.2 i - 1 < 22 := by decide +kernel
/-- What a gadget of the crate's kind has. -/
structure Even (Γ : Gadget) (τ b : ℕ) : Prop where
  (τ : Γ.τ = τ) (few : Γ.τ ≤ 20) (low : ∀ i, Γ.n i < 22) (lead : ∀ i, Γ.lead i) (exact : Γ.Exact) (field : Nat.card Γ.K = 2 ^ 128)
  (products : Nat.card Γ.E = 312) (depth : ∀ i, Γ.n i + 1 = Count.depth Γ.τ b i) (bits : Nat.card Γ.Pos = b) (range : 100 ≤ b ∧ b ≤ 121)
theorem even {τ b : ℕ} (h : (τ, b) ∈ pairs) {Γ} (e : Γ = Crt.even τ b) : Even Γ τ b := by
  obtain ⟨f, s, a, l, u, d⟩ := fits_pairs _ h
  have p (i) : Crt.depth τ b i - 1 + 1 = Crt.depth τ b i := Nat.sub_add_cancel (le_trans (by decide) (f i).1)
  have x := (Crt.exact_depths _ f (by dsimp only at *; omega) (by dsimp only at *; omega)).1
  exact e ▸ ⟨rfl, a, d, fun _ => trivial, x, Nat.card_eq_fintype_card.trans Math.Gf.card, Crt.card_products, p,
    by rw [Nat.card_eq_fintype_card, card_sigma]; simpa only [card_fin, p] using s, l, u⟩
end Vrf.Symmetric.Rows

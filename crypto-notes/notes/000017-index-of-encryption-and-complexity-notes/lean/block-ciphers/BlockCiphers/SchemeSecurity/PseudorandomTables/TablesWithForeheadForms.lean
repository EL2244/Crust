import ThreeXors.Background.Library
import ThreeXors.Background.Arithmetic.SubexponentialSize
import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.Pads.Splitting.ProductsOfComputedFactors

/-! The property `TableAt'` says that there are pseudorandom tables whose rows have forehead forms: for sufficiently
many disjoint windows, each row is a short sum of products with one factor blind to each window. The factors may
have circuits of any size. The property is monotone in the bound on the number of products. -/

open scoped Classical

noncomputable section
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.IndependentFactors

/-- Pseudorandom tables with forehead forms, in which the circuits of the factors have an arbitrary size `S`. -/
def TableAt' (δ : ℝ) (w : ℕ → ℕ) : Prop :=
  ∃ a : ℕ, ∀ᶠ n in atTop, ∃ lam S, ∃ T : V lam → V n × V n → F2, Pseudorandom (level δ n) (1 / level δ n) T ∧
    ∀ (al : V n) (Pl : Type) [Fintype Pl], Nat.clog 2 n ^ a ≤ Fintype.card Pl → ∀ Z : Pl → Finset (Fin n),
      Pairwise (Function.onFun Disjoint Z) → ∀ Λ, w n ≤ Λ →
        Forehead.HasForm (fun y x => T y (al, x)) Z (Fin Λ → F2) S

theorem TableAt'.mono {δ : ℝ} {w w' : ℕ → ℕ} (h : TableAt' δ w) (le : ∀ n, w n ≤ w' n) : TableAt' δ w' :=
  let ⟨a, h⟩ := h
  ⟨a, h.mono fun n ⟨lam, S, T, prf, form⟩ => ⟨lam, S, T, prf, fun al Pl _ hPl Z hZ Λ hΛ =>
    form al Pl hPl Z hZ Λ ((le n).trans hΛ)⟩⟩

end Pke.WeakPrfs

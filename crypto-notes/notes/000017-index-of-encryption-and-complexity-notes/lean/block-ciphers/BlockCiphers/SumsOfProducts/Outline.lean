import BlockCiphers.SchemeSecurity.PseudorandomTables.NoPropertyAgainstForms

/-! # Shallow functions are short sums of products

A formula of logarithmic depth on n variables consists of a constant number of layers of gates with t = n^(1/10)
arguments each. The first step writes such a function as a sum of 2^(t²) products of t factors, each of which depends on
the input through at most n/t^(1/e) fixed linear forms. The second step writes each of these products as a sum of
products in which every factor ignores one of polylogarithmically many groups of variables.

The proofs are in this folder, and they differ from the printed ones in several steps. Part (b) of the
normal form, which the second step does not use, is `Pke.OneTerm.oneTermStatement` in `NormalForm/OneTerm.lean`.

Here `InW f r B t` says that f is (r, B, t)-layered: it has r layers of B gates with t arguments each, joined by affine
functions. `HasProg f S` says that f has an algebraic branching program of size S. `HasForm f B I S` says that f is a
sum, indexed by I, of products with one factor for each group `B v` that does not depend on this group; S bounds the
circuits that compute the tables of the factors from the further input y. -/

open scoped Classical

namespace BlockCiphers.SumsOfProducts
open Pke Filter
open Pke.Keys.Forehead (HasForm)

/-- **Normal form for layered functions**, part (a); t is the paper's K. There are t linear maps `d.window j` with s
output bits each, where s ≤ |X| / t^(1/e), such that every layered function is a sum of 2^(t²) products whose j-th
factor reads x only through the j-th map. -/
theorem layered_normal_form (r A : ℕ) : ∃ e t₀ : ℕ, 0 < e ∧
    ∀ t ≥ t₀, ∀ (X : Type) [Fintype X], t ≤ Fintype.card X → Fintype.card X ≤ t ^ A →
      ∃ s : ℕ, s ^ e * t ≤ Fintype.card X ^ e ∧ ∃ d : NfData X t s,
        ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ t ^ A → ∀ f : (X → F2) × (Y → F2) → F2, InW f r (t ^ A) t →
          ∃ χ : (Fin (t ^ 2) → F2) → Fin t → (Fin s → F2) × (Y → F2) → F2, (∀ ν j, HasProg (χ ν j) (2 ^ t ^ 3)) ∧
            ∀ x y, f (x, y) = ∑ ν, ∏ j, χ ν j (d.window j x, y) :=
  Pke.NormalForm.nfStatement r A

/-- A layered function of n variables is a sum of 2^Λ products for (log n)^a groups, where Λ = n^(1 - 1/c). -/
theorem layered_functions_are_sums (r A : ℕ) : ∃ a c n₀ : ℕ, 0 < a ∧ 0 < c ∧
    ∀ n ≥ n₀, ∀ (X : Type) [Fintype X], Fintype.card X = n →
      ∀ (P : Type) [Fintype P], Nat.clog 2 n ^ a ≤ Fintype.card P →
        ∀ B : P → Finset X, Pairwise (Function.onFun Disjoint B) → ∀ Λ : ℕ, n ^ (c - 1) ≤ Λ ^ c →
          ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ n ^ A → ∀ f : (X → F2) × (Y → F2) → F2,
            InW f r (n ^ A) (Nat.nthRoot 10 n) → HasForm (fun y x => f (x, y)) B (Fin Λ → F2) (2 ^ (3 * n)) :=
  Pke.Keys.Forehead.foreheadStatement r A

/-- A function of logarithmic depth is layered, and so it is such a sum. -/
theorem shallow_functions_are_sums (d : ℕ) : ∃ p c N, ∀ μ ≥ N, ∃ Λ, Λ ^ (c + 1) ≤ μ ^ c ∧
    ∀ f : ThreeXors.Table μ, ThreeXors.IsFormula (d * μ.log2 + d) f → ThreeXors.IsShortSumOfProducts (μ.log2 ^ p) Λ f :=
  let ⟨p, c, N, form⟩ := Pke.WeakPrfs.formulas d
  ⟨p, c, N, fun μ large => ⟨ThreeXors.Split.root c μ, ThreeXors.Split.le_root.1 le_rfl, form μ large⟩⟩

end BlockCiphers.SumsOfProducts

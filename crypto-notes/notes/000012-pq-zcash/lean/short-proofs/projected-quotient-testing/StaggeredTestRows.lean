import StaggeredStatements
import Certificates.StaggeredTableRows
/-! The rows of the staggered test. `RowStaggered.Holds` states what a row claims. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Pr_mono IsGenerator)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {x : ι → B} {U : ι → W → B}

lemma NamesStaggered.weaken {𝒜 : Finset K} {d As r r₀ c' e' : ℕ} {a b c a' b' c'' : ℝ} (h : NamesStaggered d x U 𝒜 As r r₀ c' e' a b c)
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c'') : NamesStaggered d x U 𝒜 As r r₀ c' e' a' b' c'' := by
  refine le_trans (Pr_mono fun o => mt fun k v => le_trans (Pr_mono fun γ => mt fun k' g => ?_) ((k v).trans h2))
    (le_trans h h1)
  obtain ⟨φ, p, q⟩ := k' g
  exact ⟨φ, p, fun R' _ _ _ _ _ s t ψ v' => (q R' s t ψ v').trans h3⟩

/-- A certified row gives `NamesStaggered`, the conclusion of the staggered test, at its bits, with `ξ` uniform in all of `K`. -/
theorem row_staggered {ρ : RowStaggered} (h : ρ.Holds) (hQ : Fintype.card B = ρ.Q) (hn : Fintype.card ι ≤ ρ.n)
    (hK : finrank B K = ρ.e) : NamesStaggered ρ.d x U (univ : Finset K) ρ.A ρ.r (ρ.c' - 1) ρ.c' ρ.e'
      (2 ^ (-(ρ.b₁ / 10 : ℝ))) (2 ^ (-(ρ.b₂ / 10 : ℝ))) (2 ^ (-(ρ.b₃ / 10 : ℝ))) := by
  obtain ⟨⟨a1, a2, a3, a4, -, -, a7⟩, cls, hs, b1, b2, b3⟩ := h
  have g := gen_card (B := B) (K := K)
  have t := staggered_field x U (staggered_test_form (x := x) (U := U) (e' := ρ.e') (r₀ := ρ.c' - 1) (ρ₁ := ρ.ρ₁) (ε' := ρ.ε') (ε'' := ρ.ε'')
    hn a1 a2 (hK ▸ a3) ({ξ | IsGenerator B ξ} : Finset K) (fun ξ h => (mem_filter.1 h).2) a4 a7 hs
    (by unfold RowStaggered.ε'; positivity) (by unfold RowStaggered.ε''; positivity))
  rw [hQ, hK] at t g
  exact t.weaken (b1 _ g) b2 b3

/-- The three rows: `n, k - 1, lg Q, A, e, e', c', ρ - 1, ρ₁, ρ₂, I, U, lg 1/ε', lg 1/ε''`, bits in tenths. -/
theorem staggered_rows_hold : ∀ ρ ∈ ([
    ⟨2 ^ 23, 449, 23, 708, 348, 75, 5, 219, 33, 212, 91, 59, 115, 119, 1704, 1166, 1129⟩,
    ⟨2 ^ 23, 389, 24, 609, 289, 65, 5, 183, 27, 176, 84, 56, 118, 119, 1375, 1165, 1162⟩,
    ⟨2 ^ 24, 239, 24, 395, 221, 60, 5, 133, 33, 131, 46, 36, 118, 119, 2150, 1165, 1162⟩] : List RowStaggered), ρ.Holds := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨stag1_holds, stag2_holds, stag3_holds⟩

open StaggerCheckTables in
/-- Control: the checker refuses one tenth of a bit more in each error of the second row, and refuses 115 bits
for `ε₁` with `e` one lower. -/
theorem staggered_controls : [fin (StaggerCheckTables.top stag2 stag2_h stag2_t) 1376, fin (sa stag2 stag2_h) 1166,
    fin (sb stag2 stag2_h) 1163, fin (StaggerCheckTables.top { stag2 with e := 288 } stag2_h stag2_t) 1150] =
    [false, false, false, false] := by decide +kernel
end ProjQuotientTest

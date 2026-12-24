import PolyMultipliers.TableProtocols
/-! The reading map in closed form. -/
open Polynomial Finset
namespace PolyMultLevels
variable {B₀ B I : Type} [Field B₀] [Field B] [Algebra B₀ B] [Fintype I] {μ : ℕ} (σ : Split B₀ B I μ)

lemma Split.cmp_divmod {N : B₀[X]} (hN : N.Monic) (q : B[X]) {R : B[X]}
    (hR : R.degree < (aeval σ.sg N).degree) (u : I) :
    σ.cmp (R + aeval σ.sg N * q) u /ₘ N = σ.cmp q u ∧ σ.cmp (R + aeval σ.sg N * q) u %ₘ N = σ.cmp R u := by
  rw [degree_eq_natDegree (σ.aeval_ne hN.ne_zero), natDegree_aeval, σ.deg, mul_comm] at hR
  refine div_modByMonic_unique _ _ hN ⟨?_, degree_eq_natDegree hN.ne_zero ▸ σ.cmp_deg hR u⟩
  obtain ⟨l, hl⟩ := σ.cmp_eq u
  rw [hl, hl, hl, σ.lamOf_add, σ.lamOf_semi]

theorem reading_closed [FiniteDimensional B₀ B] (H : ℕ) (P : B[X]) {D : B[X]} (hD : D ≠ 0) (u : I) :
    ((σ.cmpRat (rat P / rat D) u).num /ₘ (σ.cmpRat (rat P / rat D) u).denom) %ₘ X ^ H =
      σ.cmp ((P / D) %ₘ σ.sg ^ H) u := by
  obtain ⟨N, D', hN, -, e⟩ := conorm (B₀ := B₀) σ.sg hD
  have h0 : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
  have h1 : σ.cmpRat (rat P / rat D) = fun u => rat (σ.cmp (P * D') u) / rat N := σ.asmRat_inj (by
    rw [σ.asmRat_cmpRat, σ.asmRat_div, σ.asm_cmp, ← e, rat, rat, rat, rat, map_mul, map_mul,
      mul_div_mul_right _ _ (rat_ne h0)])
  have h2 : P * D' = P % D * D' + aeval σ.sg N * (P / D) := by
    rw [← e]; linear_combination -D' * EuclideanDomain.mod_add_div P D
  have h3 := (σ.cmp_divmod (monic_X_pow H) (P / D /ₘ σ.sg ^ H) (R := (P / D) %ₘ σ.sg ^ H) (by
    rw [aeval_X_pow]; exact degree_modByMonic_lt _ (σ.monic.pow H)) u).2
  rw [aeval_X_pow, modByMonic_add_div] at h3
  rw [h1, polyPart_div _ hN, h2, (σ.cmp_divmod hN _ (by
    rw [← e, degree_mul, degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.2 h0) (degree_mod_lt P hD)) u).1, h3]
end PolyMultLevels

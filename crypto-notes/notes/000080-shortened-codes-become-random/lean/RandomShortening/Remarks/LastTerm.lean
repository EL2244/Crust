import RandomShortening.Statements
import RandomShortening.Fixed.Uniform

/-!
# The term `q⁻ᵏ⁻¹` is needed (end of Section 11)

With probability about `q⁻ᵏ⁻¹`, the last vector of a uniform pool lies in the span of the others, and so the dimension stays
above `k`. If there are more than `k` kept vectors, then with constant probability they see all of it.
-/

namespace RandomShortening

open Matrix Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V] {k₀ n m : ℕ}

/-- If the kept vectors and the pool span everything, then no codeword is lost by restricting. -/
theorem dim_minorOfSpan {J : Fin n → Fin k₀ → F} {U : Submodule F (Fin k₀ → F)} (spans : rowSpan F J ⊔ U = ⊤) :
    (minorOfSpan J U).dim = codim U := by
  have rank := finrank_map_add_finrank_inf_ker (Matrix.of J).mulVecLin U.perp
  rw [← perp_span_rows, ← perp_sup, sup_comm, show span F (Set.range (Matrix.of J).row) ⊔ U = ⊤ from spans, perp_top,
    ← minorOfSpan_eq] at rank
  simpa [finrank_perp, codim] using rank

theorem pr_unif_mem_subspace (U : Submodule F V) : (unif V).pr (· ∈ U) = 1 / (Nat.card F : ℝ) ^ codim U := by
  have := mass_unif' (0 : V ⧸ U)
  rw [← unif_map_onto U.mkQ_surjective, Law.mass_map, natCard_eq_pow_finrank (K := F), finrank_quotient_eq_codim] at this
  simpa using this

/-- With constant probability, `codim Y` uniform vectors are enough to complete `Y` to the whole space. -/
theorem quarter_le_pr_completes [Finite F] (Y : Submodule F V) (enough : codim Y ≤ m) :
    1 / 4 ≤ (randomSpan F (unif V) m).pr (Y ⊔ · = ⊤) := by
  have := Fintype.ofFinite F
  have often := (quarter_lt_independentFraction (q := Fintype.card F) (mod_cast Fintype.one_lt_card (α := F)) enough).le
  rw [← finrank_quotient_eq_codim, ← Fintype.card_fin m, ← pr_span_eq_top, unif_fun,
    ← unif_map_onto Y.mkQ_surjective] at often
  change _ ≤ (randomSpan F ((unif V).map Y.mkQ) m).pr (· = ⊤) at often
  simpa only [randomSpan_map, Law.pr_map, map_mkQ_eq_top] using often

/-- Fairly often the minor has dimension above `k`, which a random code never has. -/
theorem lastTermIsNeeded : LastTermIsNeeded := by
  classical
  intro F _ _ k₀ n k J independent hk
  have kept : n + codim (rowSpan F J) = k₀ := by
    simpa [finrank_span_eq_card independent] using finrank_add_codim (rowSpan F J)
  obtain ⟨m, size⟩ : ∃ m, k₀ - k = m + 1 := ⟨k₀ - k - 1, by omega⟩
  have never : (randomCode F n k).pr (k < ·.dim) = 0 :=
    (Law.pr_map ..).trans (Law.pr_eq_zero _ fun B => not_lt.2 (rank_le_width B))
  have apart := (close_statDist (((unif _).iid (Fin (k₀ - k))).map (minorOfRows J)) (randomCode F n k)).pr_le (k < ·.dim)
  refine le_trans ?_ (apart.trans_eq (by rw [never, zero_add]))
  -- If `J` and the first `m` vectors span everything, it is enough that the last one leaves codimension `k + 1`.
  have last (U) (hU : U ∈ (randomSpan F (unif (Fin k₀ → F)) m).support) (spans : rowSpan F J ⊔ U = ⊤) :
      1 / (Nat.card F : ℝ) ^ (k + 1) ≤ (unif _).pr fun x => k < (minorOfSpan J (U ⊔ span F {x})).dim := by
    have spans' (x) : rowSpan F J ⊔ (U ⊔ span F {x}) = ⊤ := by rw [← sup_assoc, spans, top_sup_eq]
    have small := finrank_le_of_mem_randomSpan hU
    have dim (U : Submodule F (Fin k₀ → F)) := (finrank_add_codim U).trans (finrank_fin_fun F)
    obtain ⟨U', le, rank⟩ := U.exists_ge_finrank_eq small (by rw [finrank_fin_fun]; omega)
    have left : codim U' = k + 1 := by have := dim U'; omega
    rw [← left, ← pr_unif_mem_subspace]
    refine Law.pr_mono _ fun x hx => ?_
    rw [dim_minorOfSpan (spans' x)]
    exact left.ge.trans (codim_anti (sup_le le ((span_singleton_le_iff_mem x U').2 hx)))
  calc 1 / (4 * (Nat.card F : ℝ) ^ (k + 1))
      ≤ (randomSpan F (unif _) m).pr (rowSpan F J ⊔ · = ⊤) * (1 / (Nat.card F : ℝ) ^ (k + 1)) := by
        rw [← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right (quarter_le_pr_completes _ (by omega)) (by positivity)
    _ ≤ (randomSpan F (unif _) (k₀ - k)).pr fun U => k < (minorOfSpan J U).dim := by
        rw [size, randomSpan_succ, Law.pr_bind, Law.pr_eq, ← Law.ex_mul_const]
        refine Law.ex_mono_support _ fun U hU => ?_
        split_ifs with spans
        · exact (one_mul _).trans_le (last U hU spans)
        · exact (zero_mul _).trans_le (Law.pr_nonneg ..)
    _ = _ := by simp only [randomSpan, Law.pr_map]; exact Law.pr_congr _ fun pool => by rw [minorOfRows_eq]

end RandomShortening

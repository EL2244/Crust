import PartitionRank.Taylor.InverseFunction

/-!
# Every zero gives a decomposition (Proposition 4.2)

Differentiate `G = ∑ g_i M_i + κ ∘ w`. The product rule turns the sum into a few products, and the derivative of `κ`
vanishes often because `w` sends every deformation of `p` to a zero of `κ`.
-/

noncomputable section

namespace PartitionRank

open Finset MvPolynomial Matrix

variable {ι σ μ K : Type} [DecidableEq ι] [Fintype ι] [Fintype σ] [Field K]
  {G : μ → MvPolynomial σ K} {p : σ → K} {s m : ℕ}

namespace Expansion

/-- The derivative of the expansion. -/
def splitting (E : Expansion ι G p s m) : Map.Splitting (derivative ι G p) where
  main := ∑ i, derivative ι (fun c => G (E.g i) * E.M i c) p
  rem := (derivative ι E.κ 0).compLinearMap fun _ => E.w.mulVecLin
  eq_add := by
    ext y c
    have linear (t) : ∑ a, E.w t a • motion y a = motion (fun i => E.w *ᵥ y i) t := by
      simp only [motion, mulVec, dotProduct, smul_sum, sum_smul, smul_smul]
      exact sum_comm
    simp [derivative_apply, partialDeriv, E.eq (fun a => algebraMap K _ (p a) + motion y a) (by simp) c, linear]

/-- Step 2: the main part is a short sum of products. -/
theorem prank_main_le [Nonempty ι] [Finite μ] (E : Expansion ι G p s m) (zero : ∀ c, eval p (G c) = 0) :
    Map.prank E.splitting.main ≤ (2 ^ Fintype.card ι - 1) * s :=
  (Map.prank_sum_le _ _).trans <|
    (sum_le_sum fun i _ => prank_derivative_mul_le (zero (E.g i)) (E.M i)).trans (by simp [mul_comm])

variable [Fintype K]

/-- Step 3: distinct deformations of `p` give distinct zeros of `κ`. -/
theorem card_deformations_le (E : Expansion ι G p s m) : Nat.card (deformations ι G p) ≤
    Nat.card {u : Fin m → Jet.maximalIdeal ι K // ∀ c, aeval (fun t => (u t : Jet ι K)) (E.κ c) = 0} := by
  refine Nat.card_le_card_of_injective (fun z => ⟨fun t => ⟨∑ a, E.w t a • (z.1 a - algebraMap K _ (p a)), ?_⟩, ?_⟩) ?_
  · simp [map_sum, z.2.1]
  · exact fun c => by simpa [z.2.2] using (E.eq z z.2.1 c).symm
  · exact fun z z' same =>
      Subtype.ext (E.injOn z.2 z'.2 (_root_.funext fun t => congrArg (fun u => (u.1 t).1) same))

/-- Step 4: so `κ` vanishes often, and hence so does the remainder. -/
theorem arank_rem_le [Nonempty ι] (E : Expansion ι G p s m) (zero : ∀ c, eval p (G c) = 0) :
    Map.arank E.splitting.rem ≤
      (2 ^ Fintype.card ι - 1) * m - Real.logb (Fintype.card K) (Nat.card (deformations ι G p)) := by
  have : Nonempty (deformations ι G p) := ⟨fun a => algebraMap K _ (p a), by simp, fun c => by
    simpa [aeval_eq_eval, zero c] using (comp_aeval_apply p (Algebra.ofId K (Jet ι K)) (G c)).symm⟩
  have some : (0 : ℝ) < Nat.card (deformations ι G p) := mod_cast Nat.card_pos
  have all : (0 : ℝ) < Nat.card (Fin m → Jet.maximalIdeal ι K) := mod_cast Nat.card_pos
  have often : (Nat.card (deformations ι G p) / Nat.card (Fin m → Jet.maximalIdeal ι K) : ℝ) ≤
      (unif _).pr (derivative ι E.κ 0 · = 0) := by
    refine le_trans ?_ (pr_zero_le_pr_derivative_zero E.κ)
    rw [pr_unif']
    exact div_le_div_of_nonneg_right (mod_cast E.card_deformations_le) all.le
  have dimension : (Module.finrank K (Jet.maximalIdeal ι K) : ℝ) = 2 ^ Fintype.card ι - 1 :=
    eq_sub_of_add_eq (mod_cast Jet.finrank_maximalIdeal ι K)
  have := Real.logb_le_logb_of_le (one_lt_card K) (div_pos some all) often
  rw [Real.logb_div some.ne' all.ne', logb_card K (Fin m → _), Module.finrank_pi_fintype] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, dimension] at this
  have restriction : Map.IsRestriction E.splitting.rem (derivative ι E.κ 0) := ⟨.id, fun _ => E.w.mulVecLin, rfl⟩
  refine restriction.arank_le.trans ?_
  rw [Map.arank]
  linarith

end Expansion

variable (ι) in
/-- **Proposition 4.2.** At any zero `p` of a polynomial map, the `d`-th derivative is a sum of `(2^d - 1) s` products,
where `s` is the rank of the Jacobian, and a remainder whose analytic rank is at most the defect. (In particular, the
defect is nonnegative.) -/
theorem taylor_decomposition [Nonempty ι] [DecidableEq σ] [Fintype μ] [Fintype K] (zero : ∀ c, eval p (G c) = 0) :
    ∃ D : Map.Splitting (derivative ι G p),
      Map.prank D.main ≤ (2 ^ Fintype.card ι - 1) * (jacobian G p).rank ∧ Map.arank D.rem ≤ defect ι G p := by
  obtain ⟨m, count, ⟨E⟩⟩ := exists_expansion ι G p
  exact ⟨E.splitting, E.prank_main_le zero, by simpa [defect, ← count] using E.arank_rem_le zero⟩

end PartitionRank

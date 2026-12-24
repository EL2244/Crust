import MinRankToLPN.Conventions.Mixing
import MinRankToLPN.Ending.Blocks
import MinRankToLPN.Ending.Errors

/-! # The last reduction, at one size -/

noncomputable section
namespace MinRankToLPN.Ending
open PlainMinRank Conditioning Submodule Module

variable {K R : Type} [Field K] [AddCommGroup R] [Module K R] [Finite R] {D q t : ℕ} [NeZero D]

/-- After flooding, a position has an error only if it was an outlier, was missed by the helpers, or is a helper. -/
theorem flood_hits (U Λ : Submodule K R) (x : Fin D → Fin q → R) {β : ℝ} (pos : 0 < β) (some : 0 < t)
    (room : finrank K U + t * q < finrank K R) (outliers : ((unif _).pr fun ω => ¬span K (Set.range (x ω)) ≤ Λ) ≤ β)
    (enough : finrank K Λ ≤ t * β) (few : t ≤ β * D) :
    Hits 2 ((blocks (fun _ => U) x).bind fun v => (unif (Fin t → Fin D)).bind fun h => flood K h v) fun μ =>
      ∃ (V : Fin D → Submodule K R) (x : Fin D → Fin q → R),
        μ = blocks V x ∧ MostlyEqual (fun ω => span K (Set.range (x ω)) ⊔ V ω) (4 * β) := by
  have mean : ((unif (Fin t → Fin D)).ex fun h => missed x Λ (U ⊔ helperSpan K h x)) ≤ β :=
    le_of_mul_le_mul_left (((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (few_missed x Λ U t)).trans enough)
      (Nat.cast_pos.2 some)
  rw [Law.bind_comm, ← one_mul (2 : ℝ)]
  refine Hits.markov zero_le_one (fun _ => Law.pr_nonneg _ _) pos mean fun h good =>
    .self ⟨_, x, blocks_flood U x h, U ⊔ helperSpan K h x, fun top => ?_, fun ω => le_sup_of_le_right (by split_ifs <;> simp), ?_⟩
  · have sum := finrank_add_le_finrank_add_finrank U (helperSpan K h x)
    have := finrank_helperSpan (K := K) h x
    rw [top, finrank_top] at sum
    omega
  have helpers : ((unif (Fin D)).pr fun ω => ∃ i, ω = h i) ≤ β :=
    (Law.pr_exists_le_card_mul_const _ fun i => (mass_unif (h i)).le).trans <| by
      rwa [Fintype.card_fin, Fintype.card_fin, mul_one_div, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos D))]
  have union := (Law.pr_or_le _ _ _).trans (add_le_add helpers ((Law.pr_or_le _ _ _).trans (add_le_add outliers good)))
  refine ((Law.pr_mono _ fun ω wrong => ?_).trans union).trans (by linarith)
  by_cases helper : ∃ i, h i = ω
  · exact .inl (helper.imp fun _ => Eq.symm)
  · simp only [helper, ite_false, ne_eq, sup_eq_right] at wrong
    tauto

/-- Cut each position into a block of `q + 2` equations, flood with `t` helpers, mix each block, and guess the rest. -/
theorem near_fieldLPN [Fintype K] {𝒟 : Tests} {ε δ π : ℝ} {m m' k₀ w n k D' : ℕ}
    (h : HasRandomEquations K D m (twice 𝒟) ε k₀ w (π / 16)) (pos : 0 < π) (high : π ≤ 1)
    (groups : (q + 2) * m' ≤ m) (some : 0 < t) (room : t * (q + 2) < m') (enough : ((q + 2) * w : ℕ) ≤ t * (π / 8))
    (few : t ≤ π / 8 * D) (length : (k₀ + 1) * m' ≤ n) (unknowns : n ≤ k) (equations : D' ≤ D) (hδ : 0 ≤ δ)
    (bound : 2 * 2 * ((n * (D + 1) : ℕ) * (3 * (ε + D / 2 ^ q))) ≤ δ ^ 2) :
    𝒟.Near (D / 2 ^ q + Real.exp (-(2 * D * (π / 2) ^ 2)) + δ) (fieldLPN K k D' π) (unif _) := by
  obtain ⟨R, _, _, _, ρ, dim, near, hits⟩ := exists_blocks h (by linarith) groups
  obtain ⟨κ, reductions, toLPN⟩ := exists_reductions (K := K) (R := R) (k := k) (by omega) equations pos.le high
  have flooding : IsReduction fun v : Fin D → Fin (q + 2) → R => (unif (Fin t → Fin D)).bind fun h => flood K h v :=
    ⟨.bind _ fun h => (flood_isReduction h).affine,
      by simp only [Law.bind_comm (unif (Fin D → Fin (q + 2) → R)), (flood_isReduction _).uniform, Law.bind_const]⟩
  have pair := mix_twice (K := K) (flooding.near near)
  have flooded := hits.comp zero_le_two fun _ ⟨U, Λ, x, eq, codim, small, outliers⟩ => eq ▸
    flood_hits (t := t) U Λ x (β := π / 8) (by linarith) some (by omega) (by linarith) ((Nat.cast_le.2 small).trans enough) few
  rw [Fintype.card_fin] at pair
  refine estimation pair reductions (flooded.mono ?_) (by norm_num) hδ (le_trans ?_ bound)
  · rintro _ ⟨V, x, rfl, mostly⟩
    obtain ⟨guess, close⟩ := toLPN _ (by rwa [show 4 * (π / 8) = π / 2 by ring] at mostly)
    have mixed := mix_cosets V x
    rw [Fintype.card_fin] at mixed
    exact ⟨guess, (Close.bind guess fun i => mixed.bind_left (κ i)).trans close⟩
  · have := pair.nonneg
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    gcongr
    omega

end MinRankToLPN.Ending

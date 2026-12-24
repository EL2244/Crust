import DualDistance.Expander
import LinearLength.Background.Parts
import LinearLength.Cited.Systems

/-!
# Blocks that are sparse on sets of linear size (Remark 4.4)

Proposition 6.4 of note 000037 on dual distance takes the place of our Proposition 3.3. Its hypergraphs are only shown to
exist, but they are `Ω(M)`-sparse. Its statement does not mention parts, so we divide the unknowns ourselves, and pay
for that by asking for multipliers that are fifteen times smaller around the unknowns.
-/

namespace LinearLength
open Finset Hypergraph

/-- For every `σ > 0`, there are `Ω(M)`-sparse hypergraphs with `15` parts, bounded degree and `(γ, σ)`-multipliers.
Their sizes have only polynomial gaps. -/
theorem exists_linearly_sparse_blocks {σ : ℝ} (pos : 0 < σ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (H : ℕ → Hypergraph 15)
      (T : ∀ m, LinearCode F (H m).Edge) (D : ℕ), ∃ δ > (0 : ℝ), ∃ γ > (0 : ℝ),
        Shared.PolyBounded (fun m => (H m).M) ∧ (∀ m, m ≤ (H m).M) ∧ (∀ m, Fintype.card (H m).Unknown ≤ (H m).M) ∧
        (∀ m, (H m).IsPartite) ∧ (∀ m, (H m).DegreeAtMost D) ∧ (∀ m, (H m).IsSparse (δ * (H m).M)) ∧
        ∀ m, (H m).HasMultipliers (T m) γ σ := by
  obtain ⟨ρ, ρ_pos, below_σ, below_one⟩ : ∃ ρ > (0 : ℝ), 15 * ρ ≤ σ ∧ 15 * ρ ≤ 1 :=
    ⟨min σ 1 / 15, by positivity, by linarith [min_le_left σ 1], by linarith [min_le_right σ 1]⟩
  obtain ⟨F, _, _, _, S, T, family, ⟨δ, δ_pos, expanding⟩, few, small, γ, γ_pos, large⟩ :=
    DualDistance.expanders_with_multipliers 15 13.995 ρ (by norm_num) (by norm_num) ρ_pos
  obtain ⟨C, linear⟩ := family.linear_size
  obtain ⟨D, stars⟩ := family.bounded_stars
  let H (m : ℕ) := ofSystem (family.arity m)
  have size (m : ℕ) : (H m).splitByPlace.M = (S m).M := M_ofSystem (family.arity m)
  have few_unknowns (m : ℕ) : (S m).N * 15 ≤ (S m).M := by
    have fraction := mul_le_mul_of_nonneg_right below_one (S m).M.cast_nonneg
    exact_mod_cast (by linarith [few m] : ((S m).N * 15 : ℝ) ≤ (S m).M)
  have sparse (m : ℕ) : (H m).Expands 13.995 (δ / (C + 1) * (S m).M) := by
    have many : ((S m).M : ℝ) ≤ (C + 1) * (S m).N := by
      exact_mod_cast (linear m).2.trans (Nat.mul_le_mul_right _ C.le_succ)
    refine (expands_ofSystem _ (expanding m)).mono le_rfl ?_
    calc δ / (C + 1) * (S m).M ≤ δ / (C + 1) * ((C + 1) * (S m).N) := by gcongr
      _ = δ * (S m).N := by field_simp
  have multipliers (m : ℕ) : (H m).HasMultipliers (T m) γ ρ :=
    ⟨fun U => dim_restricted (T m) U ▸ large m U, by
      simp only [H, edgesAt_ofSystem, M_ofSystem]
      simp only [dim_restricted]
      exact small m⟩
  refine ⟨F, _, ‹_›, ‹_›, fun m => (H m).splitByPlace, T, D, δ / (C + 1), by positivity, γ, γ_pos, ?_⟩
  simp only [size]
  exact ⟨family.polyBounded, family.grows, fun m => by simpa [H] using few_unknowns m,
    fun m => isPartite_splitByPlace _, fun m => (degreeAtMost_ofSystem _ (stars m)).splitByPlace,
    fun m => (sparse m).splitByPlace, fun m => (multipliers m).splitByPlace below_σ⟩

end LinearLength

import MinRankToLPN.Statements
import MinRankToLPN.Statements.Exact
import MinRankToLPN.OneSize
import MinRankToLPN.Binary
import PlainMinRank.Equivalences
import PlainMinRank.Search

/-!
# The theorems

Either hypothesis makes support learning hard in all shapes, by *Encryption from plain MinRank*. Our reduction, which is put together
in `Reduction.lean`, goes from there to LPN over every field of characteristic two.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Filter Shared

variable {𝒞 : Circuits} {level : Growth} {b k S D : ℕ} {π η ε : ℝ}

/-- One point gives the region, the region gives the primitives, and these give support learning in all shapes. Then our reduction
applies. -/
theorem MinRankIsHard.allFields (hard : MinRankIsHard 𝒞 level) (b : ℕ) (pos : 0 < π) (lt : π < 1) :
    level.holds (AllFieldsAreHard 𝒞 b π) :=
  have region : RegionIsHard 𝒞 level := hard.elim (fun ⟨x, y, few, h⟩ => one_point_gives_region 𝒞 level x y few h) id
  allFields_at_level region.primitives.all_shapes b pos lt

theorem AllFieldsAreHard.field (h : AllFieldsAreHard 𝒞 b π k S ε) (K : BinaryField) (hK : K.degree ≤ k ^ b) (hD : D ≤ k ^ b) :
    𝒞.LooksUniform (K.lpn k D π) S ε :=
  h K hK D hD _ (.prodCongr (.piCongrRight fun _ => .piCongrRight fun _ => K.bits.toAddEquiv) (.piCongrRight fun _ => K.bits.toAddEquiv))

theorem AllFieldsAreHard.binary (h : AllFieldsAreHard 𝒞 b (2 * η) k S ε) (pos : 0 < η) (lt : η < 1 / 2) (hk : 0 < k) (hD : D ≤ k ^ b) :
    𝒞.LooksUniform (lpn k D η).sample S ε := by
  rw [← fieldLPN_binary k D pos.le lt.le]
  exact h MinRankToLPN.binary (Nat.pow_pos hk) D hD ((Fin D → Fin k → F2) × (Fin D → F2)) (.refl _)

/-- **Theorem 1.1.** -/
theorem minRankImpliesLPN : MinRankImpliesLPN := fun 𝒞 level hard η pos lt D poly => by
  obtain ⟨b, hb⟩ := polyBounded_iff_eventually.1 poly
  refine Level.imp (hard.allFields (π := 2 * η) b (by linarith) (by linarith)) (monotonic_allFields _ _ _) ?_
  filter_upwards [hb, eventually_gt_atTop 0] with k hD hk S ε h using h.binary pos lt hk hD

/-- **Corollary 8.2.** -/
theorem minRankImpliesFieldLPN : MinRankImpliesFieldLPN := fun 𝒞 level hard K polyK π pos lt D poly => by
  obtain ⟨b, hb⟩ := polyBounded_iff_eventually.1 (polyK.add poly)
  refine Level.imp (hard.allFields b pos lt) (monotonic_allFields _ _ _) ?_
  filter_upwards [hb] with k le S ε h using h.field (K k) (by omega) (by omega)

/-- Theorem 1.1 with the library's form of the LPN assumption. -/
theorem MinRankIsHard.decisionLPN (hard : MinRankIsHard .classical .polynomial) (pos : 0 < η) (lt : η < 1 / 2) :
    DecisionLPN Polynomially fun _ => η := fun c => by
  filter_upwards [hard.allFields (π := 2 * η) c (by linarith) (by linarith) c, eventually_gt_atTop 0] with k h hk D hD
  exact (h.binary pos lt hk hD).congr rfl unif_prod_unif.symm

theorem anAttackOnLPNBreaksMinRank : AnAttackOnLPNBreaksMinRank := fun _ pos lt attack hard =>
  attack (MinRankIsHard.decisionLPN (.inl ⟨_, _, by norm_num [FewMatrices], hard⟩) pos lt)

theorem anAttackOnLPNFindsTheSecret : AnAttackOnLPNFindsTheSecret := fun _ pos lt attack x y few hard =>
  attack (MinRankIsHard.decisionLPN (.inl ⟨x, y, few, search_suffices _ x y hard⟩) pos lt)

/-- **Theorem 8.1.** Theorem 7.4 leads from the primitives to support learning, and loses only a power of `k`. -/
theorem primitivesImplyLPN : PrimitivesImplyLPN := fun 𝒞 κ b π pos lt => by
  obtain ⟨c, e, he, C, reduction⟩ := allFields_of_allShapes 𝒞 b pos lt
  obtain ⟨B, C₀, hB, designed⟩ := designed_to_uniform 𝒞 κ c e he
  obtain ⟨C', hC, hc, hroot⟩ : ∃ C', C ≤ C' ∧ C₀ + c ≤ C' ∧ 2 * (2 * B) ≤ C' := ⟨C + C₀ + c + 4 * B, by omega⟩
  refine ⟨B, C', hB, ?_⟩
  filter_upwards [reduction, designed, root_rare (C₀ + c) hB, eventually_gt_atTop 0]
    with k reduction designed root hk S hS rare primitives K hK D hD
  have rare {n} (le : n ≤ C') : Nat.log 2 S ^ n ≤ k := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 S) with zero | pos
    · exact ((Nat.pow_le_pow_left (show _ ≤ 1 by omega) n).trans (one_pow n).le).trans hk
    · exact (Nat.pow_le_pow_right pos le).trans rare
  have positive : 0 < k ^ (C₀ + c) * S ^ 4 := by positivity
  have size : k ^ (C₀ + c) * S ^ 4 ≤ k ^ C' * S ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk hc)
  have shapes := designed (k ^ c * S ^ 4) (1 / (k ^ (C₀ + c) * S ^ 4 : ℕ)) (by positivity)
    (le_of_eq_of_le (by simp [MinRankToLPN.root]) (one_div_natCast_le positive (root S (rare hroot)).2))
    (primitives.mono (le_of_eq_of_le (by ring) size) (one_div_natCast_le positive size))
  refine (reduction S hS (rare hC) (𝒞.monotonic_allShapesAreHard c e shapes le_rfl (le_of_eq ?_))).field K hK hD
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have : (0 : ℝ) < S := Nat.cast_pos.2 hS
  rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

end MinRankToLPN

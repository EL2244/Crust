import ThresholdCircuits.Polynomial.Transference.Induction

/-!
# Transference

Suppose that every short integer functional that vanishes on a set `𝒢` of integer vectors also vanishes on `w`. Then
every real multiple of `w` is close to the span of `𝒢`, modulo the integers. Applying this to the multiples `w / 2 ^ j`
gives a binary expansion of `w` whose digits are close to the span, which is the hypothesis of the theorem on crossings.

The paper follows Banaszczyk and loses a factor `m ^ (3/2)` in dimension `m`. Any polynomial will do, so the files in
`Transference/` give a proof from Minkowski's theorem that loses `4 m ^ 4`.
-/

noncomputable section

namespace ThresholdCircuits.Transference

open Finset Matrix

variable {ι : Type} [Fintype ι] {s δ B : ℝ}

/-- **Transference.** If the integer functionals of norm at most `s` that vanish on `L` all vanish on `w`, then `w` is
within about `4 m ^ 4 / s` of an integer vector plus a vector of `L`. -/
theorem transference (ν : Seminorm ℝ (ι → ℝ)) (L : Submodule ℝ (ι → ℝ)) (hs : 0 < s)
    (hδ : 4 * (Fintype.card ι : ℝ) ^ 4 < s * δ) {w : ι → ℝ}
    (h : ∀ F, toReal F ∈ dualBall ν s → (∀ u ∈ L, toReal F ⬝ᵥ u = 0) → toReal F ⬝ᵥ w = 0) :
    ∃ z, ∃ u ∈ L, ν (w - toReal z - u) < δ := by
  have e := Fintype.equivFin ι
  generalize Fintype.card ι = m at e hδ
  obtain ⟨c, c0, hc, hc'⟩ : ∃ c ≥ (0 : ℝ), 2 * m ^ 2 * c ≤ s ∧ 2 * m ^ 2 < c * δ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨s, hs.le, by simpa using hs.le, by simpa using hδ⟩
    · have m0 : (0 : ℝ) < 2 * m ^ 2 := by positivity
      exact ⟨s / (2 * m ^ 2), by positivity, (mul_div_cancel₀ s m0.ne').le,
        by rw [div_mul_eq_mul_div, lt_div_iff₀ m0]; linarith⟩
  lift c to NNReal using c0
  -- The distance from `L`, scaled by `c`.
  let μ := (c • modulo ν L).comp (.funLeft ℝ ℝ e)
  have value (x) : μ x = c * modulo ν L (x ∘ e) := rfl
  obtain ⟨z, close⟩ := transfers μ (w ∘ e.symm) fun F hF => by
    have bound (x) {u} (hu : u ∈ L) : |toReal F ∘ e ⬝ᵥ x| ≤ s * ν (x - u) := by
      grw [← dotProduct_comp_equiv_symm, hF _, value, ← mul_assoc, hc, modulo_le hu]
      simp [Function.comp_assoc]
    exact (dotProduct_comp_equiv_symm ..).trans <|
      h (F ∘ e) (fun x => by simpa using! bound x L.zero_mem) fun u hu => by simpa using! bound u hu
  refine ⟨z ∘ e, modulo_lt_iff.1 (lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hc') c.2)⟩
  rwa [value, show (w ∘ e.symm - toReal z) ∘ e = w - toReal (z ∘ e) by ext; simp] at close

/-- A set of integer vectors contains a basis of its span. -/
theorem exists_spanning_family (𝒢 : Set (ι → ℤ)) : ∃ D ≤ Fintype.card ι, ∃ G : Fin D → ι → ℤ,
    (∀ i, G i ∈ 𝒢) ∧ ∀ g ∈ 𝒢, toReal g ∈ Submodule.span ℝ (Set.range fun i => toReal (G i)) := by
  obtain ⟨b, sub, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (toReal '' 𝒢)
  choose G mem eq using sub
  refine ⟨_, (Submodule.finrank_le _).trans (by simp), G, mem, fun g hg => ?_⟩
  rw [funext eq, span]
  exact Submodule.subset_span ⟨g, hg, rfl⟩

/-- **The binary expansion.** Suppose that no integer functional of norm at most `s` separates `w` from `𝒢`. Then `w`
has a binary expansion whose digits `Z j` are close to small combinations `Y j` of a few members of `𝒢`. -/
theorem exists_binary_expansion (ν : Seminorm ℝ (ι → ℝ)) {𝒢 : Set (ι → ℤ)} {w : ι → ℤ} {j₀ : ℕ} (hs : 0 < s)
    (hδ : 4 * (Fintype.card ι : ℝ) ^ 4 < s * δ) (B0 : 0 ≤ B) (hB : ∀ g ∈ 𝒢, ν (toReal g) ≤ B) (hj₀ : 0 < j₀)
    (hw : ν (toReal w) ≤ 2 ^ j₀ * δ)
    (h : ∀ F : ι → ℤ, toReal F ∈ dualBall ν s → (∀ g ∈ 𝒢, F ⬝ᵥ g = 0) → F ⬝ᵥ w = 0) :
    ∃ D ≤ Fintype.card ι, ∃ (G : Fin D → ι → ℤ) (Z : Fin j₀ → ι → ℤ) (Y : Fin j₀ → ι → ℝ),
      (∀ i, G i ∈ 𝒢) ∧ ∑ j : Fin j₀, (2 : ℤ) ^ (j : ℕ) • Z j = w ∧
      ∀ j, Y j ∈ Submodule.span ℝ (Set.range fun i => toReal (G i)) ∧
        ν (Y j) ≤ 3 * (Fintype.card ι * B) ∧ ν (toReal (Z j) - Y j) ≤ 3 * δ := by
  obtain ⟨D, hD, G, mem, spans⟩ := exists_spanning_family 𝒢
  let L := Submodule.span ℝ (Set.range fun i => toReal (G i))
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_right (le_trans (by positivity) hδ.le) hs
  have dot (F g : ι → ℤ) : toReal F ⬝ᵥ toReal g = (F ⬝ᵥ g : ℤ) := by simp [dotProduct]
  -- Round `w / 2 ^ j` to an integer vector `z`, modulo a small vector `u` of `L`.
  have round (j : ℕ) : ∃ z u, (j = 0 → z = w) ∧ (j = j₀ → z = 0) ∧ u ∈ L ∧ ν u ≤ Fintype.card ι * B ∧
      ν (toReal z - u + -(2 ^ j : ℝ)⁻¹ • toReal w) ≤ δ := by
    have zero : ν 0 ≤ Fintype.card ι * B := by rw [map_zero]; positivity
    by_cases first : j = 0
    · exact ⟨w, 0, fun _ => rfl, by omega, L.zero_mem, zero, by simpa [first]⟩
    by_cases last : j = j₀
    · refine ⟨0, 0, by omega, fun _ => rfl, L.zero_mem, zero, ?_⟩
      simpa [last, map_smul_eq_mul, inv_mul_le_iff₀] using hw
    obtain ⟨z, u, hu, close⟩ := transference ν L hs hδ (w := -(2 ^ j : ℝ)⁻¹ • toReal w) fun F short zero => by
      rw [dotProduct_smul, dot, h F short fun g hg => by exact_mod_cast (dot F g).symm.trans (zero _ (spans g hg))]
      simp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
    refine ⟨-z - ∑ i, ⌊c i⌋ • G i, ∑ i, Int.fract (c i) • toReal (G i), (first · |>.elim), (last · |>.elim),
      (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨_, rfl⟩, ?_, (congrArg ν ?_).trans_le close.le⟩
    · calc _ ≤ ∑ i, ν (Int.fract (c i) • toReal (G i)) := le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
        _ ≤ ∑ _i : Fin D, B := sum_le_sum fun i _ => by
          grw [map_smul_eq_mul, Real.norm_eq_abs, Int.abs_fract, Int.fract_lt_one, one_mul, hB _ (mem i)]
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) B0
    · ext l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, toReal_apply, Finset.sum_apply, smul_eq_mul,
        Int.fract, sub_mul, sum_sub_distrib]
      push_cast; ring
  choose z u first last inL small close using round
  have digit {x y : ι → ℝ} {B : ℝ} (hx : ν x ≤ B) (hy : ν y ≤ B) : ν (x - (2 : ℝ) • y) ≤ 3 * B := by
    grw [map_sub_le_add, map_smul_eq_mul, Real.norm_two]
    linarith
  refine ⟨D, hD, G, fun j => z j - (2 : ℤ) • z (j + 1), fun j => u j - (2 : ℝ) • u (j + 1), mem, ?_, fun j =>
    ⟨L.sub_mem (inL _) (L.smul_mem _ (inL _)), digit (small _) (small _),
      (congrArg ν ?_).trans_le (digit (close j) (close (j + 1)))⟩⟩
  · simp only [smul_sub, smul_smul, ← pow_succ]
    rw [Fin.sum_univ_eq_sum_range fun j => (2 : ℤ) ^ j • z j - (2 : ℤ) ^ (j + 1) • z (j + 1),
      sum_range_sub' fun j => (2 : ℤ) ^ j • z j, first 0 rfl, last j₀ rfl]
    simp
  · ext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, toReal_apply, smul_eq_mul, pow_succ, mul_inv]
    push_cast; ring

end ThresholdCircuits.Transference

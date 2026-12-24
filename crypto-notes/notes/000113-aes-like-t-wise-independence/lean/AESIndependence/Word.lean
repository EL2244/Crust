import AESIndependence.Word.FewInputs
import AESIndependence.Word.Generation
import AESIndependence.Word.Slowest

/-!
# One word (Sections 10, 11.4 and 11.5)

What an S-box between two keys does to the `t` values of one word with `q` possible values.

* Any S-box does the work of all even permutations, up to a factor that its spectral gap determines.
* Inversion does the work of the scalings, up to a factor that is small for every `t`. Only what they fix is slow.
* On three inputs nothing is slow. With more inputs the cross-ratio is, and for `q ≥ 32` the worst factor is exactly
  `1 - 4 / q`.
-/

noncomputable section
namespace AESIndependence
open Equiv Word
open Subgroup (normalizer)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {S : Perm F}

/-! ## Any S-box -/

theorem mixes_of_spectralGap (hq : 4 ≤ Fintype.card F) (S : Perm F) (t : ℕ) :
    Mixes [S] t (alternatingGroup F) √(1 - spectralGap S) :=
  damps_of_spectralGap (translations_even hq) S (tuples F t)

/-! ## Inversion does the work of the scalings -/

private theorem sq_norm_keyed_le {t : ℕ} {f : TupleSpace F t}
    (h : (tuples (Option F) t).avg (line F).group (onLineTuples ((tuples F t).avg (translations F) f)) = 0) :
    ‖(tuples F t).keyed [inversion F] f‖ ^ 2 ≤ ((√(Fintype.card F : ℝ))⁻¹ + t / Fintype.card F) ^ 2 * ‖f‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_avg_inversion_le (OrthRep.fixed_avg _ _ f) h).trans
    (mul_le_mul_of_nonneg_left ((OrthRep.isProjection _ _).norm_le f) (by positivity))) 2

/-- **Lemma 10.1(b)**, the bound for few inputs. -/
theorem mixes_inversion_few (t : ℕ) :
    Mixes [inversion F] t (scalings F) ((√(Fintype.card F : ℝ))⁻¹ + t / Fintype.card F) :=
  Damps.of_kernel (OrthRep.isProjection _ _) (keyed_inversion_comm _) (OrthRep.norm_keyed_le _ _) fun f hf =>
    sq_norm_keyed_le (avg_moebius_of_scalings (by rw [← OrthRep.avg_comm _ scalings_normalize, hf, map_zero]))

/-- **Lemma 10.1(c)**, the bound for any number of inputs. The paper's `θ₀`, of the order `q ^ (-1 / 8)`, meets the
condition with equality. -/
theorem mixes_inversion_all (t : ℕ) {θ : ℝ}
    (h : 1 + √((Fintype.card F - 1) * (1 + √(Fintype.card F : ℝ))) ≤ θ ^ 2 * Fintype.card F) :
    Mixes [inversion F] t (scalings F) θ :=
  Damps.of_kernel (OrthRep.isProjection _ _) (keyed_inversion_comm _) (OrthRep.norm_keyed_le _ _) fun _ =>
    sq_norm_keyed_le_of_avg_eq_zero _ h

/-- With a lower bound `r` on `√q`, the condition on `θ` follows from a quadratic inequality. -/
private theorem condition {q r c : ℝ} (hr : 0 < r) (root : r ^ 2 ≤ q) (hq : 1 ≤ q) (hc : 1 ≤ c * q)
    (h : (q - 1) * (1 + q / r) ≤ (c * q - 1) ^ 2) : 1 + √((q - 1) * (1 + √q)) ≤ c * q := by
  have : √q ≤ q / r := (le_div_iff₀ hr).2 <|
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le root) (Real.sqrt_nonneg q)).trans_eq
      (Real.mul_self_sqrt (by linarith))
  rw [← le_sub_iff_add_le', Real.sqrt_le_iff]
  exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hq)]⟩

/-- For bytes and all larger words, `θ = 0.511` will do. -/
theorem mixes_inversion_byte (hq : 256 ≤ Fintype.card F) (t : ℕ) : Mixes [inversion F] t (scalings F) 0.511 :=
  have hq : (256 : ℝ) ≤ Fintype.card F := mod_cast hq
  mixes_inversion_all t (condition (r := 16) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg ((Fintype.card F : ℝ) - 256)]))

/-- For words of ten or more bits, `θ = 0.425` will do. -/
theorem mixes_inversion_ten_bits (hq : 1024 ≤ Fintype.card F) (t : ℕ) : Mixes [inversion F] t (scalings F) 0.425 :=
  have hq : (1024 : ℝ) ≤ Fintype.card F := mod_cast hq
  mixes_inversion_all t (condition (r := 32) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg ((Fintype.card F : ℝ) - 1024)]))

/-- For words of 28 or more bits, `θ = 0.1` will do. -/
theorem mixes_inversion_large (hq : 2 ^ 28 ≤ Fintype.card F) (t : ℕ) : Mixes [inversion F] t (scalings F) 0.1 :=
  have hq : (2 ^ 28 : ℝ) ≤ Fintype.card F := mod_cast hq
  mixes_inversion_all t (condition (r := 2 ^ 14) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg ((Fintype.card F : ℝ) - 2 ^ 28)]))

/-- **Section 11.5.** On three inputs, inversion does the work of all even permutations. -/
theorem mixes_inversion_three :
    Mixes [inversion F] 3 (alternatingGroup F) ((√(Fintype.card F : ℝ))⁻¹ + 3 / Fintype.card F) :=
  .of_kernel_alternating fun f hf => mod_cast sq_norm_keyed_le (avg_moebius_of_three le_rfl (U := alternatingGroup F)
    (by rw [OrthRep.avg_comm _ fun g _ => normalizes_alternating g, hf, map_zero]))

/-! ## The spectral gap of inversion -/

omit [Fintype F] [DecidableEq F] [CharP F 2] in
private theorem exists_affine (hS : IsEquivalentToInversion S) :
    ∃ L ∈ normalizer (translations F), ∃ L' ∈ normalizer (translations F), S = L * inversion F * L' := by
  obtain ⟨A, B, c, d, h⟩ := hS
  have key (u : F) := Subgroup.le_normalizer (addKey_mem u)
  exact ⟨_, mul_mem (key c) (linear_normalizes A), _, mul_mem (key d) (linear_normalizes B), Equiv.ext h⟩

/-- **Proposition 11.5(c)**, the lower bound on the gap. -/
theorem le_spectralGap_inversion (hq : 8 ≤ Fintype.card F) (hS : IsEquivalentToInversion S) {θ : ℝ}
    (slow : (1 - 4 / Fintype.card F) ^ 2 ≤ θ ^ 2)
    (fast : 1 + √((Fintype.card F - 1) * (1 + √(Fintype.card F : ℝ))) ≤ θ ^ 2 * Fintype.card F) :
    1 - θ ^ 2 ≤ spectralGap S := by
  obtain ⟨L, hL, L', hL', rfl⟩ := exists_affine hS
  refine (le_spectralGap_iff (translations_even (by omega))).2 (.affine (fun f => ?_) hL hL')
  linarith [Damps.of_kernel (OrthRep.isProjection _ _) (OrthRep.avg_alternating_keyed _ _) (OrthRep.norm_keyed_le _ _)
    (fun _ => sq_norm_keyed_inversion_le hq slow fast) f]

/-- **Proposition 11.5(c).** From 32 values on, the slowest bias is the cross-ratio. -/
theorem spectralGap_inversion (hq : 32 ≤ Fintype.card F) (hS : IsEquivalentToInversion S) :
    spectralGap S = 1 - (1 - 4 / Fintype.card F) ^ 2 := by
  have q : (32 : ℝ) ≤ Fintype.card F := mod_cast hq
  have small : (4 / Fintype.card F : ℝ) ≤ 1 / 8 := (div_le_iff₀ cast_card_pos).2 (by linarith)
  have positive : (0 : ℝ) < 4 / Fintype.card F := div_pos (by norm_num) cast_card_pos
  refine le_antisymm ?_ (le_spectralGap_inversion (by omega) hS le_rfl <|
    (condition (r := 5) (c := 3 / 4) (by norm_num) (by linarith) (by linarith) (by linarith) (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) cast_card_pos.le))
  obtain ⟨L, hL, L', hL', e⟩ := exists_affine hS
  obtain ⟨f, f0, eigen⟩ := exists_slow_function hq
  have even := translations_even (F := F) (by omega)
  have bias : ‖(onValues F).avg (alternatingGroup F) f‖ ^ 2 = 0 := by
    have := congrArg (‖(onValues F).avg (alternatingGroup F) ·‖ ^ 2) eigen
    simp only [OrthRep.keyed_single, OrthRep.avg_avg_of_ge _ even, OrthRep.avg_map_comm _ (normalizes_alternating _),
      OrthRep.norm_map, map_smul, sq_norm_smul] at this
    exact eq_zero_of_mul_eq_self_left (ne_of_lt (by nlinarith)) this.symm
  have gap := (hasGap_spectralGap even S).affine (inv_mem hL) (inv_mem hL') f
  rw [show L⁻¹ * S * L'⁻¹ = inversion F by simp [e, mul_assoc], eigen, sq_norm_smul, bias] at gap
  exact le_of_mul_le_mul_right (by linarith) (pow_pos (norm_pos_iff.2 f0) 2)

/-- **Proposition 11.5(c)** for words of three to five bits. -/
theorem spectralGap_inversion_small (hq : 8 ≤ Fintype.card F) (hq' : Fintype.card F ≤ 32)
    (hS : IsEquivalentToInversion S) : 1 - 0.9 ^ 2 ≤ spectralGap S := by
  have q : (8 : ℝ) ≤ Fintype.card F := mod_cast hq
  have q' : (Fintype.card F : ℝ) ≤ 32 := mod_cast hq'
  have : (4 / Fintype.card F : ℝ) ≤ 1 := (div_le_iff₀ cast_card_pos).2 (by linarith)
  have : 1 / 8 ≤ (4 / Fintype.card F : ℝ) := (le_div_iff₀ cast_card_pos).2 (by linarith)
  exact le_spectralGap_inversion hq hS (by nlinarith)
    (condition (r := 14 / 5) (by norm_num) (by linarith) (by linarith) (by linarith) (by nlinarith))

/-- In all cases the gap is at least `1 / q`. -/
theorem spectralGap_inversion_ge (hq : 8 ≤ Fintype.card F) (hS : IsEquivalentToInversion S) :
    1 / Fintype.card F ≤ spectralGap S := by
  have small : (1 / Fintype.card F : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (mod_cast hq)
  obtain large | large := le_total 32 (Fintype.card F)
  · rw [spectralGap_inversion large hS, div_eq_mul_one_div 4]
    nlinarith [one_div_pos.2 (cast_card_pos (F := F))]
  · linarith [spectralGap_inversion_small hq large hS]

/-- Inversion satisfies (Generation), on words of three or more bits. -/
theorem generation_of_inversion (hq : 8 ≤ Fintype.card F) (hS : IsEquivalentToInversion S) : Generation S :=
  generation_of_spectralGap_pos (translations_even (by omega))
    ((one_div_pos.2 cast_card_pos).trans_le (spectralGap_inversion_ge hq hS))

end AESIndependence

import ConcreteGap.Extraction.Hash.Condenser
import ConcreteGap.Extraction.Hash.Fold

/-!
# The hash function extracts

The condenser keeps the entropy of its input in `f m` bits. Folding then makes the output uniform, provided that this
entropy is a little more than `f m - v`.

The paper averages over a level by an integral. Here the level is halved sixty times, which gives 120 in place of 84.
-/

namespace ConcreteGap.Hash
open Complexity Finset

variable (H : Hash)

/-- The paper's `T`, the entropy needed for `ℓ` bits of output with the tolerance `ι = 2⁻ᵃ`. -/
def threshold (ℓ a : ℕ) : ℕ := H.f * H.F.degree - H.V.degree + (2 * ((ℓ - 1) / H.V.degree) + 1).log2 + a - 2

/-- The error of the hash function on a source with enough entropy. -/
def error (T : ℕ) : ℚ := H.smallLoss + 120 * 2 ^ T * H.crowding + 1 / 2 ^ 60

/-- The hash function reads `H.seedLength` bits of the seed and `d` field elements of the input. -/
theorem apply_congr {d : ℕ} {seed seed' Y Y' : ℕ → F2} (seeds : ∀ i < H.seedLength, seed i = seed' i)
    (inputs : ∀ i < d * H.F.degree, Y i = Y' i) : H.apply d seed Y = H.apply d seed' Y' := by
  have condensed : H.condenseBits d seed Y = H.condenseBits d seed' Y' := by
    funext i
    rw [condenseBits, condenseBits, H.F.ofBits_inj.2 fun i hi => seeds i (Nat.lt_add_right _ hi), condense, condense]
    congr 1
    refine sum_congr rfl fun h hh => ?_
    have : (h + 1) * H.F.degree ≤ d * H.F.degree := Nat.mul_le_mul_right _ (mem_range.1 hh)
    congr 1
    exact H.F.ofBits_inj.2 fun k hk => inputs _ (by linarith)
  funext i
  rw [apply, apply, condensed, fold, fold,
    (H.V.ofBits_inj (x := skip H.F.degree seed) (y := skip H.F.degree seed')).2 fun i hi => seeds _ (Nat.add_lt_add_left hi _)]

variable {H} {d ℓ : ℕ}

/-- A uniform seed is a pair of uniform field elements. -/
theorem ex_seed (room : H.V.degree + ℓ ≤ H.f * H.F.degree) (φ : ((Fin (d * H.F.degree) → F2) → Fin ℓ → F2) → ℝ) :
    (unif (Fin H.seedLength → F2)).ex (fun seed => φ fun Y i => H.apply d (pad seed) (pad Y) i) =
      (unif H.F.Residue).ex fun ξ => (unif H.V.Residue).ex fun ζ => φ fun Y => H.folder ℓ ζ (H.condenser d ξ Y) := by
  have split : Function.Bijective fun seed : Fin H.seedLength → F2 =>
      (H.F.ofBits (pad seed), H.V.ofBits (skip H.F.degree (pad seed))) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y same => funext fun i => ?_, ?_⟩
    · rw [← pad_val x, ← pad_val y]
      rcases lt_or_ge (i : ℕ) H.F.degree with low | high
      · exact H.F.ofBits_inj.1 (congrArg Prod.fst same) i low
      · have lt : (i : ℕ) < H.F.degree + H.V.degree := i.2
        have := H.V.ofBits_inj.1 (congrArg Prod.snd same) (i - H.F.degree) (by omega)
        rwa [skip, skip, Nat.add_sub_cancel' high] at this
    · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_prod, H.F.card_residue, H.V.card_residue,
        seedLength, pow_add]
  rw [← ex_unif_pair fun c : H.F.Residue × H.V.Residue => φ fun Y => H.folder ℓ c.2 (H.condenser d c.1 Y),
    ← ex_unif_comp (law_bijective split)]
  refine Law.ex_congr _ fun seed => congrArg φ (funext fun Y => funext fun i => ?_)
  have condensed {j : ℕ} (hj : j < H.f * H.F.degree) :
      pad (H.condenser d (H.F.ofBits (pad seed)) Y) j = H.condenseBits d (pad seed) (pad Y) j := by
    rw [pad_of_lt _ hj, condenser, condenseBits, Modulus.ofBits_toBits, condenseBits]
  rw [folder, fold, Modulus.ofBits_toBits, condensed (by omega), H.V.ofBits_inj.2 fun j hj => condensed (j := j) (by omega)]
  rfl

theorem threshold_suffices (room : H.V.degree + ℓ ≤ H.f * H.F.degree) (a : ℕ) :
    (((ℓ - 1) / H.V.degree + 1 : ℕ) * 2 ^ (H.f * H.F.degree) * (1 / 2 ^ (H.threshold ℓ a + 1)) : ℝ) ≤
      2 * (1 / 2 ^ a) * 2 ^ H.V.degree := by
  have pieces : (ℓ - 1) / H.V.degree + 1 ≤ 2 ^ (2 * ((ℓ - 1) / H.V.degree) + 1).log2 := by
    have := Nat.lt_log2_self (n := 2 * ((ℓ - 1) / H.V.degree) + 1)
    omega
  have enough : ((ℓ - 1) / H.V.degree + 1) * (2 ^ (H.f * H.F.degree) * 2 ^ a) ≤
      2 * 2 ^ H.V.degree * 2 ^ (H.threshold ℓ a + 1) := by
    refine (Nat.mul_le_mul_right _ pieces).trans ?_
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by unfold threshold; omega)
  rw [mul_one_div, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact_mod_cast enough

/-- **The hash function extracts.** Its output is nearly uniform, except for the part of the input that lacks entropy. -/
theorem ex_excess_apply (fieldF : H.F.IsField) (fieldV : H.V.IsField) (fits : H.Fits d ℓ) (a : ℕ)
    (μ : Law (Fin (d * H.F.degree) → F2)) :
    (unif (Fin H.seedLength → F2)).ex (fun seed =>
      excess (μ.map fun Y (i : Fin ℓ) => H.apply d (pad seed) (pad Y) i) ((1 + 1 / 2 ^ a) / 2 ^ ℓ)) ≤
        127 / 128 * excess μ (1 / 2 ^ (H.threshold ℓ a + 8)) + 1 / 128 * excess μ (1 / 2 ^ (H.threshold ℓ a + 61)) +
          H.error (H.threshold ℓ a) := by
  have room := fits.2.2.1
  have f0 : 0 < H.f := Nat.pos_of_ne_zero fun zero => by have := fieldV.degree_pos; rw [zero] at room; omega
  have folded (ξ) := ex_excess_folder fieldV room (μ.map (H.condenser d ξ)) (by positivity) (by positivity)
    (threshold_suffices room a) 60
  generalize H.threshold ℓ a = T at folded ⊢
  rw [ex_seed room fun h => excess (μ.map h) _]
  refine (Law.ex_mono _ folded).trans ?_
  have level (k : ℕ) (hk : k ∈ range 60) :
      (unif H.F.Residue).ex (fun ξ => excess (μ.map (H.condenser d ξ)) (1 / 2 ^ (T + 1) / 2 ^ (k + 1))) / 2 ^ (k + 1) ≤
        (if k < 7 then 1 / 2 ^ (k + 1) else 0) * excess μ (1 / 2 ^ (T + 8)) +
          (if k < 7 then 0 else 1 / 2 ^ (k + 1)) * excess μ (1 / 2 ^ (T + 61)) + 1 / 2 ^ (k + 1) * H.smallLoss +
            2 * 2 ^ T * H.crowding := by
    have lower {n : ℕ} (hn : k + 2 ≤ n) : (1 / 2 ^ (T + n) : ℝ) ≤ 1 / 2 ^ (T + 1) / 2 ^ (k + 1) := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    have bound {n : ℕ} (hn : k + 2 ≤ n) := div_le_div_of_nonneg_right
      ((ex_excess_condenser fieldF fits f0 μ (by positivity)).trans
        (add_le_add (add_le_add (excess_anti μ (lower hn)) le_rfl) le_rfl)) (show (0 : ℝ) ≤ 2 ^ (k + 1) by positivity)
    have := mem_range.1 hk
    split_ifs
    · exact (bound (n := 8) (by omega)).trans_eq (by generalize excess μ (1 / 2 ^ (T + 8)) = e; field_simp; ring)
    · exact (bound (n := 61) (by omega)).trans_eq (by generalize excess μ (1 / 2 ^ (T + 61)) = e; field_simp; ring)
  have first : ∑ k ∈ range 60, (if k < 7 then 1 / 2 ^ (k + 1) else 0 : ℝ) = 127 / 128 := by norm_num [sum_range_succ]
  have rest : ∑ k ∈ range 60, (if k < 7 then 0 else 1 / 2 ^ (k + 1) : ℝ) ≤ 1 / 128 := by norm_num [sum_range_succ]
  have all : ∑ k ∈ range 60, (1 / 2 ^ (k + 1) : ℝ) ≤ 1 := by norm_num [sum_range_succ]
  have total := sum_le_sum level
  simp only [sum_add_distrib, ← sum_mul, first, sum_const, card_range, nsmul_eq_mul] at total
  simp only [Law.ex_add, Law.ex_sum, Law.ex_div_const, Law.ex_const, error]
  push_cast at total ⊢
  linarith [mul_le_mul_of_nonneg_right rest (excess_nonneg μ (1 / 2 ^ (T + 61))),
    mul_le_mul_of_nonneg_right all (show (0 : ℝ) ≤ H.smallLoss by unfold smallLoss; positivity)]

end ConcreteGap.Hash

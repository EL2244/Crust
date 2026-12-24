import SearchToDecision.LargeNorm.Moments
import SearchToDecision.LargeNorm.Unrepeated
import SearchToDecision.Counting.Noticeable
import SearchToDecision.Analysis.NoiseSpectrum

/-!
# Counting when the norm is large (Section 11.5)

This is the count of Step 3, with much less decay to rely on. Let `T u` have the variance `μ`, and suppose only that `p` steps
reduce the standard deviation of every invariant by the factor `μ`, a constant number of times over. That is enough for the
moments of equal and of far indices. For the lists with an unrepeated column we use the cancellation over the columns, and a
chain of cutoffs. The result is a family of nearly independent terms, whose count is a common invariant.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Unless there is a weak solver, no smoothed invariant has a variance `μ` that is large compared with the rate at which all
invariants decay. -/
theorem no_large_norm (hq : 4 ≤ card F) {p : ℕ} (hp : 0 < p) : ∃ J K H₀ : ℕ, ∀ H ≥ H₀, ∀ᶠ X in hard F A,
    ∀ (u : X.Mat → ℝ) (B : Finset X.Col) (μ : ℝ), X.Invariant u B (X.s + 1) → B.card = H → 𝔼 Y, u Y = 0 → Var (T 1 u) = μ →
      1 / X.N ≤ (μ ^ 2) ^ J → ¬∀ j ≤ J, ∀ (y : X.Mat → ℝ) (C : Finset X.Col),
        X.Invariant y C (K * X.s) → C.card ≤ H → Var (T (p * j) y) ≤ (μ ^ 2) ^ j := by
  -- The constants: `e` columns in an index, `len` cutoffs that each remove a fraction `δ² / 2` of the codes, and the power `2β`.
  obtain ⟨α, hα⟩ := exists_unit_ne_one (F := F) (by omega)
  obtain ⟨e, he⟩ : ∃ e, e = 20 * p + 4 + p * 4 := ⟨_, rfl⟩
  have : Nonempty (Fin e) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, c0, equal⟩ := equal_moment_ge F A (Fin e) hα
  obtain ⟨len, β, β0, negligible⟩ := unrepeated_negligible F A (Fin e) hq α (2 * card (Fin e) + 2 * 2)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * (len + 1) * δ = c := ⟨c / (4 * (len + 1)), by positivity, by field_simp⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * e + p * (2 * β + 2) := ⟨_, rfl⟩
  refine ⟨2 * β + 2, 50 + 8 * e, 8 * e, fun H hH => ?_⟩
  obtain ⟨b, negligible⟩ := negligible H (δ ^ 2 / 4) (by positivity)
  filter_upwards [no_nearly_independent_family F A (Fin e) (d := 3 * (p * 4)) (a := 2) (by rw [Fintype.card_fin]; omega)
      (2 * β * (m + (8 * e + (64 * len + e)))) H (b + 1) (C := (4 ^ (2 * β) + 1) / ((c / 2) ^ (2 * β)) ^ 2) (by positivity),
    negligible, of_large (equal H 1), of_large (far_moment_le F A (Fin e) H (d := p * 4) (by omega) α),
    of_large (large_fits F A (m + 8 * e + 64)), of_large (large_one_le_s F A),
    of_large (large_le_length F A (2 * β * (20 + 6 * len))), of_large (large_le_length F A (1 / (c / 2) ^ (2 * β)))]
    with X counting negligible equal far fits s1 long longer u B μ hu marks centered variance noticeable fragile
  obtain ⟨ζs, rfl, cutoffs, negligible⟩ := negligible u B hu marks.le
  obtain ⟨I, sub, idle⟩ := Finset.exists_subset_card_eq (hH.trans marks.ge)
  have N1 := X.one_le_length
  have e0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have : X.Fits (Fin e) := fits _ (by rw [Fintype.card_fin]; omega)
  have family := (hu.T 1).family (E := Fin e) α
  let f {n : ℕ} (π : Fin n → Index F (Fin e) X.Col) : X.Mat → ℝ := jointMoment (signedTerm α (T 1 u)) π
  -- The sizes of `μ`, and the decay of the square of `T u`.
  have μ0 : 0 ≤ μ := variance ▸ Law.variance_nonneg _ _
  have μ1 : μ ≤ 1 := variance ▸ variance_le_one _ (hu.T 1).abs_le
  have power {x : ℕ} (le : x ≤ 2 * (2 * β + 2)) : 1 / X.N ≤ μ ^ x :=
    noticeable.trans (pow_mul μ 2 _ ▸ pow_le_pow_of_le_one μ0 μ1 le)
  have visible : 1 / (X.N : ℝ) ^ 1 ≤ μ := by simpa only [pow_one] using power (x := 1) (by omega)
  have μpos : 0 < μ := lt_of_lt_of_le (by positivity) visible
  have mean_sq : 𝔼 Y, T 1 u Y ^ 2 = μ := by
    rw [← variance, Law.variance_eq, mean_T, centered, zero_pow two_ne_zero, sub_zero]
  have decays : Var (T (p * 4) fun Y => T 1 u Y ^ 2) ≤ μ ^ 8 := (fragile 4 (by omega) _ B
    ((((hu.T 1).mul (hu.T 1)).congr fun _ => sq _).mono (by push_cast; nlinarith only [s1, e0])) marks.le).trans_eq (by ring)
  refine counting (fun n π => smoothPower I m β (cutOff n (f π) ζs)) B ((c / 2 * μ) ^ (2 * β)) ?moments marks.le ?noticeable
    { first := fun π => ?first, second_nonneg := fun π => Law.ex_nonneg _ _ (smoothPower_nonneg _ _ _ _),
      equal := fun ν valid => ?equal, far := fun π valid far₁ far₂ => ?far,
      unrepeated := fun π valid unrepeated => (mean_smoothPower_le ..).trans (negligible π ⟨valid, unrepeated⟩) }
  case moments =>
    -- These are the moments of a family that a circuit can estimate, with polynomial overhead.
    have : X.Fits (Fin 64) := fits _ (by rw [Fintype.card_fin]; omega)
    have : X.Fits (Fin m) := fits _ (by rw [Fintype.card_fin]; omega)
    have : X.Fits I := fits _ (by rw [Fintype.card_coe]; omega)
    have terms : X.HasMoments (fun _ π => f π) B e _ := ⟨Fin e, inferInstance, _, Fintype.card_fin e, family, fun _ _ _ => rfl⟩
    have moments := (((terms.cutOff cutoffs).resample (unitRows_mul_matrix sub)).T m).pow (β := 2 * β) (by omega)
    rw [Fintype.card_coe, idle] at moments
    have grown : X.s ≤ X.N ^ b * X.s := le_mul_of_one_le_left (by linarith) (one_le_pow₀ N1)
    refine moments.mono <| calc
      _ ≤ (2 * β : ℕ) * ((20 + 6 * ζs.length) * (X.N ^ b * X.s)) := by
        gcongr
        nlinarith only [s1, grown, ζs.length.cast_nonneg (α := ℝ)]
      _ = 2 * β * (20 + 6 * ζs.length) * (X.N ^ b * X.s) := by push_cast; ring
      _ ≤ X.N * (X.N ^ b * X.s) := by gcongr
      _ = _ := by ring
  case noticeable =>
    rw [mul_pow, sq, ← one_div_mul_one_div]
    exact mul_le_mul ((one_div_le (by positivity) (by positivity)).1 longer) (power (by omega)) (by positivity) (by positivity)
  case first =>
    rw [show f π = fun _ => 0 from funext fun Y => jointMoment_signedTerm_one .., cutOff_zero]
    simp [smoothPower, T, forget, β0.ne']
  case equal =>
    -- For two equal indices the mean is a constant times `μ`, and the cutoffs remove at most half of it.
    have second : 𝔼 Y, f (fun _ : Fin 2 => ν) Y ^ 2 ≤ 2 * μ ^ 2 := by
      have smooth : Var (T (card (Fin e)) fun Y => T 1 u Y ^ 2) ≤ μ ^ 2 := by
        rw [Fintype.card_fin, he, T_add]
        exact (variance_T_le _ _).trans (decays.trans (pow_le_pow_of_le_one μ0 μ1 (by omega)))
      rw [Law.variance_eq, mean_T, mean_sq] at smooth
      refine le_trans (Law.ex_mono _ fun Y => pow_le_pow_left₀ ?_ (jointMoment_signedTerm_two_le Y α ν _) 2) (by linarith)
      exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (mul_self_nonneg _).trans_eq (Fin.prod_univ_two fun _ => _).symm
    have kept := (le_mean_cutOff cutoffs (t := 2 * μ / δ) (by positivity) second).2
    rw [show 2 * μ ^ 2 / (2 * μ / δ) + 2 * μ / δ * (2 * (δ ^ 2 / 4)) = 2 * δ * μ by field_simp; ring] at kept
    have large : c * μ ≤ 𝔼 Y, f (fun _ : Fin 2 => ν) Y := variance ▸ equal _ B _ (hu.T 1) marks.le (variance ▸ visible) ν valid
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mean_smoothPower ..)
    linarith [congrArg (· * μ) hδ, mul_pos δ0 μpos]
  case far =>
    -- For two far pairs the mean is at most `3 μ²`, and the smoothing makes the moment nearly constant.
    have apart := far _ B _ μ (hu.T 1) marks.le mean_sq
      (le_trans (by gcongr; exact le_self_pow₀ N1 (by omega)) (power (by omega))) decays
    have pair (i j : Fin 4) := (family.invariant ![π i, π i, π j, π j]).mark (B := B ∪ listColumns π)
      (Finset.union_subset_union_right fun x hx => by
        obtain ⟨k, used⟩ := mem_listColumns.1 hx
        exact mem_listColumns.2 (by fin_cases k; exacts [⟨i, used⟩, ⟨i, used⟩, ⟨j, used⟩, ⟨j, used⟩]))
    rw [hm]
    refine (mean_smoothPower_cutOff_le cutoffs ((pair 0 1).half_add (pair 2 3)) (abs_jointMoment_le _ π) (pow_pos μpos 2) ?_
      (by grw [Finset.card_union_le, card_listColumns_le, marks, Fintype.card_fin]) (sub.trans Finset.subset_union_left)
      (by omega) (fun y C hy => fragile _ le_rfl y C (hy.mono ?_)) 4).trans_eq ?_
    · rw [Law.ex_div_const, Law.ex_add]
      linarith [apart _ _ (valid 1) far₁, apart _ _ (valid 3) far₂]
    · push_cast
      nlinarith only [s1, e0]
    · rw [mul_pow (c / 2), mul_pow _ _ 2, ← mul_assoc, div_mul_cancel₀ _ (by positivity), pow_right_comm]

end SearchToDecision

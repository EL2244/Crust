import LowDegreeSharing.Coins.Literals
import LowDegreeSharing.LowerBound.Count
import LowDegreeSharing.AlmostAll

/-!
# Coins in another characteristic (Theorem 6.1)

The count is the same as before. The seed now has `O(B²)` bits, so the description has `O(B ^ (2 d + 1))`.
-/

namespace LowDegreeSharing

open Filter Finset Real

variable {d : ℕ} {δ ε : ℝ}

section
variable {ℓ : ℕ} {ι ι' G H : Type} [Fintype ι] [Fintype ι'] [AddCommGroup G] [AddCommGroup H]

/-- The randomness `(ρ(u), ζ(v))` that comes of the seed `(u, v)`. -/
def stretch (ρ : Affine ι G) (ζ : Literals ℓ ι') (seed : ι ⊕ ι' → Bool) : G × (Fin ℓ → Bool) :=
  (affine ρ fun i => seed (.inl i), literals ζ fun i => seed (.inr i))

/-- This substitution does not raise the degree either. -/
theorem TotalDegreeLE.comp_stretch {g : G × (Fin ℓ → Bool) → H} (h : TotalDegreeLE g d) (ρ : Affine ι G)
    (ζ : Literals ℓ ι') : IsCubePolynomial (fun seed => g (stretch ρ ζ seed)) d := by
  obtain ⟨c, degree, expand⟩ := h
  simp only [stretch, expand]
  refine .sum fun I hI => ?_
  have small := (mem_filter.1 hI).2
  exact ((((degree I small).comp_affine ρ).rename Sum.inl).literals_smul I (fun j => .inr (ζ j).1)
    fun j => (ζ j).2).mono (by omega)

end

/-- Two maps with `B` bits of output have a rough copy with a seed of `O(B²)` bits. -/
theorem exists_roughCopy_coins (errors : SmallErrors δ ε) :
    ∃ K : ℕ, ∀ {B ℓ : ℕ} {G Y : Type} [AddCommGroup G] [Finite G] [Finite Y] (g₀ g₁ : G × (Fin ℓ → Bool) → Y),
      Nat.card Y ≤ 2 ^ B → ∃ (ρ : Affine (Fin (K * (B + 1) ^ 2)) G) (ζ : Literals ℓ (Fin (K * (B + 1) ^ 2))),
        IsRoughCopy δ ε g₀ g₁ (stretch ρ ζ) := by
  have γpos := errors.gap_pos
  -- We take `η = 1 / t` and `Λ = t (B + 1)`.
  obtain ⟨t, large⟩ := exists_nat_gt (8 / gap δ ε)
  have tpos' : (0 : ℝ) < t := lt_trans (by positivity) large
  have tpos : 0 < t := mod_cast tpos'
  refine ⟨16 * t ^ 6, fun {B ℓ G Y} _ _ _ g₀ g₁ few => ?_⟩
  set m := 16 * t ^ 6 * (B + 1) ^ 2 with hm
  have : Nonempty (Fin m) := ⟨⟨0, by rw [hm]; positivity⟩⟩
  have absorb {k : ℕ} (h : 0 < k) : Nat.card Y * k ≤ 2 ^ (k * (B + 1)) :=
    calc _ ≤ 2 ^ B * 2 ^ k := Nat.mul_le_mul few Nat.lt_two_pow_self.le
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by linarith [Nat.le_mul_of_pos_left B h])
  have each (g : G × (Fin ℓ → Bool) → Y) :
      ((unif (Literals ℓ (Fin m) × Affine (Fin m) G)).ex fun σ => copyError g (stretch σ.2 σ.1)) ≤ 2 * (t : ℝ)⁻¹ := by
    refine le_of_eq_of_le (Law.ex_congr _ fun σ => ?_) (ex_copyError_coins (Λ := (t * (B + 1) : ℕ)) (inv_pos.2 tpos')
      (inv_le_one_of_one_le₀ (mod_cast tpos)) ?_ ?_ ?_ g)
    · exact congrArg (statDist · (law g))
        (law_equiv (Equiv.sumArrowEquivProdArrow _ _ _) fun x => g (Prod.map (affine σ.2) (literals σ.1) x))
    · rw [div_inv_eq_mul, ← exp_one_pow]
      exact le_trans (mod_cast absorb tpos) (pow_le_pow_left₀ zero_le_two (by numerical) _)
    · rw [inv_pow, div_inv_eq_mul, Fintype.card_fin]
      exact_mod_cast (absorb (pow_pos tpos 2)).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul
        ((Nat.pow_le_pow_right tpos (by norm_num : 2 ≤ 6)).trans (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 16)))
        (Nat.le_self_pow two_ne_zero (B + 1))))
    · rw [Fintype.card_fin, hm, inv_pow, div_inv_eq_mul]
      exact le_of_eq (by push_cast; ring)
  obtain ⟨σ, below⟩ := (unif (Literals ℓ (Fin m) × Affine (Fin m) G)).exists_le_ex fun σ =>
    copyError g₀ (stretch σ.2 σ.1) + copyError g₁ (stretch σ.2 σ.1)
  rw [Law.ex_add] at below
  rw [div_lt_iff₀ γpos, ← div_lt_iff₀' tpos', div_eq_mul_inv] at large
  exact ⟨σ.2, σ.1, below.trans_lt (by linarith [each g₀, each g₁])⟩

/-- So only `2 ^ O(B ^ (2 d + 1) + n)` access structures have such a dealer with `B` bits of shares. -/
theorem few_short_schemes_coins (d : ℕ) (errors : SmallErrors δ ε) : ∃ C : ℕ, 0 < C ∧ ∀ n B : ℕ,
    Nat.card {Γ : AccessStructure n // ∃ P : Scheme n, P.HasDegreeWithCoins d ∧ P.Realizes Γ δ ε ∧ P.size ≤ B} ≤
      2 ^ (C * (B + 1) ^ (2 * d + 1) + n) := by
  obtain ⟨K, copy⟩ := exists_roughCopy_coins errors
  refine ⟨2 * (2 * K + 1) ^ d + 3, by omega, fun n B => ?_⟩
  let m := K * (B + 1) ^ 2
  calc _ ≤ Nat.card {Γ : AccessStructure n // HasShortDescription (Fin m ⊕ Fin m) d B (threshold δ ε) Γ} := by
        refine Nat.card_mono (Set.toFinite _) ?_
        rintro Γ ⟨P, ⟨G, _, ℓ, e, _, degree⟩, realizes, short⟩
        have : Finite G := .of_injective (fun r => e (r, fun _ => false)) fun _ _ h => congrArg Prod.fst (e.injective h)
        obtain ⟨s₀, s₁, distinct⟩ := exists_pair_ne P.Secret
        have few := card_le_of_size_le short
        obtain ⟨ρ, ζ, rough⟩ := copy (fun x => P.deal s₀ (e x)) (fun x => P.deal s₁ (e x)) few
        exact ⟨P.Share, _, P.finiteShare, _, _, few, (degree s₀).comp_stretch ρ ζ, (degree s₁).comp_stretch ρ ζ,
          realizes.describes distinct (by simpa only [IsRoughCopy, copyError, law_equiv] using rough)⟩
    _ ≤ _ := card_hasShortDescription_le
    _ ≤ _ := by
      refine Nat.pow_le_pow_right two_pos ?_
      have monomials : chooseAtMost (Fintype.card (Fin m ⊕ Fin m)) d ≤ ((2 * K + 1) * (B + 1) ^ 2) ^ d :=
        (Nat.sum_choose_le_add_one_pow _ d).trans (Nat.pow_le_pow_left (by
          simp only [Fintype.card_sum, Fintype.card_fin, m]; linarith [Nat.one_le_pow 2 (B + 1) B.succ_pos]) d)
      calc _ ≤ 2 * (B + 1) * ((2 * K + 1) * (B + 1) ^ 2) ^ d + (3 * (B + 1) ^ (2 * d + 1) + n) := by
            gcongr
            exacts [B.le_succ, B.le_succ.trans (Nat.le_self_pow (by omega) _)]
        _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- **Theorem 6.1.** -/
theorem coins_lower_bound : CoinsLowerBound := by
  rintro d δ ε - errors
  obtain ⟨C, pos, few⟩ := few_short_schemes_coins d errors
  have one : (1 : ℝ) ≤ C := mod_cast pos
  obtain ⟨c, cpos, hc⟩ : ∃ c : ℝ, 0 < c ∧ C * (3 * c) = 1 / 6 := ⟨1 / (18 * C), by positivity, by field_simp; norm_num⟩
  refine ⟨c, cpos, .of_explicit ?_⟩
  have unbounded : Tendsto (fun n : ℕ => c * (2 ^ n / √n) ^ (1 / (2 * d + 1) : ℝ)) atTop atTop :=
    .const_mul_atTop cpos ((tendsto_rpow_atTop (by positivity)).comp (by growth))
  filter_upwards [eventually_ge_atTop 13, unbounded.eventually_ge_atTop 1] with n hn large
  set x := (2 ^ n / √n) ^ (1 / (2 * d + 1) : ℝ) with hx
  have power : x ^ (2 * d + 1) = 2 ^ n / √n := by
    simpa [hx] using rpow_inv_natCast_pow (x := 2 ^ n / √n) (by positivity) (2 * d).succ_ne_zero
  have short : (C * (⌈c * x⌉₊ + 1) ^ (2 * d + 1) : ℝ) ≤ 2 * (2 ^ n / (12 * √n)) :=
    calc _ ≤ C * (3 * c * x) ^ (2 * d + 1) := by gcongr; linarith [Nat.ceil_lt_add_one (zero_le_one.trans large)]
      _ ≤ C * (3 * c * (2 ^ n / √n)) := by
        rw [mul_pow, power]
        gcongr
        exact pow_le_of_le_one (by positivity) (by linarith [mul_le_mul_of_nonneg_right one cpos.le]) (by omega)
      _ = _ := by rw [← mul_assoc, hc]; ring
  have rare := fraction_le_of_card_le (by omega) (few n ⌈c * x⌉₊) <| (Nat.cast_le (α := ℝ)).1 <| by
    have : (8 * (2 * n + 2) : ℝ) ≤ width n := mod_cast linear_le_width hn
    push_cast
    linarith [exponential_le_width hn, n.cast_nonneg (α := ℝ)]
  have rare := rare.trans (le_mul_of_one_le_left (by positivity) (mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n))
  exact le_fraction_of_rare rare fun Γ typical P degree realizes =>
    le_of_not_gt fun h => typical ⟨P, degree, realizes, h.le.trans (Nat.le_ceil _)⟩

end LowDegreeSharing

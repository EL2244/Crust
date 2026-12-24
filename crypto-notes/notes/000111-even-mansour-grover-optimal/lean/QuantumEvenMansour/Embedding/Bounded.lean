import QuantumEvenMansour.Embedding.Domination
import QuantumEvenMansour.Embedding.Homogeneous

/-! # The waves are nearly a Parseval frame

The inner product of a function with a wave of size `t` is close to the inner product of its homogeneous part of degree `t`
with the indicator. The reason is that D = T G on harmonic vectors, and that G is close to the identity. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)
variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ} {h : Table X → ℝ}

/-- The homogeneous part of degree `t`. -/
def piece (t : ℕ) (f : Perm X → ℝ) : Perm X → ℝ := part (below none t) (below none (t + 1)) f

/-- Its squared length. -/
def mass (t : ℕ) (f : Perm X → ℝ) : ℝ := ⟪piece t f, piece t f⟫

theorem mass_nonneg (t : ℕ) (f : Perm X → ℝ) : 0 ≤ mass t f := self_inner_nonneg _

theorem sum_mass_le (n : ℕ) (f : Perm X → ℝ) : ∑ t ∈ range n, mass t f ≤ ⟪f, f⟫ := sum_inner_part_le (below_mono none) f n

theorem homogeneous_piece (t : ℕ) (f : Perm X → ℝ) : Homogeneous none t (piece t f) :=
  ⟨part_mem (below_mono _ t) f, fun _ hu => inner_part_eq_zero (below_mono _ t) hu f⟩

theorem sum_inner_ind_piece_le (small : Small X t) (f : Perm X → ℝ) :
    ∑ I ∈ level none t, ⟪ind I, piece t f⟫ ^ 2 ≤ 2 * mass t f :=
  ((homogeneous_piece t f).parseval_le small).trans (mul_le_mul_of_nonneg_right small.scale_bounds.2 (mass_nonneg t f))

theorem gramOp_near_self (small : Small X t) (hh : h ∈ harmonic none t) :
    sqLen (fun I => gramOp none t h I - h I) ≤ 1 / card X * sqLen h := by
  have pos := small.card_pos
  have split : sqLen (fun I => gramOp none t h I - h I) ≤
      2 * sqLen (fun I => gramOp none t h I - scale (card X) t * h I) + 2 * (((t : ℝ) - 1) / card X) ^ 2 * sqLen h := by
    simp only [sqLen, mul_sum, ← sum_add_distrib, scale]
    refine sum_le_sum fun I _ => ?_
    generalize ((t : ℝ) - 1) / card X = d
    linarith [sq_nonneg (gramOp none t h I - (1 + 2 * d) * h I)]
  have number : 2 * (2 / (card X : ℝ)) ^ 2 + 2 * (((t : ℝ) - 1) / card X) ^ 2 ≤ 1 / card X :=
    calc _ = (8 + 2 * ((t : ℝ) - 1) ^ 2) / card X / card X := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one pos).2 (by
        linarith [small.real, t.cast_nonneg (α := ℝ), sq_nonneg (t : ℝ)])) pos.le
  linarith [gramOp_close small hh, mul_le_mul_of_nonneg_right number (sqLen_nonneg h)]

/-- How far the wave of `I` is from the top degree of its indicator, as seen from `f`. -/
def deviation (t : ℕ) (f : Perm X → ℝ) (I : Table X) : ℝ := ⟪wave I, f⟫ - ⟪ind I, piece t f⟫

theorem sum_deviation_le (small : Small X t) (f : Perm X → ℝ) :
    ∑ I ∈ level none t, deviation t f I ^ 2 ≤ 2 / card X * mass t f := by
  have := small.linear
  have nonneg := mass_nonneg t f
  obtain ⟨h, same⟩ : ∃ h, h = onLevel none t (deviation t f) := ⟨_, rfl⟩
  have hh : h ∈ harmonic none t := same ▸ onLevel_mem_harmonic
    (fun I hI => by simp [deviation, wave_eq_zero hI, ind_eq_zero hI]) fun J x size pinned hx => by
      simp only [deviation, sum_sub_distrib, ← inner_sum_left]
      rw [sum_wave_insert (by omega) hx, sum_ind_insert hx, smul_inner, wInner_zero_left,
        (homogeneous_piece t f).orthogonal _ (ind_mem_below pinned (by omega)), mul_zero, sub_self]
  have hG : gramOp none t h ∈ harmonic none t := coeffs_combine hh ▸ (homogeneous_combine hh).harmonic_coeffs
  have top : ⟪combine wave h, f⟫ = ⟪combine ind (gramOp none t h), piece t f⟫ := by
    rw [combine_wave (by omega) hh, piece, inner_part (homogeneous_combine hG).mem, inner_comm _ (proj _ f),
      (homogeneous_combine hG).orthogonal _ (proj_mem _ f), sub_zero]
  have inner : sqLen h = ∑ I, (gramOp none t h I - h I) * coeffs none t (piece t f) I :=
    calc sqLen h = ∑ I, h I * deviation t f I := by simp only [← sum_mul_onLevel hh (deviation t f), ← same, sqLen, sq]
      _ = ⟪combine wave h, f⟫ - ⟪combine ind h, piece t f⟫ := by
        simp only [combine_inner, deviation, mul_sub, sum_sub_distrib]
      _ = _ := by simp only [top, inner_combine_eq hG, inner_combine_eq hh, sub_mul, sum_sub_distrib]
  rw [← sqLen_onLevel, ← same]
  refine le_of_sq_le_mul (by positivity) ?_
  calc sqLen h ^ 2 ≤ sqLen (fun I => gramOp none t h I - h I) * sqLen (coeffs none t (piece t f)) := by
        rw [inner]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 / card X * sqLen h * (2 * mass t f) :=
        mul_le_mul (gramOp_near_self small hh) ((sqLen_onLevel _).trans_le (sum_inner_ind_piece_le small f)) (sqLen_nonneg _)
          (mul_nonneg (by positivity) (sqLen_nonneg h))
    _ = _ := by ring

/-- **Bessel's inequality** for the waves. -/
theorem wave_bessel (small : Small X t) (f : Perm X → ℝ) : ∑ I : Table X with #I ≤ t, ⟪wave I, f⟫ ^ 2 ≤ 8 * ⟪f, f⟫ := by
  rw [sum_levels none fun I _ ne => ⟨not_not.1 fun hI => ne (by simp [wave_eq_zero hI]), pinned_none I⟩]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_mass_le (t + 1) f) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  have small := small.mono (Nat.lt_succ_iff.1 (mem_range.1 hs))
  have split : ∑ I ∈ level none s, ⟪wave I, f⟫ ^ 2 ≤
      2 * ∑ I ∈ level none s, deviation s f I ^ 2 + 2 * ∑ I ∈ level none s, ⟪ind I, piece s f⟫ ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, deviation]
    exact sum_le_sum fun I _ => by linarith [sq_nonneg (⟪wave I, f⟫ - 2 * ⟪ind I, piece s f⟫)]
  have : (2 : ℝ) / card X ≤ 2 := div_le_self (by norm_num) (Nat.one_le_cast.2 (by have := small.linear; omega))
  linarith [sum_deviation_le small f, sum_inner_ind_piece_le small f, mul_le_mul_of_nonneg_right this (mass_nonneg s f)]

theorem dominated_wave (small : Small X t) : Dominated (fun I : Table X => #I ≤ t) wave fun _ => 8 :=
  dominated_const (by norm_num) (wave_bessel small)

end QuantumEvenMansour.Waves

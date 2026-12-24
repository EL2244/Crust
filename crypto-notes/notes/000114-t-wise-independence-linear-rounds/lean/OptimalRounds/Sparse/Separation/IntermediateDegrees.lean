import OptimalRounds.Sparse.Asymptotics
import OptimalRounds.Sparse.LightCones.DisjointParts
import OptimalRounds.Sparse.Separation.Parts
import OptimalRounds.Sparse.Separation.Schedule
import Shared.LinearAlgebra.Binomial

/-!
# Intermediate degrees (Lemma 13.6)

A set of about `m / Δ ^ j` words has room to spread for `j` rounds, forward or backward in time. In that direction, each
of its words passes through about `(3 / 2) ^ j` active S-boxes. The gain is far larger than the number of such sets, so
all these components can be bounded together.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Filter Finset AESIndependence
open Real (exp log)
open scoped RealInnerProductSpace

section
variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {m a b t h j : ℕ} {H : ColumnGraph Pos m a}
  {R : Perm (State Pos b)} {A : Finset Pos} {y θ : ℝ}

/-- A component is shrunk by the rounds before it or by the rounds after it. -/
theorem norm_component_between_le (hR : Columnwise H R) (splits : H.Splits j A ∨ H.reverse.Splits j A) (le : j ≤ h)
    (hy : 0 ≤ y) (light : BothWays R fun R => ∀ α β, β ≠ 0 → hammingNorm β ≤ 8 → elp (iterated R j) α β ≤ y ^ 2)
    (θ_nonneg : 0 ≤ θ) (θ_le : θ ≤ 1) (small : ((2 ^ b) ^ 8) ^ 2 * y ≤ θ ^ 16) (f : TupleSpace (State Pos b) t) :
    ‖cipherOp t R h (component A (cipherOp t R h f))‖ ≤ θ ^ #A * ‖f‖ := by
  obtain before | after := splits
  · refine (norm_cipherOp_le _ _ _).trans ?_
    have square := (isProjection_component A).inner_self (cipherOp t R h f)
    have shrunk := (norm_cipherOp_anti R⁻¹ le _).trans (norm_component_le_of_splits hR before hy light.forward θ_nonneg
      θ_le small (component A (cipherOp t R h f)))
    rw [(isProjection_component A).idem] at shrunk
    generalize component A (cipherOp t R h f) = g at square shrunk
    obtain zero | pos := (norm_nonneg g).eq_or_lt
    · rw [← zero]
      positivity
    refine le_of_mul_le_mul_right ?_ pos
    calc ‖g‖ * ‖g‖ = ⟪f, cipherOp t R⁻¹ h g⟫ := by rw [← inner_cipherOp, square, sq]
      _ ≤ ‖f‖ * (θ ^ #A * ‖g‖) := (real_inner_le_norm _ _).trans (by gcongr)
      _ = _ := by ring
  · exact ((norm_cipherOp_anti R le _).trans (norm_component_le_of_splits hR.inv after hy light.backward θ_nonneg θ_le
      small _)).trans (mul_le_mul_of_nonneg_left (norm_cipherOp_le _ _ _) (by positivity))

omit [DecidableEq Pos] in
/-- These weights are small enough to be summed over all sets of positions. -/
theorem sum_weights_le (pos : 0 < Fintype.card Pos) :
    ∑ A : Finset Pos, (#A / (2 * exp 1 * Fintype.card Pos)) ^ #A ≤ 2 := by
  rw [← powerset_univ, sum_powerset_apply_card fun x => (x / (2 * exp 1 * Fintype.card Pos)) ^ x]
  refine (sum_le_sum fun x _ => ?_).trans (sum_geometric_two_le _)
  obtain rfl | hx := x.eq_zero_or_pos
  · simp
  rw [nsmul_eq_mul, card_univ]
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow _ x) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  field_simp

end

/-- The factor for each word is doubly exponentially small in the number `j` of rounds for which the set can spread. -/
theorem one_component {p c : ℝ} (p_pos : 0 < p) (p_lt : p < 1) (c_pos : 0 < c) (a b Δ₀ : ℕ) :
    ∃ γ > 0, ∀ᶠ j : ℕ in atTop, ∀ (m : ℕ) (H : ColumnGraph (Fin m × Fin a) m a) (R : Perm (State _ b)),
      Columnwise H R → H.MultiscaleSparsity Δ₀ → BothWays R (LightMasksDecay · m p c) →
      ∀ A : Finset _, 8 * j ≤ #A → (8 * (Δ₀ + 1)) ^ j * #A ≤ m → ∀ h ≥ j, ∀ t f,
        ‖cipherOp t R h (component A (cipherOp t R h f))‖ ≤ (exp (-(γ * (3 / 2) ^ j)) ^ 2) ^ #A * ‖f‖ := by
  obtain ⟨γ, γ_pos, rfl⟩ : ∃ γ > 0, exp (-(128 * c * γ)) = p :=
    ⟨-log p / (128 * c), div_pos (neg_pos.2 (Real.log_neg p_pos p_lt)) (by positivity), by
      rw [mul_div_cancel₀ _ (by positivity), neg_neg, Real.exp_log p_pos]⟩
  refine ⟨γ, γ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_pow_le_exp γ_pos one_pos (((2 ^ b) ^ 8) ^ 2 * exp (128 * c * γ))]
    with j j_pos absorbs m H R hR sparse light A large small h le t f
  have room : (8 : ℕ) ^ j ≤ m :=
    (Nat.pow_le_pow_left (by omega) j).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans small)
  have splits := sparse.splits j_pos large <| le_trans (by
    rw [mul_pow, mul_comm (8 ^ j), mul_assoc _ (8 ^ j)]
    have := Nat.mul_le_pow (a := 8) (by omega) j
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) j) (Nat.mul_le_mul_right _ (by omega))) small
  obtain ⟨G, G_le, le_G⟩ : ∃ G : ℕ, c * (G * 2 : ℕ) ≤ (3 / 2) ^ j ∧ (3 / 2) ^ j ≤ (G + 1) * (2 * c) := by
    refine ⟨⌊(3 / 2) ^ j / (2 * c)⌋₊, ?_, (div_le_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _).le⟩
    have := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (a := (3 / 2) ^ j / (2 * c)) (by positivity))
    push_cast
    linarith
  have G_le_m := G_le.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 8) j).trans
    (by exact_mod_cast room : (8 : ℝ) ^ j ≤ m))
  refine norm_component_between_le (y := exp (-(128 * c * γ)) ^ G) hR splits le (by positivity)
    (light.mono fun R decays => by simpa only [pow_mul] using decays j (G * 2) G_le G_le_m) (by positivity)
    (pow_le_one₀ (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) ?_ f
  rw [one_pow, mul_one, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at absorbs
  refine (mul_le_mul_of_nonneg_right absorbs (by positivity)).trans ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left le_G γ_pos.le, (by positivity : 0 ≤ γ * (3 / 2) ^ j)]

/-- **Lemma 13.6.** The components of degree between `m / Δ ^ h` and `m / D`, with `h` rounds on each side. -/
theorem intermediate_degrees {a : ℕ} {p c : ℝ} (p_pos : 0 < p) (p_lt : p < 1) (c_pos : 0 < c) (ha : 0 < a) (b Δ₀ : ℕ) :
    ∃ Δ ≥ 2, ∃ γ > 0, ∀ᶠ D : ℕ in atTop, ∀ (m : ℕ) (H : ColumnGraph (Fin m × Fin a) m a) (R : Perm (State _ b)),
      Columnwise H R → H.MultiscaleSparsity Δ₀ → BothWays R (LightMasksDecay · m p c) →
      ∀ h, Δ ^ h * Δ ^ h ≤ m → ∀ t f,
        ‖cipherOp t R h (components (fun A => #A ≤ m / D ∧ ¬#A ≤ m / Δ ^ h) (cipherOp t R h f))‖ ≤
          2 * exp (-(γ * gain m Δ h)) * ‖f‖ := by
  obtain ⟨γ, γ_pos, single⟩ := one_component p_pos p_lt c_pos a b Δ₀
  have hΔ : 8 ≤ 8 * (Δ₀ + 1) := by omega
  generalize 8 * (Δ₀ + 1) = Δ at single hΔ
  have Δ_pos : 0 < Δ := by omega
  obtain ⟨j₀, deep⟩ := eventually_atTop.1
    (single.and (eventually_mul_pow_le_exp γ_pos (Nat.cast_pos.2 Δ_pos) (2 * exp 1 * a * Δ)))
  refine ⟨Δ, by omega, 2 / 3 * γ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Δ ^ j₀)] with D hD m H R hR sparse light h room t f
  have m_pos : 0 < m := lt_of_lt_of_le (by positivity) room
  have each (A : Finset (Fin m × Fin a)) (upper : #A ≤ m / D) (lower : ¬#A ≤ m / Δ ^ h) :
      ‖cipherOp t R h (component A (cipherOp t R h f))‖ ≤
        (#A / (2 * exp 1 * Fintype.card (Fin m × Fin a))) ^ #A * exp (-(2 / 3 * γ * gain m Δ h)) * ‖f‖ := by
    rw [Nat.le_div_iff_mul_le (lt_of_lt_of_le (by positivity) hD)] at upper
    rw [Nat.le_div_iff_mul_le (by positivity), not_le] at lower
    have A_pos : 0 < #A := Nat.pos_of_mul_pos_right (m_pos.trans lower)
    -- The set has about `m / Δ ^ j` words.
    have base : Δ ^ j₀ ≤ m / #A := hD.trans ((Nat.le_div_iff_mul_le A_pos).2 (by rwa [mul_comm]))
    obtain ⟨j, j_ge, fits, fills⟩ : ∃ j ≥ j₀, Δ ^ j * #A ≤ m ∧ m < Δ ^ (j + 1) * #A :=
      ⟨Nat.log Δ (m / #A), Nat.le_log_of_pow_le (by omega) base,
        (Nat.le_div_iff_mul_le A_pos).1 (Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) base).ne'),
        (Nat.div_lt_iff_lt_mul A_pos).1 (Nat.lt_pow_succ_log_self (by omega) _)⟩
    have j_lt : j < h := (Nat.pow_lt_pow_iff_right (a := Δ) (by omega)).1
      (Nat.lt_of_mul_lt_mul_right (fits.trans_lt (lower.trans_eq (mul_comm _ _))))
    have large : 8 * j ≤ #A := (Nat.mul_le_mul hΔ j_lt.le).trans
      ((Nat.mul_le_pow (by omega) h).trans (Nat.lt_of_mul_lt_mul_right (room.trans_lt lower)).le)
    replace fills : (m : ℝ) ≤ Δ ^ (j + 1) * #A := by exact_mod_cast fills.le
    refine ((deep j j_ge).1 m H R hR sparse light A large fits h j_lt.le t f).trans ?_
    -- Half of the gain outweighs the number of sets, and the other half is kept.
    rw [sq, mul_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) ?_ (by positivity)
      (by positivity)) (norm_nonneg f)
    · rw [H.card_pos, Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _), Nat.cast_mul]
      calc 2 * exp 1 * (a * m) ≤ 2 * exp 1 * (a * (Δ ^ (j + 1) * #A)) := by gcongr
        _ = 2 * exp 1 * a * Δ * Δ ^ j * #A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (deep j j_ge).2 (Nat.cast_nonneg _)
    · rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
      calc 2 / 3 * γ * gain m Δ h ≤ 2 / 3 * γ * gain m Δ (j + 1) := by gcongr; exact gain_anti (by omega) j_lt
        _ ≤ 2 / 3 * γ * ((3 / 2 / Δ) ^ (j + 1) * (Δ ^ (j + 1) * #A)) := by unfold gain; gcongr
        _ = _ := by
          rw [← mul_assoc (_ ^ _), ← mul_pow, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Δ_pos.ne')]
          ring
  rw [components_eq_sum, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun A hA => each A (mem_filter.1 hA).2.1 (mem_filter.1 hA).2.2).trans ?_)
  rw [← sum_mul, ← sum_mul]
  gcongr
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans
    (sum_weights_le (H.card_pos ▸ Nat.mul_pos ha m_pos))

end OptimalRounds.Sparse

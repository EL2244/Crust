import WorstCaseEquivalence.Sensitivity.Flat
import WorstCaseEquivalence.Sensitivity.Form
import Shared.LinearAlgebra.GrowthTactic

/-!
# The sensitivity cannot be symmetric (Proposition 8.5)

Its trace is noticeable, and it nearly vanishes on the directions that run along all the stripes. Since these meet every
irreducible piece, an invariant form cannot have both properties.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Filter Grid

variable {n : ℕ} {G : Subgroup (Perm (Fin n))}

/-- Permuting one side by an element of `G` changes no entry of the form `H` by more than `Δ`. -/
def NearlyInvariant (G : Subgroup (Perm (Fin n))) (H : Position n → Position n → ℝ) (Δ : ℝ) : Prop :=
  ∀ g ∈ G, ∀ c p : Position n, |H (g c.1, c.2) (g p.1, p.2) - H c p| ≤ Δ ∧ |H (c.1, g c.2) (p.1, g p.2) - H c p| ≤ Δ

/-- **Only a round form is invariant.** If a nearly invariant form nearly vanishes on directions in every irreducible piece,
then its trace is small. -/
theorem MeetsEveryPiece.abs_trace_le {U : Submodule ℚ (Position n → ℚ)} (hU : MeetsEveryPiece G U)
    {H : Position n → Position n → ℝ} {Δ δ : ℝ} (invariant : NearlyInvariant G H Δ)
    (vanishes : ∀ v ∈ U, (∀ p, |v p| ≤ 2 * n ^ 2) → ∀ c, |∑ p, v p * H c p| ≤ δ) :
    |∑ c, H c c| ≤ n ^ 2 * δ + 4 * n ^ 6 * Δ := by
  classical
  obtain ⟨W, mem, small, average⟩ := hU
  have identity (c p : Position n) : ((uniformIn G).ex fun g => (uniformIn G).ex fun g' => W (g c.1, g' c.2) (g p.1, g' p.2)) =
      if c = p then 1 else 0 := by
    have := congrArg (Rat.cast : ℚ → ℝ) (average c p)
    rw [apply_ite (Rat.cast : ℚ → ℝ), Nat.card_eq_fintype_card] at this
    push_cast at this
    simp only [uniformIn, ex_law, ex_unif, ← Finset.sum_div, div_div, ← sq]
    convert this
  have trace : ∑ c, H c c =
      (uniformIn G).ex fun g => (uniformIn G).ex fun g' => ∑ c, ∑ p, W (g c.1, g' c.2) (g p.1, g' p.2) * H c p := by
    simp only [Law.ex_sum, Law.ex_mul_const, identity]
    simp
  rw [trace]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g hg =>
    (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g' hg' => ?_))
  rw [mem_support_uniformIn] at hg hg'
  let γ : Perm (Position n) := Equiv.prodCongr g g'
  have row (c : Position n) : |∑ p, W (γ c) (γ p) * H c p| ≤ δ + n ^ 2 * (2 * n ^ 2 * (2 * Δ)) := by
    have moved : ∑ p, W (γ c) (γ p) * H c p = ∑ p, W (γ c) p * H (γ c) p - ∑ p, W (γ c) (γ p) * (H (γ c) (γ p) - H c p) := by
      rw [← Equiv.sum_comp γ (fun p => W (γ c) p * H (γ c) p), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [moved]
    refine (abs_sub _ _).trans (add_le_add (vanishes _ (mem _) (small _) _) ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * n ^ 2 * (2 * Δ)) fun p _ => ?_).trans (by simp [sq]))))
    rw [abs_mul]
    refine mul_le_mul (by exact_mod_cast small _ _) ?_ (abs_nonneg _) (by positivity)
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (invariant g hg (c.1, g' c.2) (p.1, g' p.2)).1 (invariant g' hg' c p).2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => row c).trans_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- How far the gradient can be from orthogonal to a direction along the stripes. It is far below the bias `2 ^ (-n)`. -/
def slopeError (n : ℕ) : ℝ := 22 * n ^ 8 * (3 / 8) ^ n

private theorem le_slopeError (pos : 0 < n) :
    3 ^ n * (1 / 16 ^ n + 3 * (n ^ 2 / 8 ^ n) + 2 * (1 / 3 ^ n * (2 * n ^ 4) + n ^ 2 / 8 ^ n) ^ 2) ≤ slopeError n := by
  have le {a b : ℕ} {x y : ℝ} (h : a ≤ b) (hy : 0 < y) (h' : y ≤ x) : (n ^ a / x ^ n : ℝ) ≤ n ^ b / y ^ n :=
    div_le_div₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast pos) h) (by positivity) (pow_le_pow_left₀ hy.le h' n)
  have first : (n ^ 0 / 16 ^ n : ℝ) ≤ n ^ 8 / 8 ^ n := le (by omega) (by norm_num) (by norm_num)
  have second : (n ^ 2 / 8 ^ n : ℝ) ≤ n ^ 8 / 8 ^ n := le (by omega) (by norm_num) le_rfl
  have third : (1 / 3 ^ n * (2 * n ^ 4) + n ^ 2 / 8 ^ n : ℝ) ^ 2 ≤ (3 * (n ^ 4 / 3 ^ n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl (le (b := 4) (y := 3) (by omega) (by norm_num) (by norm_num))).trans_eq
      (by generalize (3 : ℝ) ^ n = x; ring)) 2
  have square : (n ^ 4 / 3 ^ n : ℝ) ^ 2 ≤ n ^ 8 / 8 ^ n := by
    rw [div_pow, ← pow_mul, pow_right_comm]
    exact le le_rfl (by norm_num) (by norm_num)
  rw [pow_zero] at first
  rw [mul_pow] at third
  rw [slopeError, div_pow, mul_assoc, mul_div_left_comm (n ^ 8 : ℝ), mul_left_comm (22 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  generalize (16 : ℝ) ^ n = x, (8 : ℝ) ^ n = y, (3 : ℝ) ^ n = z at *
  linarith

namespace Stripes
variable {Sub : Type} {S : Stripes n Sub} {T : Test n} {ε : ℝ} {D D₁ D₂ : Sub}

/-- For one pair of subspaces, the path integral nearly vanishes on the span of short periods. -/
theorem abs_pathIntegral_le {ι : Type} [Fintype ι] {t : ι → Shift n} (pos : 0 < n) (fine : 2 ^ (3 * n) ≤ S.width)
    (periods : ShortPeriods S.width t (S.response T D₁ D₂)) {v : Position n → ℚ} (hv : v ∈ directions t)
    (small : ∀ p, |v p| ≤ 2 * n ^ 2) (c : Position n) : |∑ p, v p * S.pathIntegral T D₁ D₂ c p| ≤ slopeError n := by
  have orthogonal (x : Shift n) : |∑ p, v p * S.gradient T D₁ D₂ x p| ≤ slopeError n := by
    have wide : (8 : ℝ) ^ n ≤ S.width := by rw [pow_mul] at fine; exact_mod_cast fine
    have := periods.slope_le (S.abs_response_sub_le T D₁ D₂) pos hv (V := 2 * n ^ 4) (η := 1 / 3 ^ n) (ρ := n ^ 2 / 8 ^ n)
      ((Finset.sum_le_card_nsmul _ _ (2 * n ^ 2 : ℝ) fun p _ => by exact_mod_cast small p).trans_eq (by simp; ring))
      (by positivity) ⟨1 / 3 ^ n, by simp⟩
      (by rw [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) x
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left this (by positivity)).trans (le_slopeError pos))
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul, gradient]
  simp only [pathIntegral, ← Law.ex_const_mul, ← Law.ex_sum]
  refine Law.abs_ex_le_const _ fun y => Law.abs_ex_le_const _ fun s => ?_
  split_ifs
  · exact orthogonal _
  · simpa using (abs_nonneg _).trans (orthogonal 0)

variable [MulAction (Perm (Fin n)) Sub]

/-- **The sensitivity is negligible in some direction of every irreducible piece.** -/
theorem Suit.exists_blind_directions (suit : S.Suit G D) (pos : 0 < n) (large : 32 * (n * n) ≤ 2 ^ (3 * n)) :
    ∃ U, MeetsEveryPiece G U ∧ ∀ v ∈ U, (∀ p, |v p| ≤ 2 * n ^ 2) →
      ∀ c, |∑ p, v p * S.sensitivity T G D D c p| ≤ slopeError n := by
  obtain ⟨ι, _, t, short, meets, periodic⟩ := suit.periods
  refine ⟨_, meets, fun v hv small c => ?_⟩
  simp only [sensitivity, ← Law.ex_const_mul, ← Law.ex_sum]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g hg =>
    (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g' hg' => ?_))
  rw [mem_support_uniformIn] at hg hg'
  have periods : ShortPeriods S.width (fun i => moved g g' (t i)) (S.response T (g • D) (g' • D)) := by
    refine ⟨fun i x => by simp only [response, periodic g hg g' hg'], le_trans (le_of_eq ?_) short,
      by simpa using large.trans suit.fine⟩
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.prodCongr g⁻¹ g'⁻¹) fun p => |t i p|)
  have mem : moved g g' v ∈ directions fun i => moved g g' (t i) := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hv
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, funext fun p => by simp [moved, Finset.sum_apply]⟩
  have := abs_pathIntegral_le pos suit.fine periods mem (fun p => small _) (g c.1, g' c.2)
  rw [← Equiv.sum_comp (Equiv.prodCongr g g')] at this
  simpa [moved, Prod.map] using this

/-- **Lemma 8.1.** A matrix of planted cells for two permuted copies of `D` is always lossy. -/
theorem Suit.isLossy (suit : S.Suit G D) (pos : 0 < n) {g g' : Perm (Fin n)} (hg : g ∈ G) (hg' : g' ∈ G) {A : KeyMatrix n}
    (hA : A ∈ (S.plantedMatrix (g • D) (g' • D)).support) : IsLossy A := by
  obtain ⟨y, nonzero, short, striped⟩ := suit.striped g hg g' hg'
  obtain ⟨cells, h, rfl⟩ := Law.mem_support_map.1 hA
  refine isLossy_ofCells nonzero short fun place => ?_
  obtain ⟨z, hz, hc⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 h place)
  exact striped z (fun p => (abs_le_of_mem_noise hz p).trans (mul_le_mul_of_nonneg_right (by omega) (by omega))) _ hc

/-- **The sensitivity is noticeable in some direction.** Its trace measures the whole difference between a planted cell and a
uniform one. -/
theorem Suit.le_abs_trace (suit : S.Suit G D) (pos : 0 < n) (hT : Separates T ε) :
    1 / n ^ 15 * ((ε - 2 / 2 ^ (2 * n)) / (n ^ 7 + 1)) ≤ |∑ c, S.sensitivity T G D D c c| := by
  let keys := (uniformIn G).bind fun g => (uniformIn G).bind fun g' => S.plantedMatrix (g • D) (g' • D)
  have lossy : ∀ A ∈ keys.support, IsLossy A := by
    simp only [keys, Law.mem_support_bind, mem_support_uniformIn]
    exact fun A ⟨g, hg, g', hg', hA⟩ => suit.isLossy pos hg hg' hA
  have trace : ∑ c, S.sensitivity T G D D c c = (S.width + 1) / (n ^ 15 * S.width + 1) *
      ((((unif (KeyMatrix n)).bind T).pr (· = 1) - (keys.bind T).pr (· = 1)) / (n ^ 7 + 1)) := by
    simp only [sensitivity, ← Law.ex_sum]
    refine (Law.ex_congr_support _ fun g hg => Law.ex_congr_support _ fun g' hg' =>
      (Equiv.sum_comp (Equiv.prodCongr g g') fun c => S.pathIntegral T (g • D) (g' • D) c c).trans (S.trace_pathIntegral T _ _
        suit.far_le (suit.uniform g ((mem_support_uniformIn G).1 hg) g' ((mem_support_uniformIn G).1 hg')))).trans ?_
    simp only [Law.ex_const_mul, Law.ex_div_const, Law.ex_sub, Law.ex_const]
    rfl
  have scale : (1 / n ^ 15 : ℝ) ≤ (S.width + 1) / (n ^ 15 * S.width + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (1 : ℝ) ≤ n ^ 15 from one_le_pow₀ (by exact_mod_cast pos)]
  rw [trace, abs_mul, abs_div _ (n ^ 7 + 1 : ℝ), abs_of_pos (a := (n ^ 7 + 1 : ℝ)) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hT.le_gap lossy) (by positivity)) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (scale.trans (le_abs_self _)) (by positivity))

end Stripes

/-- **Proposition 8.5, for our sensitivity.** Two entries in one orbit of `G × 1` or of `1 × G` differ noticeably. -/
theorem sensitivity_not_invariant : ∀ᶠ n : ℕ in atTop, ∀ {Sub : Type} [MulAction (Perm (Fin n)) Sub] {S : Stripes n Sub}
    {G : Subgroup (Perm (Fin n))} {D : Sub} {T : Test n} {ε : ℝ}, S.Suit G D → 1 / 2 ^ n ≤ ε → Separates T ε →
      ¬NearlyInvariant G (S.sensitivity T G D D) (ε / n ^ 30) := by
  have fine : ∀ᶠ n : ℕ in atTop, 32 * (n * n) ≤ 2 ^ (3 * n) := by growth
  have flat : ∀ᶠ n : ℕ in atTop, 88 * n ^ 25 * (n ^ 7 + 1) < (4 / 3 : ℝ) ^ n := by growth
  have lossy : ∀ᶠ n : ℕ in atTop, 4 * (2 / 2 ^ (2 * n)) ≤ (1 / 2 ^ n : ℝ) := by
    filter_upwards [show ∀ᶠ n : ℕ in atTop, 8 * 2 ^ n ≤ (2 : ℝ) ^ (2 * n) by growth] with n h
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have loss : ∀ᶠ n : ℕ in atTop, n ^ 15 * (n ^ 7 + 1) * (4 * n ^ 6) / n ^ 30 ≤ (1 / 2 : ℝ) := by growth
  filter_upwards [eventually_gt_atTop 0, fine, flat, lossy, loss] with n pos fine flat lossy loss
  intro Sub _ S G D T ε suit hε hT invariant
  obtain ⟨U, meets, blind⟩ := suit.exists_blind_directions (T := T) pos fine
  have := (suit.le_abs_trace pos hT).trans (meets.abs_trace_le invariant blind)
  rw [div_mul_div_comm, one_mul, div_le_iff₀' (by positivity), mul_add] at this
  have flat : 4 * (n ^ 15 * (n ^ 7 + 1) * (n ^ 2 * slopeError n)) < 1 / 2 ^ n := by
    rw [← one_div_pow, show (1 / 2 : ℝ) = 4 / 3 * (3 / 8) by norm_num, mul_pow, slopeError]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right flat (by positivity))
    generalize (3 / 8 : ℝ) ^ n = x
    ring
  have half := mul_le_mul_of_nonneg_left loss (le_trans (by positivity) hε)
  rw [show n ^ 15 * (n ^ 7 + 1) * (4 * n ^ 6 * (ε / n ^ 30)) = ε * (n ^ 15 * (n ^ 7 + 1) * (4 * n ^ 6) / n ^ 30) by ring] at this
  linarith

end WorstCaseEquivalence

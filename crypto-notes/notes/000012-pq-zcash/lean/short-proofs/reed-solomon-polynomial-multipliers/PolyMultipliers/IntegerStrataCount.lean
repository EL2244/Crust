import PolyMultipliers.CompilerLastRound
import PolyMultipliers.MainStatementBridges
/-! The integer count for one point in each stratum, and the threshold `k` for `r = 0`. -/
open Finset Polynomial
open scoped Classical
namespace PolyMultLevels
lemma int_amgm {t a b : ℕ} (ha : 1 ≤ a) (θ : Fin t → ℕ) (h : ∑ q, θ q ≤ a * t + b) :
    ∏ q, (θ q : ℝ) ≤ a ^ t * ((a + 1) / a) ^ b := by
  have h0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (1 : ℝ) ≤ (a + 1) / a := by rw [le_div_iff₀ h0]; linarith
  have key : ∀ n : ℕ, (n : ℝ) * ((a + 1) / a) ^ a ≤ a * ((a + 1) / a) ^ n := fun n => by
    rcases le_total a n with h | h <;> obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    · have := one_add_mul_le_pow (a := 1 / (a : ℝ)) (le_trans (by norm_num) (one_div_pos.2 h0).le) m
      rw [one_add_div h0.ne', mul_one_div, one_add_div h0.ne', div_le_iff₀' h0] at this
      rw [hm, pow_add, mul_left_comm, mul_comm, Nat.cast_add]
      gcongr
    · have h2 : (0 : ℝ) < a + 1 := by positivity
      have := one_add_mul_le_pow (a := -1 / (a + 1 : ℝ)) (by rw [le_div_iff₀ h2]; linarith) m
      rw [one_add_div h2.ne', add_neg_cancel_right, ← inv_div ((a : ℝ) + 1) a, inv_pow] at this
      have h3 : (a : ℝ) = n + m := by exact_mod_cast hm
      rw [congrArg ((((a : ℝ) + 1) / a) ^ ·) hm, pow_add, mul_left_comm, mul_comm]
      gcongr
      rw [← le_div_iff₀ (by positivity), div_eq_mul_inv (a : ℝ)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this h0.le)
      field_simp
      nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have := prod_le_prod₀ (s := univ) (fun q _ => by positivity) fun q _ => key (θ q)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_fin, prod_pow_eq_pow_sum,
    ← pow_mul] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (by positivity)
  rw [mul_assoc, ← pow_add, add_comm b]
  gcongr

theorem lastRound_integer {B : Type} [Field B] {Dom : Finset B} {t : ℕ} (str : Fin t → Finset Dom)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) {Θ : ℕ} (h : 1 ≤ Θ / t) :
    LastRound (stratified str) Θ
      ((Θ / t : ℕ) ^ t * (((Θ / t : ℕ) + 1) / (Θ / t : ℕ)) ^ (Θ % t) / ∏ q, (#(str q) : ℝ)) := by
  intro T hT
  have e : Pr (fun x => stratified str x ⊆ T) = ∏ q, Pr (fun x : str q => x.1 ∈ T) := by
    rw [← Pr_pi]
    convert Pr_congr (α := ∀ q, str q) fun x => ?_
    simp [stratified, Set.range_subset_iff]
  simp only [e, Pr_mem, prod_div_distrib]
  refine div_le_div_of_nonneg_right (int_amgm h _ ?_) (by positivity)
  rw [Nat.div_add_mod', ← card_biUnion fun i _ j _ hij =>
    (hd hij).mono inter_subset_left inter_subset_left]
  exact (card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)).trans hT

lemma first_round_k {B K W M Ch : Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Fintype M]
    [Fintype Ch] {Dom : Finset B} {s k N : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε : ℝ}
    {z : Ch → Fin s → W → K[X]} (h : FirstRound Off z N (k + 1) (CommonDenom k 0) ε) :
    FirstRound Off z N k (fun U S => CommonDenom k 0 U S ∧ UniqueFrac k 0 U S) ε := by
  intro U₀ h₀ U
  refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) (h U₀ h₀ U)
  exact ⟨hA.eq_or_lt.elim (fun e => (k_points_interpolate e.symm).1) (q g hg S hS), uniqueFrac (by omega)⟩
end PolyMultLevels

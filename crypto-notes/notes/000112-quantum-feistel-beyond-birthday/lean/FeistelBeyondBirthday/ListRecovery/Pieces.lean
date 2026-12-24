import Shared.Probability.Part
import Shared.Probability.LeftoverHash

/-! # Splitting a long list into pieces

Suppose that a set of plaintexts is spread over many entries of some round. Split the entries of another round at random into `K`
pieces. Then each piece of the set is still spread out. So we may delete different entries for each piece, `K` times as many in all,
and still lose few plaintexts. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset Function

variable {V G : Type} [Fintype G] [DecidableEq G] {K : ℕ} [NeZero K]

/-- Two different entries get the same of `K` random colours with probability `1 / K`. -/
theorem pr_same_colour_le {y y' : G} (ne : y ≠ y') : ((unif (G → Fin K)).pr fun c => c y = c y') ≤ 1 / K :=
  (isPart_update y).pr_le fun c => by simp only [update_self, update_of_ne ne.symm, pr_unif_eq, Fintype.card_fin, le_rfl]

/-- Two plaintexts that agree in `b` and in the colour of `a` either agree in `a` or were given the same colour by chance. -/
theorem ex_collision_le (τ : Law V) {a b : V → G} {p p' : ℝ} (spread : ∀ y, τ.pr (b · = y) ≤ p)
    (jointly : ∀ y y', (τ.pr fun x => a x = y ∧ b x = y') ≤ p') :
    ((unif (G → Fin K)).ex fun c => (τ.map fun x => (c (a x), b x)).collision) ≤ p / K + p' := by
  refine (Law.ex_comm _ τ _).trans_le (τ.ex_le_const fun x => (Law.ex_comm _ τ _).trans_le ?_)
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right (spread (b x)) K.cast_nonneg) (jointly (a x) (b x)))
  rw [Law.pr_eq, Law.pr_eq, ← Law.ex_div_const, ← Law.ex_add]
  refine τ.ex_mono fun x' => ?_
  change ((unif (G → Fin K)).pr fun c => (c (a x'), b x') = (c (a x), b x)) ≤ _
  by_cases hb : b x' = b x
  · by_cases ha : a x' = a x
    · simp [ha, hb]
    · simpa [ha, hb] using pr_same_colour_le (K := K) ha
  · simp [hb]

omit [NeZero K] in
/-- By Cauchy–Schwarz, a few values carry little probability if collisions are rare. -/
theorem pr_mem_sq_le (μ : Law (Fin K × G)) (Z : Fin K → Finset G) :
    (μ.pr fun q => q.2 ∈ Z q.1) ^ 2 ≤ (∑ j, (#(Z j) : ℝ)) * μ.collision := by
  have count : #{q : Fin K × G | q.2 ∈ Z q.1} = ∑ j, #(Z j) := by rw [card_filter, Fintype.sum_prod_type]; simp
  rw [Law.pr_eq_sum_support, ← Nat.cast_sum, ← count, Law.collision_eq_sum]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (Nat.cast_le.2 (card_le_card (filter_subset_filter _ (subset_univ _))))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- The entries `a` can be split into `K` pieces so that little is lost when each piece `j` deletes its own entries `Z j` in the two
rounds `b` and `b'`. -/
theorem exists_pieces (K : ℕ) [NeZero K] (τ : Law V) {a b b' : V → G} {p p' : ℝ}
    (spread : ∀ y, τ.pr (b · = y) ≤ p) (spread' : ∀ y, τ.pr (b' · = y) ≤ p)
    (jointly : ∀ y y', (τ.pr fun x => a x = y ∧ b x = y') ≤ p') (jointly' : ∀ y y', (τ.pr fun x => a x = y ∧ b' x = y') ≤ p') :
    ∃ c : G → Fin K, ∀ Z : Fin K → Finset G,
      (τ.pr fun x => b x ∈ Z (c (a x)) ∨ b' x ∈ Z (c (a x))) ^ 2 ≤ 4 * (∑ j, (#(Z j) : ℝ)) * (p / K + p') := by
  obtain ⟨c, hc⟩ := (unif (G → Fin K)).exists_le_ex fun c =>
    (τ.map fun x => (c (a x), b x)).collision + (τ.map fun x => (c (a x), b' x)).collision
  rw [Law.ex_add] at hc
  have rare := hc.trans (add_le_add (ex_collision_le τ spread jointly) (ex_collision_le τ spread' jointly'))
  refine ⟨c, fun Z => (pow_le_pow_left₀ (τ.pr_nonneg _) (τ.pr_or_le _ _) 2).trans ?_⟩
  have first := pr_mem_sq_le (τ.map fun x => (c (a x), b x)) Z
  have second := pr_mem_sq_le (τ.map fun x => (c (a x), b' x)) Z
  simp only [Law.pr_map] at first second
  linarith [mul_le_mul_of_nonneg_left rare (sum_nonneg fun j (_ : j ∈ univ) => (#(Z j)).cast_nonneg),
    sq_nonneg ((τ.pr fun x => b x ∈ Z (c (a x))) - τ.pr fun x => b' x ∈ Z (c (a x)))]

end FeistelBeyondBirthday.ListRecovery

import CliqueToHypergraph.Signs.LikelihoodRatio
import CliqueToHypergraph.Signs.Uncorrelated

/-!
# Filling in a table from scores that were stored in advance

The predictor has to fill in the table without computing any score. For each entry it knows beforehand roughly which
means its signs will have. So it draws many points with those `base` means, and stores a sign of mean `φ y` for each
point `y`. Once it knows the `target` means, it weights the stored signs by the likelihood ratio and averages them.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {U E : Type} [Fintype U] [Fintype E]

/-- There are `K ^ 4` stored points for each entry. -/
abbrev StoredPoint (E : Type) (K : ℕ) := E × Fin (K ^ 4)

/-- The points at which the score is stored. -/
def storedPoints (K : ℕ) (base : E → U → ℝ) : Law (StoredPoint E K → U → Bool) := Law.pi fun k => signs (base k.1)

/-- Each entry gets a sign whose mean is `K` times the average of its votes. -/
def tally (K : ℕ) (votes : StoredPoint E K → Bool) : Law (E → Bool) :=
  signs fun J => (∑ k, sgn (votes (J, k))) / (K : ℝ) ^ 3

open Classical in
/-- The table that we want: the entries to `keep` are scored at the `target` means, and the others are fair. -/
def scoredAt (φ : (U → Bool) → ℝ) (keep : E → Prop) (target : E → U → ℝ) : Law (E → Bool) :=
  signs fun J => if keep J then (signs (target J)).ex φ else 0

open Classical in
/-- The table that we get from the stored `answers`. -/
def fillIn (K : ℕ) (keep : E → Prop) (base target : E → U → ℝ) (points : StoredPoint E K → U → Bool)
    (answers : StoredPoint E K → Bool) : Law (E → Bool) :=
  (signs fun k : StoredPoint E K =>
    if keep k.1 then acceptance K (base k.1) (target k.1) (points k) * sgn (answers k) else 0).bind (tally K)

/-- Tallying independent votes multiplies their mean by `K`. -/
theorem abs_ex_tally_sub_le {K : ℕ} (hK : 0 < K) {m : E → ℝ} (hm : ∀ J, |m J| ≤ 1) {f : (E → Bool) → ℝ}
    (hf : ∀ z, |f z| ≤ 1) :
    |((signs fun k : StoredPoint E K => m k.1).bind (tally K)).ex f - (signs fun J => K * m J).ex f|
      ≤ ∑ _J : E, 1 / (K : ℝ) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [Law.ex_bind, ← Law.ex_const (signs fun k : StoredPoint E K => m k.1) ((signs fun J => K * m J).ex f)]
  refine (Law.abs_ex_sub_le _ fun votes => abs_ex_signs_sub_le _ _ hf).trans ?_
  rw [Law.ex_sum]
  refine sum_le_sum fun J _ => ?_
  have near := uncorrelated_sum_abs_le (signs fun k : StoredPoint E K => m k.1) univ (fun k votes => votes (J, k))
    (b := clip (m J)) (fun k _ => ex_signs_sgn _ _) fun k _ k' _ ne => signs_uncorrelated _ (by simpa using ne)
  have root : √((K : ℝ) ^ 4) = (K : ℝ) ^ 2 := by rw [← Real.sqrt_sq (sq_nonneg (K : ℝ)), ← pow_mul]
  rw [clip_of_abs_le (hm J), card_univ, Fintype.card_fin, Nat.cast_pow, root] at near
  have scale (x : ℝ) : |x / (K : ℝ) ^ 3 - K * m J| = |x - (K : ℝ) ^ 4 * m J| / (K : ℝ) ^ 3 := by
    rw [show x / (K : ℝ) ^ 3 - K * m J = (x - (K : ℝ) ^ 4 * m J) / (K : ℝ) ^ 3 by field_simp, abs_div,
      abs_of_pos (pow_pos hK 3)]
  simp only [scale, Law.ex_div_const]
  exact (div_le_div_of_nonneg_right near (pow_pos hK 3).le).trans_eq (by field_simp)

/-- The table that is filled in is close to the one that we want, if the target means are near the base means. -/
theorem abs_ex_fillIn_sub_le {K : ℕ} (hK : 0 < K) (keep : E → Prop) {base target : E → U → ℝ}
    (hbase : ∀ J u, |base J u| ≤ 1 / 2) (htarget : ∀ J u, |target J u| ≤ 1 / 2) {L : E → ℝ} (hL : ∀ J, 1 ≤ L J)
    (near : ∀ J, keep J → ∏ u, (1 + 2 * (target J u - base J u) ^ 2) ≤ L J)
    {φ : (U → Bool) → ℝ} (hφ : ∀ y, |φ y| ≤ 1) {f : (E → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    |((storedPoints K base).ex fun points => (signs fun k => φ (points k)).ex fun answers =>
        (fillIn K keep base target points answers).ex f) - (scoredAt φ keep target).ex f| ≤ ∑ J, 2 * L J / K := by
  classical
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let vote (J : E) (y : U → Bool) (a : ℝ) : ℝ := if keep J then acceptance K (base J) (target J) y * a else 0
  have bounded (J y) {a : ℝ} (ha : |a| ≤ 1) : |vote J y a| ≤ 1 := by
    simp only [vote]
    split_ifs
    · rw [abs_mul]
      exact mul_le_one₀ (abs_cutoff_le K (prod_nonneg fun u _ =>
        (div_pos (one_add_mul_sgn_pos (htarget J u) _) (one_add_mul_sgn_pos (hbase J u) _)).le)) (abs_nonneg _) ha
    · simp
  let mean (J : E) : ℝ := (signs (base J)).ex fun y => vote J y (φ y)
  -- Over the points and their answers, the votes are independent signs.
  have independent : ((storedPoints K base).bind fun points => (signs fun k => φ (points k)).bind fun answers =>
      signs fun k : StoredPoint E K => vote k.1 (points k) (sgn (answers k))) = signs fun k => mean k.1 := by
    refine Eq.trans (Law.bind_congr _ fun points => ?_)
      (pi_bind_signs (fun k : StoredPoint E K => signs (base k.1)) fun k y _ => bounded k.1 y (hφ y))
    refine (pi_bind_signs (fun k => randomSign (φ (points k))) fun k a _ =>
      bounded k.1 (points k) (abs_sgn a).le).trans (congrArg _ (funext fun k => ?_))
    by_cases h : keep k.1 <;> simp [vote, h, Law.ex_const_mul, clip_of_abs_le (hφ _)]
  have sampling := abs_ex_tally_sub_le hK (m := mean) (fun J => Law.abs_ex_le_const _ fun y => bounded J y (hφ y)) hf
  rw [← independent] at sampling
  refine (abs_sub_le _ _ _).trans ((add_le_add sampling (abs_ex_signs_sub_le _ _ hf)).trans ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum fun J _ => ?_
  have nonneg : 0 ≤ L J := zero_le_one.trans (hL J)
  rw [two_mul, add_div]
  refine add_le_add (div_le_div_of_nonneg_right (hL J) hK'.le) ?_
  by_cases h : keep J
  · simp only [mean, vote, h, ite_true]
    exact (abs_ex_acceptance_sub_le hK (hbase J) (htarget J) hφ (near J h)).trans
      (div_le_div_of_nonneg_left nonneg hK' (by linarith))
  · simpa [mean, vote, h] using div_nonneg nonneg hK'.le

end CliqueToHypergraph

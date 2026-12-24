import SparseSearchToDecision.Covers.Single

/-!
# What a distinguisher loses by rejecting small covers (Lemma 9.1)

The reductions apply to `D` if `D_L` has advantage at least `m b ^ (-L / 2)`. Otherwise we call `D` weak. This file
bounds the advantage of a weak distinguisher, which is Lemma 9.1 read in the contrapositive. The hypergraph has the same
law under the planted and the null distribution, so rejecting a set of hypergraphs changes the advantage by at most the
probability of that set.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

variable {n m k t b L w : ℕ} {model : Positions} {P : Predicate k} {D : Samples n m k → Law F2} {σ β : ℝ}

/-! ## The advantage as a mean over the hypergraph -/

theorem planted_map_fst (A : Law (Tuples n m k)) : (planted A P).map Prod.fst = A := by simp [planted, plantedLocal]

theorem pseudorandomGiven_planted_iff {A : Law (Tuples n m k)} {s : ℕ} {ε : ℝ} :
    PseudorandomGiven (planted A P) s ε ↔ ∀ D, HasCirc D s → labelAdvantage A P (deterministic D) ≤ ε := by
  rw [PseudorandomGiven, planted_map_fst]
  rfl

private theorem abs_pr_sub_pr_le {α : Type} (μ ν : Law α) (E : α → Prop) : |μ.pr E - ν.pr E| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (μ.pr_nonneg E) (μ.pr_le_one E) (ν.pr_nonneg E) (ν.pr_le_one E)

theorem labelAdvantage_le_one (A : Law (Tuples n m k)) : labelAdvantage A P D ≤ 1 := abs_pr_sub_pr_le _ _ _

/-- The advantage of `D` on the hypergraph `G`, with its sign. -/
def advantageAt (P : Predicate k) (D : Samples n m k → Law F2) (G : Tuples n m k) : ℝ :=
  ((unif (Str n)).bind fun x => (Law.pi fun i => P (x ∘ G i)).bind fun y => D (G, y)).pr (· = 1) -
    ((unif (Str m)).bind fun y => D (G, y)).pr (· = 1)

theorem labelAdvantage_eq_abs_ex (A : Law (Tuples n m k)) : labelAdvantage A P D = |A.ex fun G => advantageAt P D G| :=
  congrArg abs (A.ex_sub _ _).symm

theorem advantageAt_rejectCovers (G : Tuples n m k) :
    advantageAt P (rejectCovers t L D) G = ind (GirthAbove t (L + 1) G) * advantageAt P D G := by
  by_cases girth : GirthAbove t (L + 1) G <;> simp [advantageAt, rejectCovers, girth]

/-! ## Weak distinguishers -/

/-- The hypothesis of Theorems 6.1 and 7.1 fails: `D_L` has advantage below `m b ^ (-L / 2)`. -/
def Weak [NeZero n] (model : Positions) (P : Predicate k) (t b L : ℕ) (D : Samples n m k → Law F2) : Prop :=
  labelAdvantage (model.hypergraph n m k) P (rejectCovers t L D) < m * (b : ℝ) ^ (-(L : ℝ) / 2)

namespace Weak
variable [NeZero n]

/-- The advantage that `D` gets from the hypergraphs in `E`, if these are those that `D_L` accepts, up to some
exceptions. -/
theorem advantage_on_le (weak : Weak model P t b L D) {E exception : Tuples n m k → Prop}
    (same : ∀ G, ¬exception G → (E G ↔ GirthAbove t (L + 1) G)) :
    |(model.hypergraph n m k).ex fun G => ind (E G) * advantageAt P D G| ≤
      m * (b : ℝ) ^ (-(L : ℝ) / 2) + (model.hypergraph n m k).pr exception := by
  have pointwise (G : Tuples n m k) :
      |ind (E G) * advantageAt P D G - advantageAt P (rejectCovers t L D) G| ≤ ind (exception G) := by
    rw [advantageAt_rejectCovers, ← sub_mul, abs_mul]
    by_cases h : exception G
    · rw [ind_pos h]
      exact mul_le_one₀ (abs_sub_le_of_nonneg_of_le (ind_nonneg _) (ind_le_one _) (ind_nonneg _) (ind_le_one _))
        (abs_nonneg _) (abs_pr_sub_pr_le _ _ _)
    · simp [same G h, h]
  have difference := (abs_sub_abs_le_abs_sub _ _).trans ((model.hypergraph n m k).abs_ex_sub_le pointwise)
  rw [← labelAdvantage_eq_abs_ex, ex_ind] at difference
  linarith [le_of_lt weak]

/-- If `b ^ (L / 2) ≥ n ^ t`, then a weak distinguisher owes its advantage to the small covers. -/
theorem advantage_le (weak : Weak model P t b L D) (strong : (b : ℝ) ^ (-(L : ℝ) / 2) ≤ (n : ℝ) ^ (-t : ℝ)) :
    labelAdvantage (model.hypergraph n m k) P D ≤ (m : ℝ) ^ 2 / n ^ t +
      (model.hypergraph n m k).pr (HasCover t 1 1) + (model.hypergraph n m k).pr (HasCover t 2 (L + 1)) := by
  have all := weak.advantage_on_le (E := fun _ => True) (exception := HasCover t 1 (L + 1))
    fun G h => by simpa [← not_girthAbove_iff] using h
  simp only [ind_true, one_mul, ← labelAdvantage_eq_abs_ex] at all
  have threshold : m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤ (m : ℝ) ^ 2 / n ^ t := by
    rw [Real.rpow_neg n.cast_nonneg, Real.rpow_natCast] at strong
    rw [div_eq_mul_inv _ ((n : ℝ) ^ t)]
    exact mul_le_mul (mod_cast Nat.le_self_pow two_ne_zero m) strong (Real.rpow_nonneg b.cast_nonneg _) (sq_nonneg _)
  linarith [pr_hasCover_le_add (t := t) (j := 1) (w := L + 1) (model.hypergraph n m k) 1]

/-- Given that the girth is above `w`, only covers with more than `L + 1` tuples enter the bound. -/
theorem advantage_given_girth_le (weak : Weak model P t b L D) (two : 2 ≤ t) (large : 2 * k ^ 2 ≤ n) (le : L + 1 ≤ w)
    (rare : coverRate k t n m w ≤ 1 / 2) :
    labelAdvantage ((model.hypergraph n m k).cond (GirthAbove t w)) P D ≤
      2 * (m * (b : ℝ) ^ (-(L : ℝ) / 2) + coverRate k t n m w ^ (L + 2)) := by
  classical
  have likely : 1 / 2 ≤ (model.hypergraph n m k).pr (GirthAbove t w) := by
    linarith [le_pr_girthAbove (m := m) model two large w]
  have same (G : Tuples n m k) (h : ¬HasCover t (L + 2) w G) : GirthAbove t w G ↔ GirthAbove t (L + 1) G :=
    ⟨fun girth => girth.mono le, fun girth I cover => not_le.1 fun small => h ⟨I, cover, girth I cover, small⟩⟩
  calc labelAdvantage ((model.hypergraph n m k).cond (GirthAbove t w)) P D
      = |(model.hypergraph n m k).ex fun G => ind (GirthAbove t w G) * advantageAt P D G| /
          (model.hypergraph n m k).pr (GirthAbove t w) := by
        rw [labelAdvantage_eq_abs_ex, Law.ex_cond (by linarith), abs_div, abs_of_nonneg (Law.pr_nonneg _ _)]
        simp only [ind_eq_ite, ite_mul, one_mul, zero_mul]
    _ ≤ |(model.hypergraph n m k).ex fun G => ind (GirthAbove t w G) * advantageAt P D G| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_half_pos likely
    _ ≤ _ := by linarith [weak.advantage_on_le same, pr_hasCover_le (m := m) model two large (L + 2) w]

end Weak

/-! ## The three choices of the parameters -/

theorem three_le_of_exponent (one_le : 1 ≤ σ) (below : σ < t / 2) : 3 ≤ t :=
  mod_cast (by linarith : (2 : ℝ) < t)

/-- The reductions in polynomial time take for `b` the least integer above `n ^ β`. -/
def polynomialBase (β : ℝ) (n : ℕ) : ℕ := power n β + 1

theorem polynomialBase_rpow_le {a : ℝ} (pos : 0 < n) (enough : 2 * a ≤ L * β) :
    (polynomialBase β n : ℝ) ^ (-(L : ℝ) / 2) ≤ (n : ℝ) ^ (-a) :=
  calc (polynomialBase β n : ℝ) ^ (-(L : ℝ) / 2) ≤ ((n : ℝ) ^ β) ^ (-(L : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) β) (Nat.lt_succ_floor _).le
          (by linarith [Nat.cast_nonneg (α := ℝ) L])
    _ ≤ (n : ℝ) ^ (-a) := by
        rw [← Real.rpow_mul n.cast_nonneg]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) (by linarith)

/-- **Lemma 9.1(a)**, at one length. For a constant `L`, the advantage is `O(m² / n ^ t)` unless single tuples are
covers. -/
theorem Weak.advantage_le_pairs [NeZero n] (weak : Weak model P t (polynomialBase β n) L D) (two : 2 ≤ t)
    (large : 2 * k ^ 2 ≤ n) (enough : 2 * t ≤ L * β) :
    labelAdvantage (model.hypergraph n m k) P D ≤
      (1 + coverConstant k t * (L + 1) ^ (t - 2)) * (m ^ 2 / n ^ t) + (model.hypergraph n m k).pr (HasCover t 1 1) := by
  have covers := pr_hasCover_le (m := m) model two large 2 (L + 1)
  rw [coverRate_sq, Nat.cast_succ] at covers
  linarith [weak.advantage_le (polynomialBase_rpow_le (NeZero.pos n) enough)]

private theorem eventually_le_mul (a : ℝ) (pos : 0 < β) : ∀ᶠ L : ℕ in atTop, a ≤ L * β :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop a

/-- **Lemma 9.1(a).** For some constant `L`, every weak distinguisher has advantage `O(ε n)`. -/
theorem advantage_le_of_weak {ε : ℕ → ℝ} (three : 3 ≤ t) (β_pos : 0 < β) (overlap : BoundsOverlap model k t σ ε) :
    ∃ L > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ [NeZero n] (P : Predicate k) (D : Samples n (power n σ) k → Law F2),
      Weak model P t (polynomialBase β n) L D → labelAdvantage (hypergraphs k σ model n) P D ≤ C * ε n := by
  obtain ⟨L, L_pos, enough⟩ := ((eventually_gt_atTop 0).and (eventually_le_mul (2 * t) β_pos)).exists
  obtain ⟨C, overlap⟩ := overlap
  refine ⟨L, L_pos, 1 + coverConstant k t * (L + 1) ^ (t - 2) + C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k ^ 2)] with n large _ P D weak
  obtain ⟨pairs, singles⟩ := overlap n large
  have constant_nonneg := coverConstant_nonneg k t
  rw [add_mul _ C]
  exact (weak.advantage_le_pairs (by omega) large enough).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((power_sq_div_le (NeZero.pos n) σ t).trans pairs) (by positivity)) singles)

theorem GirthBound.exists_exponent {w : ℕ → ℕ} (bound : GirthBound t σ w) (three : 3 ≤ t) :
    ∃ δ, (t - 2) * δ < t - 2 * σ ∧ Shared.ExponentAtMost w δ := by
  obtain ⟨-, δ, small, le⟩ := bound
  rw [lt_div_iff₀' (by linarith [show (3 : ℝ) ≤ t from mod_cast three])] at small
  exact ⟨δ, small, fun ε pos => EventuallyLE.trans le (by unfold EventuallyLE; growth)⟩

/-- **Lemma 9.1(b).** For some constant `L`, every weak distinguisher has advantage at most `n ^ -c`, given that the
girth is above any `w` between `L + 1` and `n ^ δ`. -/
theorem advantage_given_girth_le_of_weak {δ : ℝ} (model : Positions) (k : ℕ) (three : 3 ≤ t) (β_pos : 0 < β)
    (small : (t - 2) * δ < t - 2 * σ) (c : ℕ) :
    ∃ L > 0, ∀ w : ℕ → ℕ, Shared.ExponentAtMost w δ → (∀ᶠ n in atTop, L + 1 ≤ w n) →
      ∀ᶠ n in atTop, ∀ [NeZero n] (P : Predicate k) (D : Samples n (power n σ) k → Law F2),
        Weak model P t (polynomialBase β n) L D →
          labelAdvantage ((hypergraphs k σ model).givenGirth t w n) P D ≤ 1 / n ^ c := by
  obtain ⟨a, pos, exponent⟩ := _root_.exists_between (by linarith : 0 < (t - 2 * σ - (t - 2) * δ) / 2)
  obtain ⟨L, L_pos, for_threshold, for_covers⟩ := ((eventually_gt_atTop 0).and
    ((eventually_le_mul (2 * (σ + c + 1)) β_pos).and (eventually_le_mul (c + 1) pos))).exists
  refine ⟨L, L_pos, fun w short above => ?_⟩
  have total : ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) ^ σ * (n : ℝ) ^ (-(σ + c + 1)) + ((n : ℝ) ^ (-a)) ^ (L + 2)) ≤ 1 / n ^ c := by growth
  filter_upwards [eventually_ge_atTop (2 * k ^ 2), above, coverRate_le_const k (by omega) short small one_half_pos,
    coverRate_le_rpow (t := t) k (by omega) σ (-a) short (by linarith), total]
    with n large le rare rate total _ P D weak
  refine (weak.advantage_given_girth_le (by omega) large le rare).trans (le_trans ?_ total)
  gcongr 2 * (?_ * ?_ + ?_ ^ _)
  · exact power_le n σ
  · exact polynomialBase_rpow_le (NeZero.pos n) for_threshold
  · exact coverRate_nonneg ..

theorem two_rpow_neg_half (r : ℕ) : ((2 : ℕ) : ℝ) ^ (-((4 * r : ℕ) : ℝ) / 2) = (1 / 2 ^ r) ^ 2 := by
  rw [show -((4 * r : ℕ) : ℝ) / 2 = -(r * 2 : ℕ) by push_cast; ring, Real.rpow_neg (Nat.cast_nonneg 2),
    Real.rpow_natCast, pow_mul, Nat.cast_ofNat, one_div, inv_pow]

/-- **Lemma 9.1(c).** Let `r = ⌈n ^ δ⌉`, `b = 2` and `L = 4 r`. Given that the girth is above `r log n`, every weak
distinguisher has advantage at most `2 ^ -r`. -/
theorem subexponential_advantage_le_of_weak {δ : ℝ} (model : Positions) (k : ℕ) (three : 3 ≤ t) (δ_pos : 0 < δ)
    (small : (t - 2) * δ < t - 2 * σ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (P : Predicate k) (D : Samples n (power n σ) k → Law F2),
      Weak model P t 2 (4 * ⌈(n : ℝ) ^ δ⌉₊) D →
        labelAdvantage ((hypergraphs k σ model n).cond (GirthAbove t (⌈(n : ℝ) ^ δ⌉₊ * Nat.log 2 n))) P D ≤
          1 / 2 ^ ⌈(n : ℝ) ^ δ⌉₊ := by
  have girth := (Shared.ExponentAtMost.id.ceil_rpow zero_le_one δ_pos).mul_small Shared.ExponentAtMost.id.log
  rw [mul_one] at girth
  have few : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ σ ≤ 2 ^ ⌈(n : ℝ) ^ δ⌉₊ := by growth
  filter_upwards [eventually_ge_atTop (2 * k ^ 2), eventually_ge_atTop (2 ^ 5),
    coverRate_le_const k (by omega) girth small one_half_pos, few] with n large five rare few _ P D weak
  replace few : 4 * (power n σ : ℝ) ≤ 2 ^ ⌈(n : ℝ) ^ δ⌉₊ := by linarith [power_le n σ]
  have r_pos : 0 < ⌈(n : ℝ) ^ δ⌉₊ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos n)) δ)
  generalize ⌈(n : ℝ) ^ δ⌉₊ = r at r_pos rare few weak
  have le : 4 * r + 1 ≤ r * Nat.log 2 n := by linarith [Nat.mul_le_mul_left r (Nat.le_log_of_pow_le one_lt_two five)]
  have threshold : 4 * (power n σ * (1 / 2 ^ r : ℝ) ^ 2) ≤ 1 / 2 ^ r :=
    calc _ = 4 * (power n σ : ℝ) / 2 ^ r * (1 / 2 ^ r) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 few)
  have covers : coverRate k t n (power n σ) (r * Nat.log 2 n) ^ (4 * r + 2) ≤ 1 / 2 ^ r * (1 / 4) :=
    calc _ ≤ (1 / 2 : ℝ) ^ (4 * r + 2) := pow_le_pow_left₀ (coverRate_nonneg ..) rare _
      _ ≤ (1 / 2) ^ (r + 2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_add, one_div_pow]; norm_num
  refine (weak.advantage_given_girth_le (by omega) large le rare).trans ?_
  rw [two_rpow_neg_half]
  linarith

end SparseSearchToDecision

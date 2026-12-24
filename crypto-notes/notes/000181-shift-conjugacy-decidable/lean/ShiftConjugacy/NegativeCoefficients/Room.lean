import ShiftConjugacy.NegativeCoefficients.Doubling
/-!
How much can be subtracted. The paths that circle at a hub with loops g are counted by g*. If the loops have norm at
least 1, there are about r^(-k) such paths of length k, or more, and these outnumber the terms of any series of small
norm (Lemma 6.2). The paper finds the growth of g* from the zeros of 1 - g. Here the equation g* = 1 + g g* gives it by
induction.

The second half of the file defines the pair (Y, Z) that forbids the paths which enter the hub, circle there and leave.
-/
namespace ShiftConjugacy.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {f g : Series} {a k : ℕ}

/-! ## Counting strings of loops -/

theorem mul_geomSeries_le (hg : Edges g) : g * geomSeries g ≤ geomSeries g :=
  (le_add_of_nonneg_left zero_le_one).trans (geomSeries_eq hg.const).ge

/-- Loops of every length from a to 2a - 1 can be strung together into a path of any length k ≥ a. -/
theorem one_le_coeff_geomSeries (hg : Edges g) (ha : 1 ≤ a) (loops : ∀ k, a ≤ k → k < 2 * a → 1 ≤ coeff k g)
    (hk : a ≤ k) : 1 ≤ coeff k (geomSeries g) := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  by_cases short : k < 2 * a
  · exact (loops k hk short).trans (le_geomSeries hg.nonneg hg.const k)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc 1 ≤ coeff a g * coeff j (geomSeries g) :=
      one_le_mul_of_one_le_of_one_le (loops a le_rfl (by omega)) (ih j (by omega) (by omega))
    _ ≤ coeff (a + j) (g * geomSeries g) := le_coeff_mul hg.nonneg (geomSeries_nonneg hg.nonneg) a j
    _ ≤ coeff (a + j) (geomSeries g) := mul_geomSeries_le hg _

variable [Radius]

/-- If the loops have total weight at least 1, the weight of the paths of length k stays away from 0. Sort these paths
by their first loop. -/
theorem weight_geomSeries (hg : Edges g) (paths : ∀ k, a ≤ k → 1 ≤ coeff k (geomSeries g)) {K : ℕ}
    (heavy : 1 ≤ ∑ i ∈ range K, ‖coeff i g‖ * r ^ i) (hk : a ≤ k) :
    r ^ (a + K) ≤ ((coeff k (geomSeries g) : ℤ) : ℝ) * r ^ k := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  by_cases short : k ≤ a + K
  · exact (r_pow_anti short).trans (le_mul_of_one_le_left (r_pow_pos k).le (by exact_mod_cast paths k hk))
  have first_loop : ∑ i ∈ range K, coeff i g * coeff (k - i) (geomSeries g) ≤ coeff k (geomSeries g) := by
    refine le_trans ?_ (mul_geomSeries_le hg k)
    rw [coeff_mul_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
      mul_nonneg (coeff_nonneg hg.nonneg _) (coeff_nonneg (geomSeries_nonneg hg.nonneg) _)
  calc r ^ (a + K) ≤ (∑ i ∈ range K, ‖coeff i g‖ * r ^ i) * r ^ (a + K) := le_mul_of_one_le_left (r_pow_pos _).le heavy
    _ ≤ ((∑ i ∈ range K, coeff i g * coeff (k - i) (geomSeries g) : ℤ) : ℝ) * r ^ k := by
      rw [Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · simp [hg.const]
      refine (mul_le_mul_of_nonneg_left (ih (k - i) (by omega) (by omega)) (term_nonneg _ _)).trans_eq ?_
      rw [norm_coeff hg.nonneg, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega), Int.cast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Int.cast_le.2 first_loop) (r_pow_pos k).le

/-- Such a lower bound beats every small series, which has no short terms because its coefficients are integers. -/
theorem le_of_positivePartLE {s x : Series} {n : ℕ} (hs : 0 ≤ s)
    (large : ∀ k, a ≤ k → r ^ a ≤ ((coeff k s : ℤ) : ℝ) * r ^ k) (small : PositivePartLE x (r ^ a * r ^ n)) :
    x ≤ X ^ n * s := fun k => by
  rcases le_or_gt (coeff k x) 0 with nonpos | pos
  · exact nonpos.trans (coeff_nonneg (mul_nonneg (X_pow_nonneg n) hs) k)
  have long : a + n ≤ k := le_of_r_pow_le <| by
    rw [pow_add]; exact (le_mul_of_one_le_left (r_pow_pos k).le (by exact_mod_cast pos)).trans (small k)
  have weights := (small k).trans (mul_le_mul_of_nonneg_right (large (k - n) (by omega)) (r_pow_pos n).le)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at weights
  rw [coeff_X_pow_mul', ite_eq_left (by omega)]
  exact_mod_cast le_of_mul_le_mul_right weights (r_pow_pos k)

/-- Loops `g` among the first returns `f`, whose paths g* outnumber the terms of every series of norm at most `γ`. Two
more first returns of length `p` are set aside, as the hub's entrance and exit to itself. -/
structure Room (f : Series) where
  g : Series
  γ : ℝ
  p : ℕ
  edges : Edges g
  pos : 0 < γ
  lt_one : γ < 1
  p_pos : 1 ≤ p
  const : constantCoeff f = 0
  le : g + 2 * X ^ p ≤ f
  absorbs : ∀ x n, PositivePartLE x (γ * r ^ n) → x ≤ X ^ n * geomSeries g

/-- **Lemma 6.2.** There is room if the first returns have growing coefficients and norm greater than 1. A long
truncation of them will do. -/
theorem exists_room (hf : 0 ≤ f) (h0 : constantCoeff f = 0) (hg : Grows f) (hb : ¬ NormLE f 1) : Nonempty (Room f) := by
  obtain ⟨a, two⟩ := eventually_atTop.1 (hg.eventually_ge_atTop 2)
  have a_pos : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simpa [h0] using two 0 le_rfl)
  obtain ⟨K, heavy⟩ := not_forall.1 hb
  let p := 2 * a + K
  have edges : Edges (truncate p f) := ⟨truncate_mem_polys _ _, truncate_nonneg hf _, const_truncate _ h0⟩
  have paths (k) : a ≤ k → 1 ≤ coeff k (geomSeries (truncate p f)) :=
    one_le_coeff_geomSeries edges a_pos fun k hk _ => by
      rw [coeff_truncate, ite_eq_left (by omega)]; exact one_le_two.trans (two k hk)
  have heavy : 1 ≤ ∑ i ∈ range K, ‖coeff i (truncate p f)‖ * r ^ i := (not_le.1 heavy).le.trans_eq <|
    sum_congr rfl fun i hi => by rw [coeff_truncate, ite_eq_left (by have := Finset.mem_range.1 hi; omega)]
  have spare : truncate p f + 2 * X ^ p ≤ f := fun k => by
    have := two k; have := coeff_nonneg hf k
    simp only [two_mul, map_add, coeff_truncate, coeff_X_pow]
    split_ifs <;> omega
  exact ⟨{
    g := truncate p f, γ := r ^ (a + K), p, edges, pos := r_pow_pos _, p_pos := by omega, const := h0, le := spare
    lt_one := pow_lt_one₀ Radius.pos.le Radius.lt_one (by omega)
    absorbs := fun _ _ => le_of_positivePartLE (geomSeries_nonneg edges.nonneg) fun _ _ =>
      weight_geomSeries edges paths heavy (by omega) }⟩

/-! ## The pair (Y, Z) -/

namespace Room
variable (P : Room f)

/-- The paths of fewer than `n` loops. -/
def geomSum (n : ℕ) : Series := ∑ i ∈ range n, P.g ^ i

theorem geomSum_nonneg (n : ℕ) : 0 ≤ P.geomSum n := sum_nonneg fun i _ => pow_nonneg P.edges.nonneg i

theorem absorbs_geomSum {x : Series} {m : ℕ} (hx : x ∈ polys) (h : PositivePartLE x (P.γ * r ^ m)) :
    ∀ᶠ n in atTop, x ≤ X ^ m * P.geomSum n := by
  filter_upwards [truncate_eq_self hx] with n hn k
  by_cases hk : k < n
  · rw [← coeff_congr (x := X ^ m * geomSeries P.g) (y := X ^ m * P.geomSum n)
      (by rw [← mul_sub]; exact (dvd_geomSeries_sub P.edges.const n).mul_left _) hk]
    exact P.absorbs x m h k
  · rw [← hn, coeff_truncate, ite_eq_right hk]; exact coeff_nonneg (mul_nonneg (X_pow_nonneg m) (P.geomSum_nonneg n)) k

/-- The loops at the hub and the exits from it. The exit to the satellite j has length `m j`. -/
def Z (m : ι → ℕ) : SeriesMatrix (Option ι) := bordered (P.g + X ^ P.p) (fun j => X ^ m j) 0 0

/-- The entrances to the hub, followed by fewer than `n` loops. -/
def Y (m : ι → ℕ) (n : ℕ) : SeriesMatrix (Option ι) :=
  bordered (X ^ P.p * P.geomSum n) 0 (fun i => X ^ m i * P.geomSum n) 0

theorem Y_zero (m : ι → ℕ) : P.Y m 0 = 0 := Matrix.ext (by rintro (_ | i) (_ | j) <;> simp [Y, geomSum])

/-- The pair is suitable if every negative edge is matched by a path that enters the hub, circles there and leaves. The
four conditions are the four blocks of the inequality G ≥ F - t^(2m) g* J that defines the paper's set Ω. -/
theorem suitable {D : Hub ι} {m m' : ι → ℕ} {n : ℕ} (hD : D.IsPolynomial) (hA : Acyclic D.mat)
    (hm : ∀ j, 1 ≤ m j) (hm' : ∀ j, 1 ≤ m' j)
    (loops : P.g + 2 * X ^ P.p - D.h ≤ X ^ (P.p + P.p) * P.geomSum n)
    (exits : ∀ j, X ^ m j - D.a j ≤ X ^ (P.p + m j) * P.geomSum n)
    (entrances : ∀ i, X ^ m' i - D.b i ≤ X ^ (P.p + m' i) * P.geomSum n)
    (satellites : ∀ i j, (D.W - 1) i j ≤ X ^ (m' i + m j) * P.geomSum n) :
    Suitable D.mat (P.Y m' n) (P.Z m) := by
  have entrance {k : ℕ} (hk : 1 ≤ k) : Edges (X ^ k * P.geomSum n) :=
    (edges_X_pow hk).mul_right (sum_mem fun i _ => pow_mem P.edges.mem i) (P.geomSum_nonneg n)
  have y : ∀ i j, Edges (P.Y m' n i j) := (forall_bordered Edges).2
    ⟨entrance P.p_pos, fun _ => .zero, fun i => entrance (hm' i), fun _ _ => .zero⟩
  have z : ∀ i j, Edges (P.Z m i j) := (forall_bordered Edges).2
    ⟨P.edges.add (edges_X_pow P.p_pos), fun j => edges_X_pow (hm j), fun _ => .zero, fun _ _ => .zero⟩
  refine ⟨hD.mat, hA, y, z, ?_⟩
  -- Each block of T is the slack in one condition. The column of the hub also has the paths of exactly n loops.
  have e : P.geomSum n * (1 - P.g) = 1 - P.g ^ n := geom_sum_mul_neg _ _
  have long (k) := mul_nonneg (X_pow_nonneg k) (pow_nonneg P.edges.nonneg n)
  simp only [Y, Z, Hub.mat, ← bordered_one, bordered_sub, bordered_mul]
  refine (forall_bordered (0 ≤ ·)).2
    ⟨(add_nonneg (sub_nonneg.2 loops) (long P.p)).trans_eq ?_, fun j => (sub_nonneg.2 (exits j)).trans_eq ?_,
      fun i => (add_nonneg (sub_nonneg.2 (entrances i)) (long (m' i))).trans_eq ?_,
      fun i j => (sub_nonneg.2 (satellites i j)).trans_eq ?_⟩
  · simp; linear_combination X ^ P.p * e
  · simp; ring
  · simp; linear_combination X ^ m' i * e
  · simp [vecMulVec_apply]; ring

end Room

end
end ShiftConjugacy.Signed

import PolynomialFactoring.Mixing.Signs

/-!
# A correlated quadruple of points (the first half of Lemma 12.2)

The matrix of signs has a correlated quadruple of rank three. However it is split into two pairs, the many pairs that
correlate with the second must also correlate with each other. This is what lets one speak of the sum of a pair.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω : Type} [Fintype Ω] (M : Coloring Ω)

local notation "ν" => grain Ω

/-- The pairs `p` and `q`, and some third pair, satisfy the hypotheses of Corollary 11.7. -/
def HasThirdPair (p q : Ω × Ω) : Prop :=
  ∃ v : Ω × Ω, M.rank v = 2 ∧ M.rank (q, v) = 3 ∧ M.rk p v = 1 ∧ M.rk p (q, v) = 1

/-- Four points that behave like a solution of `a + x + y + z = 0`. -/
structure IsQuadruple (a x y z : Ω) : Prop where
  rank_eq : M.rank (a, x, y, z) = 3
  determined : M.Determines (x, y, z) a ∧ M.Determines (a, y, z) x ∧ M.Determines (a, x, z) y ∧ M.Determines (a, x, y) z
  first : M.HasThirdPair (a, z) (x, y)
  second : M.HasThirdPair (a, y) (x, z)

variable {M} {g : Ω → Ω → ℝ} {p q : Ω × Ω}

/-- The bias is an inner product of vectors of length at most one, and this is the Cauchy–Schwarz inequality. -/
theorem Quasirandom.sq_sum_bias_le (hg : M.Quasirandom g) (T : Finset (Ω × Ω)) (q : Ω × Ω) :
    (∑ v ∈ T, bias g v q) ^ 2 ≤ ∑ v ∈ T, ∑ v' ∈ T, bias g v v' := by
  let f (v : Ω × Ω) (x : Ω) : ℝ := g x v.1 * g x v.2
  have inner (v v' : Ω × Ω) : ∑ x, f v x * f v' x = size Ω * bias g v v' := sum_eq_size_mul_mean _
  have length : ∑ x, f q x ^ 2 ≤ size Ω * 1 :=
    sum_le_size_mul fun x => (sq_le_one_iff_abs_le_one _).2 (abs_mul_le_one (hg.abs_le _ _) (hg.abs_le _ _))
  have cauchy := (sum_mul_sq_le_sq_mul_sq univ (fun x => ∑ v ∈ T, f v x) (f q)).trans
    (mul_le_mul_of_nonneg_left length (sum_nonneg fun _ _ => sq_nonneg _))
  have left : ∑ x, (∑ v ∈ T, f v x) * f q x = size Ω * ∑ v ∈ T, bias g v q := by
    simp only [sum_mul, mul_sum, ← inner]
    exact sum_comm
  have right : ∑ x, (∑ v ∈ T, f v x) ^ 2 = size Ω * ∑ v ∈ T, ∑ v' ∈ T, bias g v v' := by
    simp only [sq]
    rw [inner_sum_sum]
    simp only [inner, mul_sum]
  rw [left, right] at cauchy
  exact le_of_mul_le_mul_right (by linarith only [cauchy]) (pow_pos M.size_pos 2)

/-- If many pairs all correlate with one pair, then two of them correlate with each other, a little more weakly. -/
theorem Quasirandom.exists_correlated_pairs (hg : M.Quasirandom g) {T : Finset (Ω × Ω)} (many : ν ^ 7 ≤ #T)
    (correlated : Correlated g p q) (constant : ∀ v ∈ T, bias g v q = bias g p q) :
    ∃ v ∈ T, ∃ v' ∈ T, v ≠ v' ∧ 1 < ν ^ 9 * |bias g v v'| := by
  by_contra none
  have := M.grain_pos
  have pos : (0 : ℝ) < #T := (pow_pos M.grain_pos 7).trans_le many
  have lower := hg.sq_sum_bias_le T q
  rw [sum_congr rfl constant, sum_const, nsmul_eq_mul] at lower
  have upper : ν ^ 9 * ∑ v ∈ T, ∑ v' ∈ T, bias g v v' ≤ #T * (ν ^ 9 + #T) := by
    simp only [mul_sum]
    refine sum_le_card_mul fun v hv =>
      (sum_le_sum (g := fun v' => (if v = v' then ν ^ 9 else 0) + 1) fun v' hv' => ?_).trans_eq
        (by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hv, sum_const, nsmul_eq_mul, mul_one])
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_pos M.grain_pos 9).le).trans ?_
    split_ifs with same
    · linarith only [mul_le_mul_of_nonneg_left (hg.abs_bias_le v v') (pow_pos M.grain_pos 9).le]
    · exact (not_lt.1 fun h => none ⟨v, hv, v', hv', same, h⟩).trans_eq (zero_add 1).symm
  have square : 1 ≤ ν ^ 6 * bias g p q ^ 2 := by
    rw [← sq_abs]
    linarith only [pow_le_pow_left₀ zero_le_one (LT.lt.le correlated) 2]
  -- So `ν ^ 3 * #T ≤ ν ^ 9 + #T`, which fails for so large a set.
  have few : ν ^ 3 * #T ≤ ν ^ 9 + #T := le_of_mul_le_mul_right (by
    linarith only [upper, mul_le_mul_of_nonneg_left lower (pow_pos M.grain_pos 9).le,
      mul_le_mul_of_nonneg_left square (by positivity : 0 ≤ ν ^ 3 * (#T : ℝ) ^ 2)]) pos
  linarith only [few, pos, pow_pos M.grain_pos 9, mul_le_mul_of_nonneg_right (M.mul_grain_pow_le 0 3) pos.le,
    mul_le_mul_of_nonneg_left many (pow_pos M.grain_pos 3).le, M.mul_grain_pow_le 9 10]

/-- The third pair is a conjugate of `p` over `q` that correlates with `p`. -/
theorem Quasirandom.hasThirdPair (hg : M.Quasirandom g) (correlated : Correlated g p q) (three : M.rank (p, q) = 3) :
    M.HasThirdPair p q := by
  obtain ⟨_, _, _, _⟩ :=
    hg.determines_fourth (a := p.1) (b := p.2) (c := q.1) (d := q.2) (M.one_lt_of_correlated correlated)
  have two : M.rank p = 2 := by ranks only [three, M.rk_point_le q.1 p, M.rk_point_le p.1 p.2, M.rk_point_le p.2 ()]
  have one : M.rk p q = 1 := by ranks only [three, M.rk_point_le p.1 q, M.rk_point_le q.1 q.2, M.rk_point_le q.2 ()]
  have biases : M.Invariant () fun i : (Ω × Ω) × Ω × Ω => bias g i.1 i.2 := by
    simp only [bias, mean_eq]
    invariant [hg.invariant]
  have many : ν ^ 7 ≤ #(M.tp p q) := by
    linarith only [grain_pow_le_card_tp one, M.mul_grain_pow_le 7 59, pow_pos M.grain_pos 7]
  obtain ⟨u, hu, u', hu', ne, heavy⟩ := hg.exists_correlated_pairs many correlated fun v hv =>
    biases.eq_of_same (mem_tp.1 hv).symm
  -- Since the pairs form one type, the first of the two may be taken to be `p`.
  obtain ⟨v, same⟩ := (mem_tp.1 hu).symm.extend u'
  have alike : M.Same (p, q) (v, q) := (mem_tp.1 hu').trans (by rearrange same)
  have generic := alike.rk_eq_one one (by rintro rfl; exact ne (Same.eq (M := M) (a := p) (by rearrange same.symm)))
  rw [show bias g u u' = bias g p v from biases.eq_of_same (a := (u, u')) (a' := (p, v)) (by rearrange same)] at heavy
  have first := (hg.determines_fourth (a := p.1) (b := p.2) (c := v.1) (d := v.2) heavy).1
  have line : M.rank v = 2 := (show M.Same p v by rearrange alike).rank_eq.symm.trans two
  have plane : M.rank (v, q) = 3 := alike.rank_eq.symm.trans three
  have free : M.rk p (q, v) = 1 := by ranks only [three, plane, generic]
  exact ⟨v, line, by ranks only [plane], by ranks only [free, M.rk_point_le p.2 v], free⟩

/-- A coloring that has not told all its points apart has a quadruple. -/
theorem exists_quadruple (deep : 2 * rounds Ω ≤ M.depth) {o : Ω} (h : M.rank o = 1) :
    ∃ a x y z, M.IsQuadruple a x y z := by
  obtain ⟨g, y₀, u₀, hg, two, edge⟩ := exists_quasirandom deep h
  obtain ⟨⟨a, z⟩, ⟨x, y⟩, correlated, three⟩ := hg.exists_correlated (by omega) two edge
  obtain ⟨_, _, _, _⟩ := hg.determines_fourth (M.one_lt_of_correlated correlated)
  have rank : M.rank (a, x, y, z) = 3 := by
    ranks only [three, M.rk_point_le x (y, z), M.rk_point_le y z, M.rk_point_le z ()]
  have swap : bias g (a, y) (x, z) = bias g (a, z) (x, y) := expect_congr rfl fun _ _ => by ring
  exact ⟨a, x, y, z, rank, ⟨by determined, by determined, by determined, by determined⟩,
    hg.hasThirdPair correlated (by ranks only [rank]),
    hg.hasThirdPair (by rwa [Correlated, swap]) (by ranks only [rank])⟩

end PolynomialFactoring.Coloring

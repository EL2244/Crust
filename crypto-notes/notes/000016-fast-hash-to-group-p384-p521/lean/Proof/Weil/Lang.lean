import Proof.Weil.Divisor
import Proof.Weil.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree

/-! # The map `Q ↦ Frobenius Q - Q` -/
namespace HashToGroup.Proof.Weil.Data
open NistP Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K] [IsAlgClosed K] (d : Data K p)

/-- The numerator of `x(Frobenius Q - Q) - t` over `(x^p - x)^2`. -/
noncomputable def Phi (t : K) : K[X] :=
  (X ^ (p + 1) + C d.a) * (X ^ p + X) + C (2 * d.b) + C 2 * d.g ^ ((p + 1) / 2) - C t * (X ^ p - X) ^ 2

include d in
theorem p_odd : ∃ n, p = 2 * n + 3 := by
  have h := d.three_lt
  rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | h2
  · omega
  · exact ⟨(p - 3) / 2, by omega⟩

theorem eval_g (x : K) : d.g.eval x = x ^ 3 + d.a * x + d.b := by simp [g]

theorem eval_Phi (t x : K) : (d.Phi t).eval x =
    (x ^ (p + 1) + d.a) * (x ^ p + x) + 2 * d.b + 2 * (x ^ 3 + d.a * x + d.b) ^ ((p + 1) / 2)
      - t * (x ^ p - x) ^ 2 := by
  simp [Phi, g]

theorem isAff_fr {Q : d.P} {x y : K} (hQ : IsAff Q x y) : IsAff (d.fr Q) (x ^ p) (y ^ p) :=
  isAff_mapFun (frobenius K p) d.ha d.hb hQ

theorem lang_x {Q : d.P} {x y : K} (hQ : IsAff Q x y) (hx : x ^ p ≠ x) (t : K) :
    ∃ x' y', IsAff (d.fr Q - Q) x' y' ∧ (x' - t) * (x ^ p - x) ^ 2 = (d.Phi t).eval x := by
  have h1 := d.isAff_fr hQ
  have hne : x ^ p - x ≠ 0 := sub_ne_zero.2 hx
  have hl : (y ^ p + y) / (x ^ p - x) * (x ^ p - x) = y ^ p - -y := by
    rw [div_mul_cancel₀ _ hne]; ring
  have h := h1.add hQ.neg hx hl
  rw [← sub_eq_add_neg] at h
  refine ⟨_, _, h, ?_⟩
  obtain ⟨n, hn⟩ := d.p_odd
  have hk : (p + 1) / 2 = n + 2 := by omega
  have e1 := hQ.eqn
  have e2 := h1.eqn
  have e3 : (x ^ 3 + d.a * x + d.b) ^ (n + 2) = y ^ p * y := by
    rw [← e1, ← pow_mul, ← pow_succ]; congr 1; omega
  rw [eval_Phi, hk, e3, pow_succ x p]
  generalize (y ^ p + y) / (x ^ p - x) = l at hl ⊢
  generalize x ^ p = X1 at *
  generalize y ^ p = Y1 at *
  linear_combination (l * (X1 - x) + Y1 + y) * hl + e1 + e2

theorem natDegree_g : d.g.natDegree = 3 := by
  unfold g; compute_degree!

theorem natDegree_Phi (t : K) : (d.Phi t).natDegree = 2 * p + 1 := by
  obtain ⟨n, hn⟩ := d.p_odd
  have e : d.Phi t = X ^ (2 * p + 1) + (X ^ (p + 2) + C d.a * X ^ p + C d.a * X + C (2 * d.b)
      + C 2 * d.g ^ ((p + 1) / 2) - C t * (X ^ p - X) ^ 2) := by
    unfold Phi; ring
  have hX : (X ^ p - X : K[X]).natDegree ≤ p :=
    (natDegree_sub_le _ _).trans (by simp; omega)
  have hR : (X ^ (p + 2) + C d.a * X ^ p + C d.a * X + C (2 * d.b)
      + C 2 * d.g ^ ((p + 1) / 2) - C t * (X ^ p - X) ^ 2 : K[X]).natDegree ≤ 2 * p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_) ?_
      · rw [natDegree_X_pow]; omega
      · refine (natDegree_C_mul_le _ _).trans ?_; rw [natDegree_X_pow]; omega
      · refine (natDegree_C_mul_le _ _).trans ?_; rw [natDegree_X]; omega
      · rw [natDegree_C]; omega
      · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
        rw [natDegree_g]; omega
    · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_); omega
  rw [e, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]; omega

omit [DecidableEq K] [IsAlgClosed K] in
theorem deriv_two (F G : K[X]) (hF : derivative F = 0) (a b t : K) (n : ℕ) :
    derivative (derivative ((F * X + C a) * (F + X) + C b + C 2 * G ^ (n + 2) - C t * (F - X) ^ 2)) =
      C 2 * F + C 2 * C ((n : K) + 2) * (C ((n : K) + 1) * G ^ n * derivative G ^ 2
        + G ^ (n + 1) * derivative (derivative G)) - C 2 * C t := by
  have h1 : derivative (G ^ (n + 2)) = C ((n : K) + 2) * G ^ (n + 1) * derivative G := by
    rw [derivative_pow_succ]; push_cast; congr 3; ring
  have h2 : derivative (G ^ (n + 1)) = C ((n : K) + 1) * G ^ n * derivative G := derivative_pow_succ G n
  have h3 : (C 2 : K[X]) = 2 := rfl
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X, hF, h1, h2, pow_two,
    derivative_one, derivative_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul]
  rw [h3]; ring

theorem eval_deriv_two (t x : K) {n : ℕ} (hn : p = 2 * n + 3) :
    (derivative (derivative (d.Phi t))).eval x =
      2 * x ^ p + 2 * ((n : K) + 2) * (((n : K) + 1) * (x ^ 3 + d.a * x + d.b) ^ n * (3 * x ^ 2 + d.a) ^ 2
        + (x ^ 3 + d.a * x + d.b) ^ (n + 1) * (6 * x)) - 2 * t := by
  have hk : (p + 1) / 2 = n + 2 := by omega
  have hF : derivative (X ^ p : K[X]) = 0 := by
    rw [derivative_X_pow, CharP.cast_eq_zero K p]; simp
  have hg1 : derivative d.g = C 3 * X ^ 2 + C d.a := by
    simp [g]; rw [← C_1, ← C_add]; norm_num
  have hg2 : derivative (derivative d.g) = C 6 * X := by
    rw [hg1]; simp [← mul_assoc]
    rw [← C_1, ← C_add, ← C_mul]; norm_num
  unfold Phi
  rw [hk, pow_succ X p, deriv_two _ _ hF, hg2, hg1]
  simp [g]

theorem exists_pt (x : K) : ∃ (y : K) (Q : d.P), IsAff Q x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + d.a * x + d.b) (n := 2) (by norm_num)
  exact ⟨y, _, d.nonsingular_of_eq hy, rfl⟩

theorem of_x_eq {P Q : d.P} {x y y' : K} (hP : IsAff P x y) (h : IsAff (d.fr Q - Q) x y') :
    ∃ Q, d.fr Q - Q = P := by
  rcases (h.x_eq_iff hP).1 rfl with e | e
  · exact ⟨Q, e⟩
  · refine ⟨-Q, ?_⟩
    have : d.fr (-Q) = -d.fr Q := d.frHom.map_neg Q
    rw [this, ← neg_neg P, ← e]; abel

theorem lang_surjective (P : d.P) : ∃ Q, d.fr Q - Q = P := by
  by_cases h0 : P = 0
  · exact ⟨0, by rw [h0]; exact sub_self _⟩
  obtain ⟨t, y0, hP⟩ := exists_isAff h0
  by_contra hno
  obtain ⟨n, hn⟩ := d.p_odd
  have hk : (p + 1) / 2 = n + 2 := by omega
  have h2 := d.two_ne
  have hne : d.Phi t ≠ 0 := by
    intro h; have := d.natDegree_Phi t; rw [h] at this; simp at this
  have hfix : ∀ x, (d.Phi t).eval x = 0 → x ^ p = x := by
    intro x hx
    by_contra hx'
    obtain ⟨y, Q, hQ⟩ := d.exists_pt x
    obtain ⟨x', y', h, e⟩ := d.lang_x hQ hx' t
    rw [hx] at e
    have : x' = t := by
      rcases mul_eq_zero.1 e with e | e
      · exact sub_eq_zero.1 e
      · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e)) hx'
    exact hno (d.of_x_eq hP (this ▸ h))
  have hmult : ∀ x, (d.Phi t).rootMultiplicity x ≤ 2 := by
    intro x
    by_contra hm
    have hm : 2 < (d.Phi t).rootMultiplicity x := not_le.1 hm
    have r0 : (d.Phi t).eval x = 0 := isRoot_iterate_derivative_of_lt_rootMultiplicity (n := 0) (lt_trans (by norm_num) hm)
    have r2 : (derivative (derivative (d.Phi t))).eval x = 0 :=
      isRoot_iterate_derivative_of_lt_rootMultiplicity (n := 2) hm
    have hx := hfix x r0
    have hg := d.noroot x hx
    obtain ⟨y, Q, hQ⟩ := d.exists_pt x
    have e1 := hQ.eqn
    rw [eval_Phi, hk, pow_succ x p, hx] at r0
    rw [d.eval_deriv_two t x hn, hx] at r2
    have hp0 : 2 * (n : K) + 3 = 0 := by
      have := CharP.cast_eq_zero K p
      rw [hn] at this; push_cast at this; exact this
    have hy : y ≠ 0 := by
      intro h; apply hg; rw [← e1, h]; ring
    have hyp : y ^ p = (x ^ 3 + d.a * x + d.b) ^ (n + 1) * y := by
      rw [← e1, ← pow_mul, ← pow_succ]; exact congrArg _ (by omega)
    generalize hG : x ^ 3 + d.a * x + d.b = G at r0 r2 hg e1 hyp
    have hpow : G ^ n * G = -1 := by
      have : 2 * G * (G ^ n * G + 1) = 0 := by linear_combination r0 - 2 * hG
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero h2 hg)
      · linear_combination h
    have hyp' : y ^ p = -y := by rw [hyp, pow_succ, hpow]; ring
    have hfr : d.fr Q = -Q := by
      have := d.isAff_fr hQ
      rw [hx, hyp'] at this
      exact this.point_eq hQ.neg
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have hl : (3 * x ^ 2 + d.a) / (2 * y) * (2 * y) = 3 * x ^ 2 + d.a := div_mul_cancel₀ _ h2y
    have hd := (hQ.double h2y hl).neg
    have hxt : ((3 * x ^ 2 + d.a) / (2 * y)) ^ 2 - 2 * x = t := by
      generalize (3 * x ^ 2 + d.a) / (2 * y) = l at hl ⊢
      rw [← hl, pow_succ G n, hpow] at r2
      have hn' : (2 * ((n : K) + 2)) = 1 := by linear_combination hp0
      rw [hn'] at r2
      have : 2 * (l ^ 2 - 2 * x - t) = 0 := by
        linear_combination r2 - 4 * ((n : K) + 1) * G ^ n * l ^ 2 * e1 - 4 * ((n : K) + 1) * l ^ 2 * hpow
          + 2 * l ^ 2 * hp0
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2
      · linear_combination h
    rw [hxt] at hd
    have e : d.fr Q - Q = -(Q + Q) := by rw [hfr]; abel
    exact hno (d.of_x_eq hP (e ▸ hd))
  have hcard : (d.Phi t).roots.card = 2 * p + 1 := by
    rw [← d.natDegree_Phi t]; exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hXne : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K (by omega)
  have hX : (X ^ p - X : K[X]).natDegree ≤ p :=
    (natDegree_sub_le _ _).trans (by simp; omega)
  have hle : (d.Phi t).roots ≤ 2 • (X ^ p - X : K[X]).roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_nsmul, count_roots]
    by_cases hr : (d.Phi t).eval x = 0
    · have : x ∈ (X ^ p - X : K[X]).roots := by
        rw [mem_roots hXne]; simp [hfix x hr]
      have := Multiset.count_pos.2 this
      have := hmult x
      omega
    · rw [rootMultiplicity_eq_zero hr]; omega
  have h5 := Multiset.card_le_card hle
  rw [Multiset.card_nsmul, hcard] at h5
  have h6 := card_roots' (X ^ p - X : K[X])
  omega

theorem good : Good d.g (d.Phi d.c) := by
  refine ⟨d.two_ne, by rw [natDegree_g]; decide, by rw [natDegree_Phi]; exact odd_two_mul_add_one p, ?_⟩
  obtain ⟨e, he⟩ := IsAlgClosed.exists_root d.g (by
    rw [degree_eq_natDegree (by intro h; have := d.natDegree_g; rw [h] at this; simp at this), natDegree_g]
    decide)
  have he' : e ^ 3 + d.a * e + d.b = 0 := by rw [← eval_g]; exact he
  refine ⟨e, he, ?_, ?_⟩
  · have : (derivative d.g).eval e = 3 * e ^ 2 + d.a := by simp [g]; norm_num
    rw [this]
    intro h
    apply d.disc
    linear_combination (27 * d.b - 27 * e ^ 3 - 27 * d.a * e) * he'
      + (9 * e ^ 4 + 15 * d.a * e ^ 2 + 4 * d.a ^ 2) * h
  · have hx : e ^ p ≠ e := fun h => d.noroot e h he'
    have hQ : IsAff (.some e 0 (d.nonsingular_of_eq (by rw [he']; ring)) : d.P) e 0 := ⟨_, rfl⟩
    generalize (WeierstrassCurve.Affine.Point.some e 0 _ : d.P) = Q at hQ
    obtain ⟨x', y', h, e2⟩ := d.lang_x hQ hx d.c
    have hQ2 : Q + Q = 0 := hQ.add_self_eq_zero_iff.2 (by ring)
    have hF2 : d.fr Q + d.fr Q = 0 := by
      have := d.frHom.map_add Q Q
      rw [hQ2, map_zero] at this
      exact this.symm
    have hR : (d.fr Q - Q) + (d.fr Q - Q) = 0 := by
      have : (d.fr Q - Q) + (d.fr Q - Q) = (d.fr Q + d.fr Q) - (Q + Q) := by abel
      rw [this, hF2, hQ2, sub_self]
    have hy : y' = 0 := by
      rcases mul_eq_zero.1 (h.add_self_eq_zero_iff.1 hR) with h | h
      · exact absurd h d.two_ne
      · exact h
    rw [← e2]
    refine mul_ne_zero (sub_ne_zero.2 fun hc => ?_) (pow_ne_zero _ (sub_ne_zero.2 hx))
    apply d.noroot d.c d.hc
    rw [← hc, ← h.eqn, hy]; ring

end HashToGroup.Proof.Weil.Data

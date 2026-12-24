import PlaceLimits
/-! The cubic lemma, first half: data, the orbit case, leading parts. -/
open Polynomial
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
local notation "ι" => algebraMap K E

/-- vd times the sum of N_j L_j, up to sign -/
noncomputable def Wd (a0 a1 a2 : E) (N0 N1 N2 : K[X]) : E[X] :=
  N0.map ι * (C (a1 - a2) * (X - C a1) * (X - C a2)) + N1.map ι * (C (a2 - a0) * (X - C a2) * (X - C a0))
    + N2.map ι * (C (a0 - a1) * (X - C a0) * (X - C a1))

/-- ψ_j = N_j / D are conjugate under φ, D is their least common denominator, the a_j are distinct and
nonconstant, places exist, and the sum of ψ_j L_j is a polynomial of degree at most n - deg D. -/
structure Cub (φ : K →+* K) (a0 a1 a2 : E) (N0 N1 N2 D : K[X]) (n : ℕ) : Prop where
  t0 : ∀ c, a0 ≠ algebraMap K E c
  t1 : ∀ c, a1 ≠ algebraMap K E c
  t2 : ∀ c, a2 ≠ algebraMap K E c
  n0 : a0 ≠ a1
  n1 : a1 ≠ a2
  n2 : a2 ≠ a0
  f0 : N0.map φ = N1
  f1 : N1.map φ = N2
  f2 : N2.map φ = N0
  fD : D.map φ = D
  ne : D ≠ 0
  cop : ∀ y, D.eval y = 0 → N0.eval y = 0 → N1.eval y = 0 → N2.eval y = 0 → False
  dvd : D.map (algebraMap K E) ∣ Wd a0 a1 a2 N0 N1 N2
  deg : (Wd a0 a1 a2 N0 N1 N2).natDegree ≤ n
  pl : ∀ t : E, (∀ c, t ≠ algebraMap K E c) → ∀ y, ∃ P : Place K E, P.Lim t y

variable {φ : K →+* K} {a0 a1 a2 : E} {N0 N1 N2 D : K[X]} {n : ℕ}

lemma Wd_shift : Wd a1 a2 a0 N1 N2 N0 = Wd a0 a1 a2 N0 N1 N2 := by unfold Wd; ring

lemma orbit (P : Place K E) {y0 y1 y2 x0 x1 x2 : K} (h01 : y0 ≠ y1) (h21 : y2 ≠ y1) (hx1 : x1 ≠ 0)
    (hx2 : x2 ≠ 0) (z1 : a1 ≠ 0) (z2 : a2 ≠ 0)
    (e0 : (ι y0 - a1) * (ι y0 - a2) = ι x0 * ((a0 - a1) * (a0 - a2)))
    (e1 : (ι y1 - a2) * (ι y1 - a0) = ι x1 * ((a1 - a2) * (a1 - a0)))
    (e2 : (ι y2 - a0) * (ι y2 - a1) = ι x2 * ((a2 - a0) * (a2 - a1))) (h0 : P.Lim a0 y1) :
    (y0 - y2) ^ 2 = x0 * (y1 - y2) ^ 2 ∨ (y2 - y1) ^ 2 = x2 * (y0 - y1) ^ 2 := by
  have k := P.const
  rcases P.total a1 with ⟨p, h1⟩ | h1 <;> rcases P.total a2 with ⟨q, h2⟩ | h2
  · have l0 := P.eq (P.mul (P.sub (k _) h1) (P.sub (k _) h2))
      (P.mul (k _) (P.mul (P.sub h0 h1) (P.sub h0 h2))) e0
    have l1 := P.eq (P.mul (P.sub (k _) h2) (P.sub (k _) h0))
      (P.mul (k _) (P.mul (P.sub h1 h2) (P.sub h1 h0))) e1
    have l2 := P.eq (P.mul (P.sub (k _) h0) (P.sub (k _) h1))
      (P.mul (k _) (P.mul (P.sub h2 h0) (P.sub h2 h1))) e2
    rw [sub_self, mul_zero, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at l1
    rcases l1.resolve_left hx1 with rfl | rfl
    · rw [sub_self, mul_zero, mul_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at l2
      obtain rfl := l2.resolve_left h21
      exact Or.inl (by linear_combination l0)
    · rw [sub_self, zero_mul, mul_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at l0
      obtain rfl := l0.resolve_left h01
      exact Or.inr (by linear_combination l2)
  · have := P.eq (P.mul (P.mul (P.sub (k y2) h0) (P.sub (k y2) h1)) (P.mul h2 h2))
      (P.mul (k x2) (P.mul (P.sub P.one (P.mul h0 h2)) (P.sub P.one (P.mul h1 h2))))
      (by rw [e2]; field_simp)
    exact absurd (by simpa using this.symm) hx2
  · have := P.eq (P.mul (P.mul (P.sub (k y1) h2) (P.sub (k y1) h0)) (P.mul h1 h1))
      (P.mul (k x1) (P.mul (P.sub P.one (P.mul h2 h1)) (P.sub P.one (P.mul h0 h1))))
      (by rw [e1]; field_simp)
    exact absurd (by simpa using this.symm) hx1
  · have u1 := P.sub P.one (P.mul h0 h1)
    have u2 := P.sub P.one (P.mul h0 h2)
    have w := P.mul (P.mul (k x1) (k x2)) (P.mul u1 u2)
    have hw : x1 * x2 * ((1 - y1 * 0) * (1 - y1 * 0)) ≠ 0 := by simp [hx1, hx2]
    have w0 : ι x1 * ι x2 * ((1 - a0 * a1⁻¹) * (1 - a0 * a2⁻¹)) ≠ 0 := fun e => hw (P.eq w P.zero e)
    have d : P.Lim (a1 - a2) 0 := P.of_sq (P.congr (P.mul (P.neg (P.mul
      (P.mul (P.sub (P.mul (k y1) h2) P.one) (P.sub (k y1) h0))
      (P.mul (P.sub (k y2) h0) (P.sub (P.mul (k y2) h1) P.one)))) (P.inv w hw)) (by
        rw [mul_inv_eq_iff_eq_mul₀ w0]
        field_simp
        linear_combination (-(ι y2 - a0) * (ι y2 - a1)) * e1 - ι x1 * ((a1 - a2) * (a1 - a0)) * e2)
      (by simp))
    have := P.eq (P.mul (P.sub (k y2) h0) (P.sub (P.mul (k y2) h1) P.one))
      (P.mul (k x2) (P.mul (P.sub u1 (P.mul d h1)) (P.neg d)))
      (by field_simp; linear_combination e2)
    exact absurd (by simpa [sub_eq_zero] using this) h21.symm

namespace Cub
variable (h : Cub φ a0 a1 a2 N0 N1 N2 D n)
include h
lemma shift : Cub φ a1 a2 a0 N1 N2 N0 D n :=
  ⟨h.t1, h.t2, h.t0, h.n1, h.n2, h.n0, h.f1, h.f2, h.f0, h.fD, h.ne,
    fun y a b c d => h.cop y a d b c, by rw [Wd_shift]; exact h.dvd,
    by rw [Wd_shift]; exact h.deg, h.pl⟩
lemma V : -((a0 - a1) * (a1 - a2) * (a2 - a0)) ≠ 0 := by
  simp [sub_ne_zero, h.n0, h.n1, h.n2]
lemma root {y : K} (hy : D.eval y = 0) : ι (N0.eval y) * ((a1 - a2) * (ι y - a1) * (ι y - a2)) +
    ι (N1.eval y) * ((a2 - a0) * (ι y - a2) * (ι y - a0)) +
    ι (N2.eval y) * ((a0 - a1) * (ι y - a0) * (ι y - a1)) = 0 := by
  have := eval_eq_zero_of_dvd_of_eval_eq_zero h.dvd (x := ι y) (by simp [eval_map_algebraMap, hy])
  simpa [Wd, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, -map_sub] using this
lemma cop' {y : K} (hy : D.eval y = 0) (e : N0.eval y = N1.eval y) (e' : N1.eval y = N2.eval y) :
    False := by
  have := h.root hy
  rw [← e', ← e] at this
  have h0 : N0.eval y = 0 := (map_eq_zero ι).1 ((mul_eq_zero.1 (show ι (N0.eval y) * _ = 0 by
    linear_combination this)).resolve_right h.V)
  exact h.cop y hy h0 (e ▸ h0) (e' ▸ e ▸ h0)
lemma dN : N1.natDegree = N0.natDegree := by rw [← h.f0, natDegree_map]
lemma dC : (N2 - N0).natDegree = (N1 - N2).natDegree := by
  rw [← natDegree_map φ (p := N1 - N2), Polynomial.map_sub, h.f1, h.f2]
lemma split : C (-((a0 - a1) * (a1 - a2) * (a2 - a0))) * N0.map ι = Wd a0 a1 a2 N0 N1 N2 +
    (N0 - N1).map ι * (C (a2 - a0) * (X - C a2) * (X - C a0)) -
    (N2 - N0).map ι * (C (a0 - a1) * (X - C a0) * (X - C a1)) := by
  simp only [Wd, Polynomial.map_sub, map_neg, map_mul, map_sub]; ring
lemma degN : N0.natDegree ≤ max n ((N1 - N2).natDegree + 2) := by
  have q : ∀ (p : K[X]) (x y z : E), (p.map ι * (C x * (X - C y) * (X - C z))).natDegree ≤
      p.natDegree + 2 := fun p x y z => natDegree_mul_le.trans (by
    rw [natDegree_map]; gcongr; compute_degree)
  rw [← natDegree_map ι, ← natDegree_C_mul h.V, h.split]
  have := h.deg; have := h.dC; have := h.shift.dC
  have := q (N0 - N1) (a2 - a0) a2 a0; have := q (N2 - N0) (a0 - a1) a0 a1
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (by omega)) (by omega))
lemma step {y : K} (hy : D.eval y = 0) (e : N1.eval y = N2.eval y) :
    D.eval (φ y) = 0 ∧ N2.eval (φ y) = N0.eval (φ y) ∧
    N2.eval (φ y) / (N2.eval (φ y) - N1.eval (φ y)) = φ (N1.eval y / (N1.eval y - N0.eval y)) ∧
    N1.eval y / (N1.eval y - N0.eval y) ≠ 0 ∧ (ι y - a1) * (ι y - a2) =
      ι (N1.eval y / (N1.eval y - N0.eval y)) * ((a0 - a1) * (a0 - a2)) := by
  have ev : ∀ {p q : K[X]}, p.map φ = q → q.eval (φ y) = φ (p.eval y) := fun e => by
    rw [← e, eval_map, eval₂_hom]
  have h1 : ι (N1.eval y) - ι (N0.eval y) ≠ 0 := by
    rw [← map_sub, _root_.map_ne_zero, sub_ne_zero]; exact fun e' => h.cop' hy e'.symm e
  have h2 : (ι y - a1) * (ι y - a2) =
      ι (N1.eval y / (N1.eval y - N0.eval y)) * ((a0 - a1) * (a0 - a2)) := by
    have := h.root hy
    rw [← e] at this
    rw [map_div₀, map_sub, div_mul_eq_mul_div, eq_div_iff h1]
    exact mul_left_cancel₀ (sub_ne_zero.2 h.n1) (by linear_combination -this)
  refine ⟨by rw [ev h.fD, hy, map_zero], by rw [ev h.f1, ev h.f2, e], by
    rw [ev h.f1, ev h.f0, map_div₀, map_sub], fun e0 => ?_, h2⟩
  rw [e0, map_zero, zero_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h2
  exact h2.elim (h.t1 y).symm (h.t2 y).symm

/-- a difference is cleared by a form of degree at most 2 -/
lemma pair [IsAlgClosed K] {u : K[X]} (hu : u ≠ 0) (h2 : u.natDegree ≤ 2) (hd : D ∣ (N1 - N2) * u) :
    D ∣ u := by
  refine IsCoprime.dvd_of_dvd_mul_left ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2
    fun y0 => ?_) hd
  by_contra hc
  simp only [coe_aeval_eq_eval, not_or, not_not, eval_sub, sub_eq_zero] at hc
  obtain ⟨d0, c0⟩ := hc
  obtain ⟨d1, c1, x1, -, e0⟩ := h.step d0 c0
  obtain ⟨d2, c2, x2, z1, e1⟩ := h.shift.step d1 c1
  obtain ⟨d3, c3, x0, z2, e2⟩ := h.shift.shift.step d2 c2
  obtain ⟨d4, c4, -⟩ := h.step d3 c3
  have r : ∀ y, D.eval y = 0 → N1.eval y ≠ N2.eval y → u.eval y = 0 := fun y hy hn => by
    simpa [sub_eq_zero, hn] using eval_eq_zero_of_dvd_of_eval_eq_zero hd hy
  have n01 : y0 ≠ φ y0 := fun e => h.shift.cop' d0 c0 (e ▸ c1)
  have n12 : φ y0 ≠ φ (φ y0) := φ.injective.ne n01
  have n20 : φ (φ y0) ≠ y0 := fun e => h.cop' d0 (e ▸ c2) c0
  have n3 : φ (φ (φ y0)) = y0 := by
    by_contra n3
    have n42 : φ (φ y0) ≠ φ (φ (φ (φ y0))) := φ.injective.ne (φ.injective.ne n20.symm)
    refine hu (eq_zero_of_natDegree_lt_card_of_eval_eq_zero u
      (f := ![φ y0, φ (φ y0), φ (φ (φ (φ y0)))]) ?_ (fun i => ?_) (by simp; omega))
    · intro i j
      have := φ.injective.ne n3
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · fin_cases i
      exacts [r _ d1 fun e => h.shift.cop' d1 e c1, r _ d2 fun e => h.cop' d2 c2 e,
        r _ d4 fun e => h.shift.cop' d4 e c4]
  rw [n3] at x0
  rw [x1] at x2 z1 e1
  rw [x2] at x0 z2 e2
  generalize N1.eval y0 / (N1.eval y0 - N0.eval y0) = x at *
  have a1z : a1 ≠ 0 := by simpa using h.t1 0
  have a2z : a2 ≠ 0 := by simpa using h.t2 0
  obtain ⟨P, hP⟩ := h.pl a0 h.t0 (φ y0)
  obtain ⟨Q, hQ⟩ := h.pl a0 h.t0 (φ (φ y0))
  have q1 : (y0 - φ (φ y0)) ^ 2 = x * (φ y0 - φ (φ y0)) ^ 2 :=
    (orbit P n01 n12.symm z1 z2 a1z a2z e0 e1 e2 hP).elim id fun e => by
      simpa only [map_pow, map_sub, map_mul, n3, ← x0] using congrArg φ e
  have q2 : (y0 - φ y0) ^ 2 = x * (φ (φ y0) - φ y0) ^ 2 :=
    (orbit Q n20.symm n12 z2 z1 a2z a1z (by linear_combination e0) (by linear_combination e2)
      (by linear_combination e1) hQ).elim id fun e => φ.injective (by
        simpa only [map_pow, map_sub, map_mul, n3] using e)
  have s0 : y0 + y0 = φ y0 + φ (φ y0) :=
    mul_left_cancel₀ (sub_ne_zero.2 n12) (by linear_combination q1 - q2)
  have s1 := congrArg φ s0
  rw [map_add, map_add, n3] at s1
  have three : (3 : K) = 0 := mul_left_cancel₀ (sub_ne_zero.2 n01) (by linear_combination s0 - s1)
  obtain rfl : x = 1 := mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.2 n12)) (by
    linear_combination -q1 + 2 * (y0 - φ y0) * s0 - (y0 - φ y0) ^ 2 * three)
  simp only [map_one, one_mul] at e0 e1
  have g0 : ι y0 + a0 - a1 - a2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 (h.t0 y0)) (by linear_combination -e0)
  have g1 : ι (φ y0) + a1 - a0 - a2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 (h.t1 (φ y0))) (by linear_combination -e1)
  have t3 : (3 : E) = 0 := by simpa only [map_ofNat, map_zero] using congrArg ι three
  exact h.t2 (-(y0 + φ y0)) (by rw [map_neg, map_add]; linear_combination g0 + g1 + a2 * t3)
end Cub
end ShortAgreementSets

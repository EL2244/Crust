import LeadingParts
open Polynomial
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
local notation "ι" => algebraMap K E
variable {φ : K →+* K} {a0 a1 a2 : E} {N0 N1 N2 D : K[X]} {n : ℕ}

lemma tay (p : K[X]) (y : K) : ∃ c0 c1 c2 q, p = C c0 + (X - C y) * (C c1 + (X - C y) *
    (C c2 + (X - C y) * q)) := by
  obtain ⟨q1, h1⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := y)
  obtain ⟨q2, h2⟩ := X_sub_C_dvd_sub_C_eval (p := q1) (a := y)
  obtain ⟨q3, h3⟩ := X_sub_C_dvd_sub_C_eval (p := q2) (a := y)
  exact ⟨p.eval y, q1.eval y, q2.eval y, q3, by linear_combination h1 + (X - C y) * h2 + (X - C y) ^ 2 * h3⟩
lemma read {y e : K} {r : K[X]} {j : ℕ} (h : (X - C y) ^ (j + 1) ∣ C e + (X - C y) * r) :
    e = 0 ∧ (X - C y) ^ j ∣ r := by
  have : e = 0 := by simpa using eval_eq_zero_of_dvd_of_eval_eq_zero h (x := y) (by simp)
  rw [this, C_0, zero_add, pow_succ'] at h
  exact ⟨this, (mul_dvd_mul_iff_left (X_sub_C_ne_zero y)).1 h⟩

lemma cube (P : Place K E) {z u τ : E} {t A0 A1 A2 B0 B1 B2 n0 n1 n2 : K} (hz : z ≠ 0) (hu : u ≠ 0)
    (lz : P.Lim z 0) (lu : P.Lim u 0) (lt : P.Lim τ t) (t0 : t ≠ 0) (t1 : t ≠ 1)
    (hA : A0 = 0 → B0 ≠ 0) {F0 F1 F2 G0 G1 G2 w : E} (f0 : τ * ι A0 - ι B0 = F0)
    (f1 : τ * ι A1 - ι B1 = F1) (f2 : τ * ι A2 - ι B2 = F2) (g0 : τ * τ * ι A0 - ι B0 = G0)
    (g1 : τ * τ * ι A1 - ι B1 = G1) (g2 : τ * τ * ι A2 - ι B2 = G2) (hw : τ * (1 - τ) = w)
    (e0 : z * z * F0 + u * z * G0 + u * u * w * ι n0 = 0)
    (e1 : z * z * F1 - 2 * z * F0 - u * G0 + u * z * G1 + u * u * w * ι n1 = 0)
    (e2 : z * z * F2 - 2 * z * F1 + F0 - u * G1 + u * z * G2 + u * u * w * ι n2 = 0) : False := by
  have k := P.const
  have F := fun a b => P.sub (P.mul lt (k a)) (k b)
  have G := fun a b => P.sub (P.mul (P.mul lt lt) (k a)) (k b)
  have lF0 := f0 ▸ F A0 B0; have lF1 := f1 ▸ F A1 B1; have lF2 := f2 ▸ F A2 B2
  have lG0 := g0 ▸ G A0 B0; have lG1 := g1 ▸ G A1 B1; have lG2 := g2 ▸ G A2 B2
  have W := fun m => P.mul (hw ▸ P.mul lt (P.sub P.one lt)) (k m)
  have b0 : t * A0 - B0 = 0 := by
    simpa using P.eq lF0 (P.add (P.mul lz (P.sub (P.add lF1 lF1) (P.mul lz lF2)))
      (P.mul lu (P.sub (P.sub lG1 (P.mul lz lG2)) (P.mul lu (W n2))))) (by linear_combination e2)
  have a0 : A0 ≠ 0 := fun e => hA e (by simpa [e] using b0)
  have gg : t * t * A0 - B0 ≠ 0 := fun e => mul_ne_zero (mul_ne_zero t0 (sub_ne_zero.2 t1)) a0
    (by linear_combination e - b0)
  rw [b0] at lF0
  generalize t * t * A0 - B0 = g at *
  have U : P.Lim _ g := P.congr (P.sub (P.sub lG0 (P.mul lz lG1)) (P.mul lu (W n1))) rfl (by simp)
  have U0 : G0 - z * G1 - u * (w * ι n1) ≠ 0 := fun e => gg (P.eq U P.zero e)
  have lw : P.Lim (u / z) 0 := P.congr (P.mul (P.sub (P.mul lz lF1) (P.add lF0 lF0)) (P.inv U gg))
    (by rw [mul_inv_eq_iff_eq_mul₀ U0]; field_simp; linear_combination e1) (by simp)
  have r0 : P.Lim (F0 * z / u) (-g) := P.congr (P.neg (P.add lG0 (P.mul lw (W n0))))
    (by field_simp; linear_combination -e0) (by simp)
  have r1 : P.Lim (F1 * (z * z / u)) (-g) := P.congr (P.add (P.add r0 r0) U)
    (by field_simp; linear_combination -e1) (by simp)
  have r2 : P.Lim (z * F2 * (z * z / u)) (-g) := P.congr (P.add (P.sub (P.add r1 r1) r0)
    (P.mul lz (P.sub (P.sub lG1 (P.mul lz lG2)) (P.mul lu (W n2)))))
    (by field_simp; linear_combination -e2) (by simp)
  have r3 : P.Lim (ι (t * A1 - B1) * (z * z / u)) (-g) := by
    refine P.congr (P.sub r1 (P.mul lz (P.mul r0 (k (A1 / A0))))) ?_ (by simp)
    have := (_root_.map_ne_zero ι).2 a0
    rw [← f0, ← f1, ← sub_eq_zero.1 b0, map_div₀, map_sub, map_mul, map_mul]
    field_simp; ring
  by_cases c : t * A1 - B1 = 0
  · exact gg (neg_eq_zero.1 (P.eq r3 P.zero (by simp [c])))
  · have := (_root_.map_ne_zero ι).2 c
    have := P.eq r2 (P.mul (P.mul lz lF2) (P.mul (k (t * A1 - B1)⁻¹) r3))
      (by rw [map_inv₀]; field_simp)
    exact gg (by simpa using this)

namespace Cub
variable [IsAlgClosed K] (h : Cub φ a0 a1 a2 N0 N1 N2 D n) (g : Bad N0 D n)
include h g
/-- a finite pole -/
lemma fin0 {y : K} (d : D.eval y = 0) (d' : N0.eval y ≠ 0) : ¬ (X - C y) ^ 3 ∣ D ∧ ∃ l : K[X], l ≠ 0 ∧
    l.natDegree ≤ 1 ∧ D ∣ (X - C y) ^ 3 * l ∧ (N1 - N2).natDegree + l.natDegree + 1 ≤ n := by
  obtain ⟨P, p0⟩ := h.pl a0 h.t0 y
  obtain ⟨c0, c1, c2, k, l, x0, x1, x2, hk, m0, m1, m2, y0, y1, y2, sx, -, q1, q2, w⟩ :=
    h.lead g P (Or.inl ⟨y, p0, d, d'⟩)
  obtain rfl : l = X - C y := by
    rcases m0 with ⟨-, q, h', rfl⟩ | m
    · rw [P.uniq p0 h']
    · exact (P.not_both (by simpa using h.t0 0) p0 m.2.1).elim
  obtain ⟨rfl, p1, -⟩ := m1.root (p := y) (by simp)
  obtain ⟨rfl, -⟩ := m2.root (p := y) (by simp)
  obtain ⟨u, rfl⟩ : ∃ u, a1 = a0 + u := ⟨a1 - a0, by ring⟩
  have hu : u ≠ 0 := fun e => h.n0 (by simp [e])
  obtain ⟨τ, rfl⟩ : ∃ τ, a2 = a0 + τ * u := ⟨(a2 - a0) / u, by field_simp; ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, x1 = -(t * x2) := ⟨-(x1 / x2), by field_simp⟩
  have lu : P.Lim u 0 := by simpa using P.sub p1 p0
  have lt : P.Lim τ t := P.congr (P.neg (P.mul q1 (P.inv q2 y2))) (by simp; field_simp)
    (by field_simp)
  have t0 : t ≠ 0 := fun e => y1 (by simp [e])
  have t1 : t ≠ 1 := fun e => y0 (by simpa [e] using sx)
  obtain ⟨A, rfl⟩ : ∃ A, N1 = N0 + A := ⟨N1 - N0, by ring⟩
  obtain ⟨B, rfl⟩ : ∃ B, N2 = N0 + B := ⟨N2 - N0, by ring⟩
  have cop : ∀ y, D.eval y = 0 → A.eval y = 0 → B.eval y ≠ 0 := fun y a b c =>
    h.cop' a (by simp [b]) (by simp [b, c])
  have hW : Wd a0 (a0 + u) (a0 + τ * u) N0 (N0 + A) (N0 + B) = C u * (C (u * u * (τ * (1 - τ))) *
      N0.map ι + (X - C a0) * ((X - C a0) * (C τ * A.map ι - B.map ι) -
        C u * (C (τ * τ) * A.map ι - B.map ι))) := by
    simp only [Wd, Polynomial.map_add, map_add, map_sub, map_mul, map_one]; ring
  have Wd := h.dvd
  have Wn := h.deg
  have Rd := P.pdvd w (Wd.mul_left _)
  have Rn := P.pdeg w ((natDegree_C_mul_le _ _).trans Wn)
  rw [hW] at Wd Wn
  rw [natDegree_C_mul hu] at Wn
  rw [(isUnit_C.2 hu.isUnit).dvd_mul_left] at Wd
  rw [show (C x2 * (N0 + B - N0) - C (-(t * x2)) * (N0 - (N0 + A))) * ((X - C y) * (X - C y)) =
    C (-x2) * ((X - C y) ^ 2 * (C t * A - B)) by simp only [map_neg, map_mul]; ring] at Rd Rn
  rw [natDegree_C_mul (neg_ne_zero.2 y2)] at Rn
  rw [(isUnit_C.2 (neg_ne_zero.2 y2).isUnit).dvd_mul_left] at Rd
  constructor
  · intro h3
    obtain ⟨z, rfl⟩ : ∃ z, a0 = ι y + z := ⟨a0 - ι y, by ring⟩
    obtain ⟨A0, A1, A2, qA, rfl⟩ := tay A y
    obtain ⟨B0, B1, B2, qB, rfl⟩ := tay B y
    obtain ⟨n0, n1, n2, qN, rfl⟩ := tay N0 y
    have h4 := (Polynomial.map_dvd ι h3).trans Wd
    simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X,
      map_C] at h4
    obtain ⟨e0, h5⟩ := read (e := z * z * (τ * ι A0 - ι B0) + u * z * (τ * τ * ι A0 - ι B0) +
      u * u * (τ * (1 - τ)) * ι n0) (r := C (z * z * (τ * ι A1 - ι B1) - 2 * z * (τ * ι A0 - ι B0) -
        u * (τ * τ * ι A0 - ι B0) + u * z * (τ * τ * ι A1 - ι B1) + u * u * (τ * (1 - τ)) * ι n1) +
      (X - C (ι y)) * (C (z * z * (τ * ι A2 - ι B2) - 2 * z * (τ * ι A1 - ι B1) + (τ * ι A0 - ι B0) -
        u * (τ * τ * ι A1 - ι B1) + u * z * (τ * τ * ι A2 - ι B2) + u * u * (τ * (1 - τ)) * ι n2) +
      (X - C (ι y)) * (C (τ * ι A1 - ι B1 - 2 * z * (τ * ι A2 - ι B2) - u * (τ * τ * ι A2 - ι B2)) +
        C (τ * ι A2 - ι B2) * (X - C (ι y)) + C (u * u * (τ * (1 - τ))) * qN.map ι +
        (X - C (ι y + z)) * ((X - C (ι y + z)) * (C τ * qA.map ι - qB.map ι) -
        C u * (C (τ * τ) * qA.map ι - qB.map ι))))) (h4.trans (dvd_of_eq (by
          simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring)))
    obtain ⟨e1, h6⟩ := read h5
    exact cube P (fun e => h.t0 y (by simp [e])) hu (by simpa using P.sub p0 (P.const y)) lu lt t0 t1
      (by simpa using cop y d) rfl rfl rfl rfl rfl rfl rfl e0 e1 (read h6).1
  obtain ⟨k, b1, b2, hk, r1, r2, hb⟩ := P.max2 (τ - ι t) u hu
  have ls := P.psub P.pX (P.pC p0)
  have w := P.pcongr (q' := (X - C y) ^ 3 * (C b1 * (X - C y) - C (b2 * (t * t - t))) * A)
    (p' := C k⁻¹ * (((X - C y) ^ 2).map ι * (C (u * u * (τ * (1 - τ))) *
      N0.map ι + (X - C a0) * ((X - C a0) * (C τ * A.map ι - B.map ι) -
        C u * (C (τ * τ) * A.map ι - B.map ι))) - (X - C a0) * (X - C (a0 + u)) *
          ((X - C y) ^ 2 * (C t * A - B)).map ι))
    (P.pmul (P.pmap ((X - C y) ^ 2)) (P.padd (P.pmul (P.pC (P.mul (P.mul r2 lu)
      (P.mul lt (P.sub P.one lt)))) (P.pmap N0)) (P.pmul (P.pmap A) (P.pmul ls (P.psub
        (P.pmul (P.pC r1) ls) (P.pC (P.mul r2 (P.sub (P.mul lt lt) (P.const t)))))))))
    (by simp only [Polynomial.map_mul, Polynomial.map_sub, map_C, div_eq_mul_inv, map_add, map_sub,
      map_mul, map_one]; ring) (by simp only [mul_zero, zero_mul, map_zero]; ring)
  have dA := P.pdvd w (((Wd.mul_left _).sub ((Polynomial.map_dvd ι Rd).mul_left _)).mul_left _)
  have nA := P.pdeg (n := 2 + n) w ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (add_le_add (by rw [natDegree_map]; compute_degree) Wn))
      (natDegree_mul_le.trans (add_le_add (by compute_degree) (by rwa [natDegree_map]))))))
  have l0 : C b1 * (X - C y) - C (b2 * (t * t - t)) ≠ 0 := fun e => by
    have e1 : b2 * (t * t - t) = 0 := by simpa [-map_mul, -map_sub] using congrArg (eval y) e
    rw [e1, C_0, sub_zero, mul_eq_zero, C_eq_zero] at e
    rcases hb with rfl | rfl
    · exact e.elim one_ne_zero (X_sub_C_ne_zero y)
    · exact mul_ne_zero t0 (sub_ne_zero.2 t1) (by linear_combination e1)
  have l1 : (C b1 * (X - C y) - C (b2 * (t * t - t))).natDegree ≤ 1 := by compute_degree
  generalize C b1 * (X - C y) - C (b2 * (t * t - t)) = l at *
  refine ⟨l, l0, l1, ?_, ?_⟩
  · classical
    refine IsCoprime.dvd_of_dvd_mul_right (z := EuclideanDomain.gcd A B)
      ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun x => by_contra fun hc => ?_) ?_
    · simp only [coe_aeval_eq_eval, not_or, not_not] at hc
      exact cop x hc.1 (eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hc.2)
        (eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hc.2)
    · rw [EuclideanDomain.gcd_eq_gcd_ab]
      exact ((dA.mul_right (EuclideanDomain.gcdA A B + C t * EuclideanDomain.gcdB A B)).sub
        (Rd.mul_right ((X - C y) * l * EuclideanDomain.gcdB A B))).trans (dvd_of_eq (by ring))
  · have A0 : A ≠ 0 := by simpa using h.shift.shift.Cne (h.shift.bad (h.bad g))
    have := h.shift.dC.trans h.dC
    rw [sub_add_cancel_left, natDegree_neg] at this
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero y)) l0) A0,
      natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero y)) l0, natDegree_pow, natDegree_X_sub_C] at nA
    omega
lemma fin {y : K} (d : D.eval y = 0) : ¬ (X - C y) ^ 3 ∣ D ∧ ∃ l : K[X], l ≠ 0 ∧
    l.natDegree ≤ 1 ∧ D ∣ (X - C y) ^ 3 * l ∧ (N1 - N2).natDegree + l.natDegree + 1 ≤ n := by
  by_cases d0 : N0.eval y = 0
  · by_cases d1 : N1.eval y = 0
    · rw [← h.dC, ← h.shift.dC]
      exact h.shift.shift.fin0 (h.shift.bad (h.bad g)) d (h.cop y d d0 d1)
    · rw [← h.dC]; exact h.shift.fin0 (h.bad g) d d1
  · exact h.fin0 g d d0
end Cub
end ShortAgreementSets

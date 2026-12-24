import FinitePole
/-! Poles at infinity, and the cubic lemma. -/
open Polynomial
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
local notation "ι" => algebraMap K E
variable {φ : K →+* K} {a0 a1 a2 : E} {N0 N1 N2 D : K[X]} {n : ℕ}

lemma cubeInt (P : Place K E) {x b : E} {p : E[X]} {q N : K[X]} (hx : x ≠ 0) (h0 : P.Lim x⁻¹ 0)
    (w : P.PLim p q) (wn : p.natDegree ≤ n) (hN : n + 3 ≤ N.natDegree)
    (e : p.eval x = b * (N.map ι).eval x) : ∃ c, P.Lim (b * x ^ 3) c := by
  have e2 := P.top (P.pmap N) natDegree_map_le hx h0
  have l0 : N.coeff N.natDegree ≠ 0 := leadingCoeff_ne_zero.2 fun e => by simp [e] at hN
  have l1 : (N.map ι).eval x ≠ 0 := fun e => l0 (P.eq e2 P.zero (by rw [e, zero_mul]))
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨_, P.congr (P.mul (P.mul (P.top w wn hx h0) (P.inv e2 l0)) (P.pow h0 j)) ?_ rfl⟩
  rw [e, hj]
  simp only [inv_pow, pow_add]
  field_simp

lemma inv_nc {x : E} (h : ∀ c, x ≠ ι c) (c : K) : x⁻¹ ≠ ι c := fun e =>
  h c⁻¹ (by rw [map_inv₀, ← e, inv_inv])

lemma quad (pl : ∀ t : E, (∀ c, t ≠ ι c) → ∀ y, ∃ P : Place K E, P.Lim t y) {z0 z1 z2 s : E}
    {e0 e1 γ s0 d : K} (t0 : ∀ c, z0 ≠ ι c) (hs : s0 ≠ 0) (n1 : z1 - z2 ≠ 0) (n2 : z2 - z0 ≠ 0)
    (q0 : ι e0 + ι e1 * z0 + s * z0 ^ 2 = 0) (q1 : ι (e0 + 1) + ι e1 * z1 + s * z1 ^ 2 = 0)
    (q2 : ι (e0 + γ) + ι e1 * z2 + s * z2 ^ 2 = 0) (q : (s - ι s0) * ((z1 - z2) * (z2 - z0)) = ι d) :
    False := by
  have fin : ∀ (P : Place K E) {c e : K} {z : E}, P.Lim s c → c ≠ 0 →
      ι e + ι e1 * z + s * z ^ 2 = 0 → ∃ p, P.Lim z p := fun P c e z hc c0 q => by
    by_cases hz : z = 0
    · exact ⟨0, hz ▸ P.zero⟩
    refine (P.total z).resolve_right fun h => c0 ?_
    simpa using P.eq hc (P.neg (P.mul h (P.add (P.const e1) (P.mul h (P.const e)))))
      (by field_simp; linear_combination q)
  have ns : ∀ c, s ≠ ι c := fun c e => by
    obtain ⟨P, hP⟩ := pl _ (inv_nc t0) 0
    obtain rfl : c = 0 := by_contra fun c0 => (fin P (e ▸ P.const c) c0 q0).elim
      fun p hp => P.not_both (by simpa using t0 0) hp hP
    obtain rfl : e1 = 0 := by_contra fun c0 => t0 (-e0 / e1) (by
      rw [map_div₀, eq_div_iff ((_root_.map_ne_zero ι).2 c0), map_neg]
      rw [e, map_zero] at q0; linear_combination q0)
    rw [e, map_zero] at q0 q1
    rw [map_add, map_one] at q1
    exact one_ne_zero (α := E) (by linear_combination q1 - q0)
  obtain ⟨P, hP⟩ := pl s ns s0
  obtain ⟨⟨_, p0⟩, ⟨_, p1⟩, _, p2⟩ := And.intro (fin P hP hs q0) (And.intro (fin P hP hs q1) (fin P hP hs q2))
  have := P.eq (P.mul (P.sub hP (P.const s0)) (P.mul (P.sub p1 p2) (P.sub p2 p0))) (P.const d) q
  rw [← this, sub_self, zero_mul, map_zero] at q
  exact mul_ne_zero (sub_ne_zero.2 (ns s0)) (mul_ne_zero n1 n2) q

namespace Cub
variable [IsAlgClosed K] (h : Cub φ a0 a1 a2 N0 N1 N2 D n) (g : Bad N0 D n)
include h g
lemma inf0 (hN : n + 3 ≤ N0.natDegree) (P : Place K E) (p0 : P.Lim a0⁻¹ 0) :
    P.Lim (a0 - a1) 0 ∧ P.Lim (a2 - a0) 0 := by
  have z0 : a0 ≠ 0 := by simpa using h.t0 0
  have z1 : a1 ≠ 0 := by simpa using h.t1 0
  have z2 : a2 ≠ 0 := by simpa using h.t2 0
  obtain ⟨c0, c1, c2, k, l, x0, x1, x2, hk, m0, m1, m2, y0, y1, y2, -, q0, q1, q2, w⟩ :=
    h.lead g P (Or.inr ⟨p0, by omega⟩)
  obtain rfl : l = 1 := m0.elim (fun ⟨_, _, h', _⟩ => (P.not_both z0 h' p0).elim) fun m => m.2.2
  obtain ⟨⟨rfl, -⟩, ⟨rfl, p1⟩, rfl, p2⟩ := And.intro m0.inf (And.intro m1.inf m2.inf)
  have wn := (natDegree_C_mul_le (-a0⁻¹ * -a1⁻¹ * -a2⁻¹ / k) _).trans h.deg
  have d1 := h.dN; have d2 := h.shift.dN
  obtain ⟨_, b0⟩ := cubeInt P (b := -a0⁻¹ * -a1⁻¹ * -a2⁻¹ / k * -((a0 - a1) * (a1 - a2) * (a2 - a0)))
    z0 p0 w wn hN (by simp only [Wd, eval_mul, eval_add, eval_sub, eval_C, eval_X]; ring)
  obtain ⟨_, b1⟩ := cubeInt P (b := -a0⁻¹ * -a1⁻¹ * -a2⁻¹ / k * -((a0 - a1) * (a1 - a2) * (a2 - a0)))
    (N := N1) z1 p1 w wn (by omega) (by simp only [Wd, eval_mul, eval_add, eval_sub, eval_C, eval_X]; ring)
  obtain ⟨_, b2⟩ := cubeInt P (b := -a0⁻¹ * -a1⁻¹ * -a2⁻¹ / k * -((a0 - a1) * (a1 - a2) * (a2 - a0)))
    (N := N2) z2 p2 w wn (by omega) (by simp only [Wd, eval_mul, eval_add, eval_sub, eval_C, eval_X]; ring)
  obtain ⟨v, hv, -⟩ := P.of_pow (x := (a0 - a1) * (a1 - a2) * (a2 - a0) / k) three_ne_zero
    (P.congr (P.mul (P.mul b0 b1) b2) (by field_simp) rfl)
  have n0 := sub_ne_zero.2 h.n0; have n1 := sub_ne_zero.2 h.n1; have n2 := sub_ne_zero.2 h.n2
  have r0 : P.Lim (-((a0 - a1) * (a2 - a0))) 0 :=
    P.congr (P.mul (P.mul hv (P.inv q0 y0)) p0) (by field_simp) (by simp)
  have r1 : P.Lim (-((a0 - a1) * (a1 - a2))) 0 :=
    P.congr (P.mul (P.mul hv (P.inv q1 y1)) p1) (by field_simp) (by simp)
  have r2 : P.Lim (-((a1 - a2) * (a2 - a0))) 0 :=
    P.congr (P.mul (P.mul hv (P.inv q2 y2)) p2) (by field_simp) (by simp)
  exact ⟨P.of_sq (P.congr (P.add r0 r1) (by ring) (by simp)),
    P.of_sq (P.congr (P.add r0 r2) (by ring) (by simp))⟩
/-- the case of large degree -/
lemma case_large_degree (hN : n + 3 ≤ N0.natDegree) : False := by
  have n0 := sub_ne_zero.2 h.n0
  have nc : ∀ c, a0 - a1 ≠ ι c := fun c e => by
    obtain ⟨P, hP⟩ := h.pl _ (inv_nc h.t0) 0
    exact n0 (by rw [e, ← P.eq (h.inf0 g hN P hP).1 (P.const c) e, map_zero])
  obtain ⟨P, hP⟩ := h.pl _ (inv_nc nc) 0
  rcases P.total a0 with ⟨_, p0⟩ | p0
  · rcases P.total a1 with ⟨_, p1⟩ | p1
    · exact P.not_both n0 (P.sub p0 p1) hP
    · exact P.not_both n0 (h.shift.inf0 (h.bad g) (by rwa [h.dN]) P p1).2 hP
  · exact P.not_both n0 (h.inf0 g hN P p0).1 hP
/-- a double pole and one order at infinity -/
lemma case_double_pole {y : K} (h2 : (X - C y) ^ 2 ∣ D) (hN : n < N0.natDegree)
    (hd : (N1 - N2).natDegree + 1 ≤ n) : False := by
  obtain ⟨P, p0⟩ := h.pl _ (inv_nc h.t0) 0
  obtain ⟨c0, c1, c2, k, l, x0, x1, x2, -, m0, -, -, -, -, y2, -, -, -, -, w⟩ :=
    h.lead g P (Or.inr ⟨p0, hN⟩)
  obtain rfl : l = 1 := m0.elim (fun ⟨_, _, h', _⟩ => (P.not_both (by simpa using h.t0 0) h' p0).elim)
    fun m => m.2.2
  have Rd := h2.trans (P.pdvd w (h.dvd.mul_left _))
  have h4 := (Polynomial.map_dvd ι h2).trans h.dvd
  have V := h.V
  have dB := h.dC; have dA := h.shift.dC.trans dB; have dN := h.degN
  have top := congrArg (coeff · ((N1 - N2).natDegree + 2)) h.split
  have q : ∀ (p : K[X]) (x y z : E), p.natDegree = (N1 - N2).natDegree → (p.map ι * (C x * (X - C y) *
      (X - C z))).coeff ((N1 - N2).natDegree + 2) = ι p.leadingCoeff * x := fun p x y z e => by
    rw [← e, coeff_mul_add_eq_of_natDegree_le natDegree_map_le (by compute_degree), coeff_map]
    simp [coeff_mul_X_sub_C, coeff_X, coeff_C]
  simp only [coeff_C_mul, coeff_add, coeff_sub, q _ _ _ _ dA, q _ _ _ _ dB, coeff_map] at top
  rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by omega)),
    show (N1 - N2).natDegree + 2 = N0.natDegree by omega] at top
  have l0 : N0.coeff N0.natDegree ≠ 0 := leadingCoeff_ne_zero.2 fun e => by simp [e] at hN
  have l1 := leadingCoeff_ne_zero.2 (h.shift.shift.Cne (h.shift.bad (h.bad g)))
  have cop := h.cop' (eval_eq_zero_of_dvd_of_eval_eq_zero h2 (x := y) (by simp))
  generalize N0.coeff N0.natDegree = Nt, (N0 - N1).leadingCoeff = At, (N2 - N0).leadingCoeff = Bt
    at top l0 l1
  have t0 : ∀ c, a0 - ι y ≠ ι c := fun c e => h.t0 (c + y) (by rw [map_add, ← e]; ring)
  have n1 := sub_ne_zero.2 h.n1; have n2 := sub_ne_zero.2 h.n2; have n0 := sub_ne_zero.2 h.n0
  have pl := h.pl
  obtain ⟨A, rfl⟩ : ∃ A, N1 = N0 + A := ⟨N1 - N0, by ring⟩
  obtain ⟨B, rfl⟩ : ∃ B, N2 = N0 + B := ⟨N2 - N0, by ring⟩
  clear q dA dB dN hd hN w g h m0 p0
  obtain ⟨A0, A1, A2, qA, rfl⟩ := tay A y
  obtain ⟨B0, B1, B2, qB, rfl⟩ := tay B y
  obtain ⟨m0, m1, m2, qN, rfl⟩ := tay N0 y
  generalize C A2 + (X - C y) * qA = rA, C B2 + (X - C y) * qB = rB, C m2 + (X - C y) * qN = rN at *
  obtain ⟨γ, rfl⟩ : ∃ t, x1 = -(t * x2) := ⟨-(x1 / x2), by field_simp⟩
  obtain ⟨r0, r1⟩ := read (e := x2 * (B0 - γ * A0)) (r := C (x2 * (B1 - γ * A1)) + (X - C y) *
    (C x2 * (rB - C γ * rA))) (Rd.trans (dvd_of_eq (by simp only [map_mul, map_sub, map_neg]; ring)))
  obtain rfl : B0 = γ * A0 := by simpa [y2, sub_eq_zero] using r0
  obtain rfl : B1 = γ * A1 := by simpa [y2, sub_eq_zero] using (read r1).1
  have a0' : ι A0 ≠ 0 := (_root_.map_ne_zero ι).2 fun e => cop (by simp [e]) (by simp [e])
  have at' := (_root_.map_ne_zero ι).2 l1
  obtain ⟨z0, rfl⟩ : ∃ z, a0 = ι y + z := ⟨a0 - ι y, by ring⟩
  obtain ⟨z1, rfl⟩ : ∃ z, a1 = ι y + z := ⟨a1 - ι y, by ring⟩
  obtain ⟨z2, rfl⟩ : ∃ z, a2 = ι y + z := ⟨a2 - ι y, by ring⟩
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left] at *
  obtain ⟨V, hV⟩ : ∃ V, V = (z0 - z1) * (z1 - z2) * (z2 - z0) := ⟨_, rfl⟩
  obtain ⟨J0, j0⟩ : ∃ J, J = (z2 - z0) * z2 * z0 + ι γ * (z0 - z1) * z0 * z1 := ⟨_, rfl⟩
  obtain ⟨J1, j1⟩ : ∃ J, J = -(z2 - z0) * (z2 + z0) - ι γ * (z0 - z1) * (z0 + z1) := ⟨_, rfl⟩
  obtain ⟨J2, j2⟩ : ∃ J, J = z2 - z0 + ι γ * (z0 - z1) := ⟨_, rfl⟩
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C] at h4
  obtain ⟨e0, h5⟩ := read (e := ι A0 * J0 - V * ι m0) (r := C (ι A1 * J0 + ι A0 * J1 - V * ι m1) +
    (X - C (ι y)) * (C (ι A1 * J1 + ι A0 * J2) + C (ι A1 * J2) * (X - C (ι y)) - C V * rN.map ι +
      rA.map ι * (C (z2 - z0) * (X - C (ι y + z2)) * (X - C (ι y + z0))) +
      rB.map ι * (C (z0 - z1) * (X - C (ι y + z0)) * (X - C (ι y + z1))))) (h4.trans (dvd_of_eq (by
        simp only [Wd, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hV,
          j0, j1, j2, map_add, map_sub, map_mul, map_neg]; ring)))
  have e1 := (read h5).1
  have V0 : V ≠ 0 := by simp [hV, n0, n1, n2]
  have f0 : ι (m0 / A0) = J0 / V := by rw [map_div₀]; field_simp; linear_combination -e0
  have f1 : ι ((m1 - A1 * (m0 / A0)) / A0) = J1 / V := by
    rw [map_div₀, map_sub, map_mul, f0]; field_simp; linear_combination -e1
  refine quad pl (s := J2 / V) (e0 := m0 / A0) (e1 := (m1 - A1 * (m0 / A0)) / A0) (γ := γ)
    (s0 := -Nt / At) (d := γ + Bt / At) t0 (by simp [l0, l1]) n1 n2 ?_ ?_ ?_ ?_
  · rw [f0, f1]; field_simp; rw [j0, j1, j2]; ring
  · rw [map_add, f0, f1, map_one]; field_simp; rw [j0, j1, j2, hV]; ring
  · rw [map_add, f0, f1]; field_simp; rw [j0, j1, j2, hV]; ring
  · rw [map_add, map_div₀, map_div₀, map_neg, hV, j2]; field_simp; linear_combination -top
end Cub

/-- **The cubic lemma.** With n = d + deg D: deg D ≤ 2 and deg N_0 ≤ d + 2. -/
theorem cubic [IsAlgClosed K] {d : ℕ} (h : Cub φ a0 a1 a2 N0 N1 N2 D (d + D.natDegree)) :
    D.natDegree ≤ 2 ∧ N0.natDegree ≤ d + 2 := by
  by_contra hc
  have g : Bad N0 D (d + D.natDegree) := ⟨by omega, by omega⟩
  have rt : ∀ p : K[X], p.natDegree ≠ 0 → ∃ y, p.eval y = 0 := fun p hp =>
    IsAlgClosed.exists_root p fun e => hp (natDegree_eq_zero_iff_degree_le_zero.2 e.le)
  have cp : ∀ {p : K[X]} {y : K} (j : ℕ), p.eval y ≠ 0 → IsCoprime p ((X - C y) ^ j) := fun j e =>
    ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (mt dvd_iff_isRoot.1 e)).symm.pow_right
  by_cases d0 : D.natDegree = 0
  · exact h.case_large_degree g (by omega)
  obtain ⟨y, hy⟩ := rt D d0
  obtain ⟨h3, l, l0, l1, hl, hn⟩ := h.fin g hy
  have dN := h.degN
  obtain ⟨D1, e1⟩ := dvd_iff_isRoot.2 hy
  have n1 : D1 ≠ 0 := right_ne_zero_of_mul (e1 ▸ h.ne)
  have g1 : D.natDegree = 1 + D1.natDegree := by
    rw [e1, natDegree_mul (X_sub_C_ne_zero y) n1, natDegree_X_sub_C]
  by_cases r1 : D1.eval y = 0
  · obtain ⟨D2, e2⟩ := dvd_iff_isRoot.2 r1
    have h2 : (X - C y) ^ 2 ∣ D := ⟨D2, by rw [e1, e2]; ring⟩
    have g2 : D1.natDegree = 1 + D2.natDegree := by
      rw [e2, natDegree_mul (X_sub_C_ne_zero y) (right_ne_zero_of_mul (e2 ▸ n1)), natDegree_X_sub_C]
    by_cases d2 : D2.natDegree = 0
    · exact h.case_double_pole g h2 (by omega) (by omega)
    obtain ⟨x, hx⟩ := rt D2 d2
    obtain ⟨-, m, m0, m1, hm, -⟩ := h.fin g (y := x) (by simp [e1, e2, hx])
    have := natDegree_le_of_dvd ((cp (p := (X - C y) ^ 2) 3 fun e => h3 (by
      obtain rfl : x = y := by simpa [sub_eq_zero] using e
      obtain ⟨D3, e3⟩ := dvd_iff_isRoot.2 hx
      exact ⟨D3, by rw [e1, e2, e3]; ring⟩)).dvd_of_dvd_mul_left (h2.trans hm)) m0
    rw [natDegree_pow, natDegree_X_sub_C] at this
    omega
  · have := natDegree_le_of_dvd ((cp 3 r1).dvd_of_dvd_mul_left
      ((Dvd.intro_left _ e1.symm).trans hl)) l0
    omega
#print axioms cubic
end ShortAgreementSets

import CubicOrbitCase
/-! Leading parts at a place. -/
open Polynomial
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
local notation "ι" => algebraMap K E
variable {φ : K →+* K} {a0 a1 a2 : E} {N0 N1 N2 D : K[X]} {n : ℕ}

/-- c (Y - a) is integral with nonzero limit l -/
def Nrm (P : Place K E) (a c : E) (l : K[X]) : Prop :=
  (c = 1 ∧ ∃ p, P.Lim a p ∧ l = X - C p) ∨ (c = -a⁻¹ ∧ P.Lim a⁻¹ 0 ∧ l = 1)

section
variable {P : Place K E} {a c c0 c1 c2 : E} {l l0 l1 l2 : K[X]} {p x0 x1 x2 : K}
lemma nrm (P : Place K E) (ha : a ≠ 0) : ∃ c l, c ≠ 0 ∧ Nrm P a c l ∧ P.PLim (C c * (X - C a)) l := by
  rcases P.total a with ⟨p, h⟩ | h
  · exact ⟨1, _, one_ne_zero, Or.inl ⟨rfl, p, h, rfl⟩, by simpa using P.psub P.pX (P.pC h)⟩
  · refine ⟨-a⁻¹, 1, by simpa, Or.inr ⟨rfl, h, rfl⟩,
      P.pcongr (P.psub (P.pC P.one) (P.pmul (P.pC h) P.pX)) ?_ (by simp)⟩
    rw [← inv_mul_cancel₀ ha, map_mul, map_neg]; ring
lemma Nrm.ne (h : Nrm P a c l) : l ≠ 0 ∧ l.natDegree ≤ 1 := by
  rcases h with ⟨-, q, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [X_sub_C_ne_zero]
lemma Nrm.root (h : Nrm P a c l) (e : l.eval p = 0) : c = 1 ∧ P.Lim a p ∧ l = X - C p := by
  rcases h with ⟨h, q, h', rfl⟩ | ⟨-, -, rfl⟩
  · obtain rfl : p = q := by simpa [sub_eq_zero] using e
    exact ⟨h, h', rfl⟩
  · simp at e
lemma Nrm.inf (h : Nrm P a c 1) : c = -a⁻¹ ∧ P.Lim a⁻¹ 0 := by
  rcases h with ⟨-, q, -, e⟩ | h
  · simpa using congrArg (eval q) e
  · exact ⟨h.1, h.2.1⟩
lemma same0 (h2 : Nrm P a c l) (z : x2 ≠ 0) (e : C x0 * ((X - C p) * l) + C x1 * (l * (X - C p)) +
    C x2 * ((X - C p) * (X - C p)) = 0) : l = X - C p := by
  have e' : C (x0 + x1) * l + C x2 * (X - C p) = 0 :=
    mul_left_cancel₀ (X_sub_C_ne_zero p) (by rw [map_add]; linear_combination e)
  have := congrArg (eval p) e'
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero, eval_zero,
    mul_eq_zero] at this
  refine (h2.root (this.resolve_left fun h => ?_)).2.2
  simp [h, z, X_sub_C_ne_zero] at e'
lemma same1 (h1 : Nrm P a1 c1 l1) (h2 : Nrm P a2 c2 l2) (z0 : x0 ≠ 0) (z1 : x1 ≠ 0) (z2 : x2 ≠ 0)
    (e : C x0 * (l1 * l2) + C x1 * (l2 * (X - C p)) + C x2 * ((X - C p) * l1) = 0) :
    l1 = X - C p ∧ l2 = X - C p := by
  have : l1.eval p = 0 ∨ l2.eval p = 0 := by simpa [z0] using congrArg (eval p) e
  rcases this with h | h
  · obtain rfl := (h1.root h).2.2
    exact ⟨rfl, same0 h2 z2 e⟩
  · obtain rfl := (h2.root h).2.2
    exact ⟨same0 (x0 := x0) (x1 := x2) h1 z1 (by linear_combination e), rfl⟩
lemma same (h0 : Nrm P a0 c0 l0) (h1 : Nrm P a1 c1 l1) (h2 : Nrm P a2 c2 l2) (z0 : x0 ≠ 0)
    (z1 : x1 ≠ 0) (z2 : x2 ≠ 0) (e : C x0 * (l1 * l2) + C x1 * (l2 * l0) + C x2 * (l0 * l1) = 0) :
    l1 = l0 ∧ l2 = l0 := by
  rcases id h0 with ⟨-, p, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact same1 h1 h2 z0 z1 z2 e
  rcases id h1 with ⟨-, p, -, rfl⟩ | ⟨-, -, rfl⟩
  · obtain ⟨u, v⟩ := same1 (p := p) h2 h0 z1 z2 z0 (by linear_combination e)
    exact ⟨v.symm, u.trans v.symm⟩
  rcases id h2 with ⟨-, p, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨rfl, (same1 (p := p) h0 h1 z2 z0 z1 (by linear_combination e)).1.symm⟩
  · exact ⟨rfl, rfl⟩
end

/-- the degree claim on `N0` and `D` fails -/
def Bad (N0 D : K[X]) (n : ℕ) : Prop :=
  D.natDegree ≤ n ∧ ¬ (D.natDegree ≤ 2 ∧ N0.natDegree + D.natDegree ≤ n + 2)

namespace Cub
variable [IsAlgClosed K] (h : Cub φ a0 a1 a2 N0 N1 N2 D n) (g : Bad N0 D n)
include h g
lemma bad : Bad N1 D n := by rw [Bad, h.dN]; exact g
lemma nopair {u : K[X]} (h2 : u.natDegree ≤ 2) (hd : D ∣ (N1 - N2) * u)
    (hn : ((N1 - N2) * u).natDegree ≤ n) : u = 0 := by
  by_contra hu
  have h3 := h.degN
  by_cases h0 : N1 - N2 = 0
  · have := natDegree_le_of_dvd (h.pair one_ne_zero (by simp) (by simp [h0])) one_ne_zero
    rw [h0, natDegree_zero] at h3
    rw [natDegree_one] at this
    exact g.2 (by omega)
  · have := natDegree_le_of_dvd (h.pair hu h2 hd) hu
    rw [natDegree_mul h0 hu] at hn
    exact g.2 (by omega)
lemma Cne : N1 - N2 ≠ 0 := fun e =>
  one_ne_zero (h.nopair g (u := 1) (by simp) (by simp [e]) (by simp [e]))
lemma kill {u1 u2 W : K[X]} (h2 : u1.natDegree ≤ 2) (e : u1 + u2 = 0) (e' : W = N1 * u1 + N2 * u2)
    (hd : D ∣ W) (hn : W.natDegree ≤ n) : u1 = 0 ∧ u2 = 0 := by
  obtain rfl : W = (N1 - N2) * u1 := by linear_combination e' + N2 * e
  have := h.nopair g h2 hd hn
  exact ⟨this, by simpa [this] using e⟩

/-- at a place where a0 tends to a pole of ψ_0, all a_j meet and α has no zero entry -/
lemma lead (P : Place K E) (hp : (∃ y, P.Lim a0 y ∧ D.eval y = 0 ∧ N0.eval y ≠ 0) ∨
    (P.Lim a0⁻¹ 0 ∧ n < N0.natDegree)) : ∃ (c0 c1 c2 k : E) (l : K[X]) (x0 x1 x2 : K), k ≠ 0 ∧
    Nrm P a0 c0 l ∧ Nrm P a1 c1 l ∧ Nrm P a2 c2 l ∧ x0 ≠ 0 ∧ x1 ≠ 0 ∧ x2 ≠ 0 ∧ x0 + x1 + x2 = 0 ∧
    P.Lim ((a1 - a2) * c0 / k) x0 ∧ P.Lim ((a2 - a0) * c1 / k) x1 ∧ P.Lim ((a0 - a1) * c2 / k) x2 ∧
    P.PLim (C (c0 * c1 * c2 / k) * Wd a0 a1 a2 N0 N1 N2)
      ((C x2 * (N2 - N0) - C x1 * (N0 - N1)) * (l * l)) := by
  have z0 : a0 ≠ 0 := by simpa using h.t0 0
  obtain ⟨c0, l0, -, m0, p0⟩ := nrm P z0
  obtain ⟨c1, l1, k1, m1, p1⟩ := nrm P (show a1 ≠ 0 by simpa using h.t1 0)
  obtain ⟨c2, l2, -, m2, p2⟩ := nrm P (show a2 ≠ 0 by simpa using h.t2 0)
  obtain ⟨k, x0, x1, x2, hk, q0, q1, q2, hx⟩ := P.max3 ((a1 - a2) * c0) ((a2 - a0) * c1)
    ((a0 - a1) * c2) (mul_ne_zero (sub_ne_zero.2 h.n2) k1)
  have u0 := P.pmul (P.pC q0) (P.pmul p1 p2)
  have u1 := P.pmul (P.pC q1) (P.pmul p2 p0)
  have u2 := P.pmul (P.pC q2) (P.pmul p0 p1)
  have w := P.pcongr (p' := C (c0 * c1 * c2 / k) * Wd a0 a1 a2 N0 N1 N2) (P.padd (P.padd
    (P.pmul (P.pmap N0) u0) (P.pmul (P.pmap N1) u1)) (P.pmul (P.pmap N2) u2))
    (by simp only [Wd, div_eq_mul_inv, map_mul]; ring) rfl
  have s := P.pcongr (p' := C (c0 * c1 * c2 / k * -((a0 - a1) * (a1 - a2) * (a2 - a0))))
    (P.padd (P.padd u0 u1) u2) (by simp only [div_eq_mul_inv, map_mul, map_neg, map_sub]; ring) rfl
  have wn := (natDegree_C_mul_le (c0 * c1 * c2 / k) _).trans h.deg
  have hd := P.pdvd w (h.dvd.mul_left _)
  have hn := P.pdeg w wn
  have sC := eq_C_of_natDegree_le_zero (P.pdeg s (natDegree_C _).le)
  have s0 : C x0 * (l1 * l2) + C x1 * (l2 * l0) + C x2 * (l0 * l1) = 0 := by
    rw [sC, C_eq_zero]
    rcases hp with ⟨y, hy, d, d'⟩ | ⟨hy, d⟩
    · obtain rfl : l0 = X - C y := by
        rcases m0 with ⟨-, q, h', rfl⟩ | m
        · rw [P.uniq hy h']
        · exact (P.not_both z0 hy m.2.1).elim
      have e1 := eval_eq_zero_of_dvd_of_eval_eq_zero hd d
      have e2 := congrArg (eval y) sC
      rw [eval_C] at e2
      rw [← e2]
      simpa [d'] using e1
    · have e1 := P.top w (wn.trans d.le) z0 hy
      have e2 := P.top (P.pmap N0) (natDegree_map_le) z0 hy
      have e3 := s 0
      rw [coeff_C_zero] at e3
      rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt d)] at e1
      exact (mul_eq_zero.1 (P.eq (P.mul e3 e2) e1 (by simp [Wd, -map_sub]; ring))).resolve_right
        (leadingCoeff_ne_zero.2 fun e => by simp [e] at d)
  have dg : ∀ (x : K) {l l' : K[X]}, l.natDegree ≤ 1 → l'.natDegree ≤ 1 →
      (C x * (l * l')).natDegree ≤ 2 := fun x l l' a b =>
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
  obtain ⟨⟨b0, d0⟩, ⟨b1, d1⟩, b2, d2⟩ := And.intro m0.ne (And.intro m1.ne m2.ne)
  have y0 : x0 ≠ 0 := fun e => by
    have := h.kill g (dg x1 d2 d0) (u2 := C x2 * (l0 * l1)) (by simpa [e] using s0)
      (by simp [e]) hd hn
    simp_all
  have y1 : x1 ≠ 0 := fun e => by
    have := h.shift.kill (h.bad g) (dg x2 d0 d1) (u2 := C x0 * (l1 * l2))
      (by rw [← s0]; simp [e, add_comm]) (by simp [e, add_comm]) hd hn
    simp_all
  have y2 : x2 ≠ 0 := fun e => by
    have := h.shift.shift.kill (h.shift.bad (h.bad g)) (dg x0 d1 d2) (u2 := C x1 * (l2 * l0))
      (by simpa [e] using s0) (by simp [e]) hd hn
    simp_all
  obtain ⟨rfl, rfl⟩ := same m0 m1 m2 y0 y1 y2 s0
  refine ⟨c0, c1, c2, k, _, x0, x1, x2, hk, m0, m1, m2, y0, y1, y2, ?_, q0, q1, q2,
    P.pcongr w rfl (by linear_combination N0 * s0)⟩
  rw [← add_mul, ← add_mul, ← map_add, ← map_add] at s0
  simpa [b0, -map_add] using s0
end Cub
end ShortAgreementSets

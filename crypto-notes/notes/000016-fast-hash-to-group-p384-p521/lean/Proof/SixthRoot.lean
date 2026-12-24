import Proof.Sum
import Proof.FourthRoot.Code
import Proof.Instances
import Mathlib.Tactic.ComputeDegree

/-! # Icart's map plus the total branch, by one sixth root (p = 11 mod 12) -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

/-- The cube root, for p = 2 mod 3. -/
def cubeRoot (a : C.F) : C.F := a ^ ((2 * C.p - 1) / 3)

/-- Icart's map for a = -3. -/
noncomputable def icart (u : C.F) : C.Point :=
  let v : C.F := (3 * -3 - u ^ 4) / (6 * u)
  let x := cubeRoot (v ^ 2 - (C.b : C.F) - u ^ 6 / 27) + u ^ 2 / 3
  if u = 0 then 0 else toPt (x, u * x + v, 1)

namespace Consts
variable (k : Consts C)

/-- The two points. -/
noncomputable def sixthParts (t u : C.F) : (C.F × C.F × C.F) × (C.F × C.F × C.F) :=
  let t := if t = 0 then 1 else t
  let T := t ^ 2
  let A := 2 * t * (1 - 4 * C.b * T + 18 * T ^ 2 - 27 * T ^ 4)
  let U := u ^ 2
  let x := k.x0 + k.eta * U
  let m := A * g C x
  let l := A * m
  let c := m ^ 2 * l
  let z := c ^ ((C.p + 1) / 12)
  let y := z ^ 3
  let sq := y ^ 2 = c
  let r := if sq then z ^ 2 else -z ^ 2
  let a := t * m
  let w := 3 * T * a
  let f := l * if sq then 1 else -u
  ((r + 2 * w, 3 * t * (r + w) - m, 2 * a),
    (f * (if sq then x else k.x1 * U - k.eta), if sq ∧ odd u then -y else y, f * if sq then 1 else U))

/-- The homogeneous output. -/
noncomputable def sixthCode (t u : C.F) : C.F × C.F × C.F :=
  addProj (k.sixthParts t u).1 (k.sixthParts t u).2

/-- The map that the code computes. -/
noncomputable def sixthMap (tu : C.F × C.F) : C.Point :=
  icart (3 * if tu.1 = 0 then 1 else tu.1) + k.mapTotal tu.2

end Consts

private theorem pow_two_mul_sub_one (a : C.F) : a ^ (2 * C.p - 1) = a := by
  have := C.three_lt_p
  by_cases h : a = 0
  · rw [h, zero_pow (by omega)]
  · rw [show 2 * C.p - 1 = (C.p - 1) * 2 + 1 by omega, pow_succ, pow_mul,
      ZMod.pow_card_sub_one_eq_one h, one_pow, one_mul]

theorem cubeRoot_cube (hp : C.p % 3 = 2) (a : C.F) : cubeRoot a ^ 3 = a := by
  rw [cubeRoot, ← pow_mul, show (2 * C.p - 1) / 3 * 3 = 2 * C.p - 1 by omega, pow_two_mul_sub_one]

theorem cubeRoot_of_cube (hp : C.p % 3 = 2) (a : C.F) : cubeRoot (a ^ 3) = a := by
  rw [cubeRoot, ← pow_mul, show 3 * ((2 * C.p - 1) / 3) = 2 * C.p - 1 by omega, pow_two_mul_sub_one]

/-- Icart's point, from any cube root d of the radicand. -/
theorem icart_isAff (hp : C.p % 3 = 2) {u d : C.F} (hu : u ≠ 0)
    (hd : d ^ 3 = ((3 * -3 - u ^ 4) / (6 * u)) ^ 2 - C.b - u ^ 6 / 27) :
    IsAff (icart u) (d + u ^ 2 / 3) (u * (d + u ^ 2 / 3) + (3 * -3 - u ^ 4) / (6 * u)) := by
  have h2 := C.two_ne_zero'
  have h3 := C.three_ne_zero'
  simp only [icart, if_neg hu, ← hd, cubeRoot_of_cube hp]
  refine (plain_pt ?_).2
  obtain ⟨v, hv⟩ : ∃ v, v = (3 * -3 - u ^ 4) / (6 * u) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ 2 / 3 := ⟨_, rfl⟩
  have e6 : u ^ 6 / 27 = w ^ 3 := by
    rw [hw, div_pow, ← pow_mul]; norm_num
  have ew : u ^ 2 = 3 * w := by rw [hw]; field_simp
  have ev : 2 * u * v = -3 - 3 * w ^ 2 := by
    have h6 : (6 : C.F) ≠ 0 := by rw [show (6 : C.F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
    apply mul_left_cancel₀ h3
    have : v * (6 * u) = 3 * -3 - u ^ 4 := by rw [hv]; field_simp
    linear_combination this - (u ^ 2 + 3 * w) * ew
  rw [← hv, e6] at hd
  rw [← hv, ← hw]
  unfold g
  linear_combination -hd + (d + w) ^ 2 * ew + (d + w) * ev

open Polynomial in
/-- Every point has at most four preimages under Icart's map. -/
theorem fibre_icart_le (hp : C.p % 3 = 2) (P : C.Point) : fibre (icart (C := C)) P ≤ 4 := by
  have h2 := C.two_ne_zero'
  have h3 := C.three_ne_zero'
  have aff {u : C.F} (hu : u ≠ 0) := icart_isAff hp hu (cubeRoot_cube hp _)
  rw [fibre_eq]
  by_cases hP : P = 0
  · refine (card_le_one.2 fun a ha b hb => ?_).trans (by norm_num)
    have z {u : C.F} (h : icart u = P) : u = 0 := by_contra fun hu => (aff hu).ne_zero (h.trans hP)
    rw [z (mem_filter.1 ha).2, z (mem_filter.1 hb).2]
  · let f : C.F[X] := X ^ 4 - Polynomial.C (6 * xOf P) * X ^ 2 + Polynomial.C (6 * yOf P) * X + Polynomial.C 9
    have hd : f.natDegree = 4 := by simp only [f]; compute_degree!
    have hf : f ≠ 0 := fun e => by rw [e] at hd; simp at hd
    refine le_trans (card_le_card (t := f.roots.toFinset) fun u hu => ?_)
      ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans hd.le))
    have e := (mem_filter.1 hu).2
    have hu0 : u ≠ 0 := by rintro rfl; exact hP (by simpa [icart] using e.symm)
    obtain ⟨ex, ey⟩ := IsAff.xOf_eq (e ▸ aff hu0)
    rw [← ex] at ey
    have h6 : (6 : C.F) ≠ 0 := by rw [show (6 : C.F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
    have : (yOf P - u * xOf P) * (6 * u) = 3 * -3 - u ^ 4 := by rw [ey]; field_simp; ring
    simp only [Multiset.mem_toFinset, mem_roots hf, IsRoot, f, eval_add, eval_sub, eval_mul, eval_pow,
      eval_X, eval_C]
    linear_combination this

/-- Icart's point at u = 3t, from a cube root of A. -/
theorem icart_three_mul (hp : C.p % 3 = 2) {t ρ : C.F} (ht : t ≠ 0)
    (h : ρ ^ 3 = 2 * t * (1 - 4 * C.b * t ^ 2 + 18 * (t ^ 2) ^ 2 - 27 * (t ^ 2) ^ 4)) :
    IsAff (icart (3 * t)) ((ρ + 6 * t ^ 3) / (2 * t)) ((3 * t * ρ + 9 * t ^ 4 - 1) / (2 * t)) := by
  have h2 := C.two_ne_zero'
  have h3 := C.three_ne_zero'
  have e1 : (3 * -3 - (3 * t) ^ 4) / (6 * (3 * t)) = -(1 + 9 * t ^ 4) / (2 * t) := by
    rw [div_eq_div_iff _ (mul_ne_zero h2 ht)]
    · ring
    · rw [show 6 * (3 * t) = 2 * 3 * 3 * t by ring]; positivity
  have e2 : (3 * t) ^ 6 / 27 = 27 * t ^ 6 := by
    rw [div_eq_iff (by rw [show (27 : C.F) = 3 ^ 3 by norm_num]; exact pow_ne_zero _ h3)]; ring
  have e3 : (3 * t) ^ 2 / 3 = 3 * t ^ 2 := by rw [div_eq_iff h3]; ring
  have := icart_isAff hp (u := 3 * t) (d := ρ / (2 * t)) (mul_ne_zero h3 ht) (by
    rw [e1, e2, div_pow, h]; field_simp; ring)
  rw [e1, e3] at this
  convert this using 1 <;> field_simp <;> ring

/-- The radicand vanishes only at points of order three. -/
theorem sixth_radicand_ne_zero (hp : C.p % 3 = 2) (hn : ¬3 ∣ C.n) {t : C.F} (ht : t ≠ 0) :
    2 * t * (1 - 4 * C.b * t ^ 2 + 18 * (t ^ 2) ^ 2 - 27 * (t ^ 2) ^ 4) ≠ 0 := fun e => by
  have h2 := C.two_ne_zero'
  have h := icart_three_mul hp (ρ := 0) ht (by rw [e]; ring)
  have hy := mul_ne_zero h2 ((IsAff.xOf_eq h).2 ▸ yOf_ne_zero h.ne_zero)
  have hd := h.double (l := 3 * t) hy (by field_simp; ring)
  have e1 : (3 * t) ^ 2 - 2 * ((0 + 6 * t ^ 3) / (2 * t)) = (0 + 6 * t ^ 3) / (2 * t) := by
    field_simp; ring
  rw [e1, sub_self] at hd
  have h3 : 3 • icart (3 * t) = 0 := by
    rw [succ_nsmul, two_nsmul, hd.point_eq (by simpa using h.neg), neg_add_cancel]
  have d1 := addOrderOf_dvd_of_nsmul_eq_zero h3
  have d2 : addOrderOf (icart (3 * t)) ∣ C.n := card_point (C := C) ▸ addOrderOf_dvd_card
  rcases (Nat.dvd_prime Nat.prime_three).1 d1 with q | q
  · exact h.ne_zero (AddMonoid.addOrderOf_eq_one_iff.1 q)
  · exact hn (q ▸ d2)

/-- One power gives a cube root of A and the square root of h or -h. -/
theorem sixth_root (hp : C.p % 12 = 11) {A h : C.F} (hA : A ≠ 0) (hh : h ≠ 0) :
    let c := (A * h) ^ 2 * (A * (A * h))
    let z := c ^ ((C.p + 1) / 12)
    ((z ^ 3) ^ 2 = c ↔ IsSquare h) ∧ z ^ 3 = (if IsSquare h then 1 else -1) * (A * (A * h) * root h) ∧
      (if IsSquare h then z ^ 2 else -z ^ 2) ^ 3 = A * (A * h) ^ 3 := by
  intro c z
  obtain ⟨j, hj⟩ : ∃ j, C.p = 12 * j + 11 := ⟨C.p / 12, by omega⟩
  have hc : c ≠ 0 := by positivity
  have fA : A ^ (12 * j + 10) = 1 := by
    rw [← ZMod.pow_card_sub_one_eq_one hA]; congr 1; omega
  have χ : h ^ (6 * j + 5) = if IsSquare h then 1 else -1 := by
    rw [show 6 * j + 5 = C.p / 2 by omega]
    split_ifs with q
    · exact (ZMod.euler_criterion C.p hh).1 q
    · exact (ZMod.pow_div_two_eq_neg_one_or_one C.p hh).resolve_left
        fun e => q ((ZMod.euler_criterion C.p hh).2 e)
  have e3 : z ^ 3 = (if IsSquare h then 1 else -1) * (A * (A * h) * root h) := by
    rw [← χ, root, show (C.p + 1) / 4 = 3 * j + 3 by omega, ← one_mul (_ * _), ← fA]
    simp only [z, c, show (C.p + 1) / 12 = j + 1 by omega]
    ring
  have e6 : (z ^ 3) ^ 2 = if IsSquare h then c else -c := by
    rw [e3]
    split_ifs with q
    · linear_combination (A * (A * h)) ^ 2 * root_sq_of_isSquare q
    · linear_combination (A * (A * h)) ^ 2 * root_sq_of_not q
  refine ⟨?_, e3, ?_⟩
  · rw [e6]; split_ifs with q
    · simp [q]
    · simp [q, (ne_neg_self' hc).symm]
  · split_ifs at e6 ⊢
    · linear_combination e6
    · linear_combination -e6

namespace Consts
variable (k : Consts C)

theorem sixthParts_reps (hp : C.p % 12 = 11) (hn : ¬3 ∣ C.n) (t u : C.F) :
    Reps (icart (3 * if t = 0 then 1 else t)) (k.sixthParts t u).1 ∧ Reps (k.mapTotal u) (k.sixthParts t u).2 := by
  simp only [sixthParts]
  have ht : (if t = 0 then 1 else t) ≠ 0 := by split_ifs with h <;> simp [h]
  generalize (if t = 0 then 1 else t) = t at ht
  have h2 := C.two_ne_zero'
  have hA := sixth_radicand_ne_zero (by omega) hn ht
  have hI := fun ρ => icart_three_mul (by omega) (ρ := ρ) ht
  generalize 2 * t * (1 - 4 * C.b * t ^ 2 + 18 * (t ^ 2) ^ 2 - 27 * (t ^ 2) ^ 4) = A at *
  have hh := g_ne_zero (C := C) (k.x0 + k.eta * u ^ 2)
  obtain ⟨a1, a2, a3⟩ := sixth_root hp hA hh
  have G1 := k.mapTotal_sq u
  have G2 := k.mapTotal_nsq u
  have G3 := k.ne_zero_of_not_isSquare u
  generalize g C (k.x0 + k.eta * u ^ 2) = h at *
  simp only [a1]
  generalize ((A * h) ^ 2 * (A * (A * h))) ^ ((C.p + 1) / 12) = z at *
  constructor
  · generalize (if IsSquare h then z ^ 2 else -z ^ 2) = r at *
    refine Or.inr ⟨_, _, hI (r / (A * h)) (by rw [div_pow, a3]; field_simp), by positivity, ?_, ?_⟩ <;>
      simp only <;> field_simp <;> ring
  · rw [a2]
    by_cases q : IsSquare h
    · refine Or.inr ⟨_, _, G1 q, by simp [q, hA, hh], ?_, ?_⟩ <;>
        simp only [q, if_true, true_and]
      · ring
      · split_ifs <;> ring
    · have hu := G3 q
      refine Or.inr ⟨_, _, G2 q, by simp [q, hA, hh, hu], ?_, ?_⟩ <;>
        simp only [q, if_false, false_and] <;> field_simp

/-- On every input the code returns a valid triple of the sum of the two points. -/
theorem sixthCode_reps (hp : C.p % 12 = 11) (hn : ¬3 ∣ C.n) (t u : C.F) :
    Reps (k.sixthMap (t, u)) (k.sixthCode t u) :=
  addProj_reps (k.sixthParts_reps hp hn t u).1 (k.sixthParts_reps hp hn t u).2

theorem collisions_sixth_le (hp : C.p % 3 = 2) :
    collisions (fun t : C.F => icart (3 * if t = 0 then 1 else t)) ≤ 4 * C.p + 5 := by
  have := collisions_le_of_exception (f := fun t : C.F => icart (3 * if t = 0 then 1 else t)) (m := 4) {0}
    fun P S hS => le_trans ?_ (fibre_icart_le hp P)
  · simpa [card_F] using this
  · rw [fibre_eq]
    refine card_le_card_of_injOn (3 * ·) (fun t ht => ?_) fun a _ b _ e => mul_left_cancel₀ C.three_ne_zero' e
    obtain ⟨h, e⟩ := hS t ht
    simpa [mem_singleton.not.1 h] using e

/-- The distance from uniform; the leading term is sqrt 3 / sqrt p. -/
theorem tv_sixthMap_le (hp : C.p % 3 = 2) :
    tv k.sixthMap ≤ (2 * √(C.p : ℝ) + 3) * √(C.n * (4 * C.p + 5) - C.p ^ 2) / (2 * C.p * C.p) := by
  have e : k.sixthMap = (fun c : C.F × C.F => k.mapTotal c.1 + icart (3 * if c.2 = 0 then 1 else c.2)) ∘ Prod.swap :=
    funext fun c => add_comm _ _
  rw [e, tv_comp _ Prod.swap_bijective]
  refine (k.tv_mapTotal_add_le fun t : C.F => icart (3 * if t = 0 then 1 else t)).trans ?_
  have : (collisions (fun t : C.F => icart (3 * if t = 0 then 1 else t)) : ℝ) ≤ 4 * C.p + 5 := by
    exact_mod_cast collisions_sixth_le hp
  rw [card_F]; gcongr

end Consts
end HashToGroup.Proof

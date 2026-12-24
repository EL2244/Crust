import Proof.Claims.Sums
import Proof.Program.InPower
/-! # The affine form of the sixth-root map: the two points, and what the power gives -/
namespace HashToGroup.SixthRoot
open Standards InPower
open HashToGroup.Program (numeral)
open Rfc9380 (CMOV)
attribute [local instance] Admissible.oddOrder

section
variable {F : Type} [Field F]

/-- The root j, the inverse i and the cube root ξ, from s = c^((p − 11)/12); ε is the symbol of h. -/
theorem power {t f h M ξ y ε s z A k l ik i : F} (hε : ε ^ 2 = 1) (hy : y ^ 2 = ε * h) (hξ : 4 * t ^ 2 * ξ ^ 3 = f)
    (hA : A = f * M ^ 2 * (2 * (t * M))) (hk : k = A * h) (hl : l = A * k) (l0 : l ≠ 0) (hz : z = k ^ 2 * s * l)
    (z2 : z ^ 2 = ε * (k * (2 * t * ξ * M))) (z3 : z ^ 3 = ε * (l * y)) (hik : ik = k * l * (s * z ^ 2) ^ 2)
    (hi : i = f * M ^ 2 * (h * (ε * ik))) :
    z ^ 2 * (k ^ 2 * s) = ε * y ∧ 2 * (t * i) * M = 1 ∧ z ^ 2 * ik * i = ξ := by
  have k0 : k ≠ 0 := right_ne_zero_of_mul (hl ▸ l0)
  have j : z ^ 2 * (k ^ 2 * s) = ε * y := mul_left_cancel₀ l0 (by rw [hz] at z3 ⊢; linear_combination z3)
  have e : ik * k = ε := mul_left_cancel₀ (pow_ne_zero 2 k0) (by
    have : (z ^ 2 * (k ^ 2 * s)) ^ 2 = ε * h := by rw [j]; linear_combination ε ^ 2 * hy + ε * h * hε
    rw [hik]; linear_combination l * this + ε * h * hl - ε * k * hk)
  have m : 2 * (t * i) * M = 1 := by rw [hi]; linear_combination ε * e + hε - ε * ik * (hk + h * hA)
  exact ⟨j, m, by linear_combination ik * i * z2 + 2 * t * ξ * M * i * (ε * e + hε) + ξ * m⟩

theorem chord_of_inverse {x₁ y₁ x₂ y₂ a : F} (h : a * (x₂ - x₁) = 1) :
    chord x₁ y₁ x₂ y₂ =
      let l := a * (y₂ - y₁)
      let x := l ^ 2 - x₁ - x₂
      (x, l * (x₁ - x) - y₁) := by
  rw [chord, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left h]

end

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} [Admissible E] {t u A h z ρ : GF p}

omit [Admissible E] in
theorem sqrt_sq (hp : p % 8 = 7) (a : GF p) : (SQRT a).2 ^ 2 = CNEG a !(SQRT a).1 := by
  obtain ⟨e, -, h, -⟩ := Claim.sqrt hp a
  rw [h, e]; cases IS_SQUARE a <;> rfl

theorem total_ne (u : GF p) : (TOTAL E u).2.2 ≠ 0 := fun e => by
  obtain ⟨r, n, -⟩ := Claim.Sums.total_branch E u
  exact n (Subtype.ext (r.affine_eq.symm.trans (if_pos e)))

variable (hp : p % 12 = 11)
include hp

omit [Admissible E] in
theorem cube_root (a : GF p) : (a ^ 3) ^ ((2 * p - 1) / 3) = a := by
  rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = (p - 1) * 2 + 1 by omega, pow_succ]
  by_cases h : a = 0
  · rw [h, mul_zero]
  · rw [pow_mul, fermat h, one_pow, one_mul]

omit [Admissible E] in
theorem cube_inj {a b : GF p} (h : a ^ 3 = b ^ 3) : a = b := by rw [← cube_root hp a, h, cube_root hp]

omit [Admissible E] in
/-- One power gives the cube root of A and the square root of h or −h. -/
theorem sixth (E : Weierstrass (GF p)) [Admissible E] (hA : A ≠ 0) (hh : h ≠ 0) (hρ : ρ ^ 3 = A)
    (hz : z = ((A * h) ^ 2 * (A * (A * h))) ^ ((p + 1) / 12)) :
    z ^ 2 = CNEG (A * h * ρ) (!(SQRT h).1) ∧ z ^ 3 = CNEG (A * (A * h) * (SQRT h).2) (!(SQRT h).1) := by
  have T := twin E
  obtain ⟨-, a, b⟩ := HashToGroup.Proof.sixth_root (C := curve E) hp ((map_ne_zero T.φ).2 hA) ((map_ne_zero T.φ).2 hh)
  have e : (SQRT h).1 ↔ IsSquare (T.φ h) := by rw [(Claim.sqrt (Admissible.p_mod E) h).1, T.IS_SQUARE_iff]
  simp only [← e, T.p_eq, ← T.φ_SQRT, ← map_mul, ← map_pow, ← hz] at a b
  cases q : (SQRT h).1 <;> simp only [q, reduceCtorEq, if_true, if_false, one_mul, neg_mul, ← map_neg, ← map_pow,
    ← T.eq_iff] at a b <;> refine ⟨?_, a⟩
  · exact neg_eq_iff_eq_neg.1 (cube_inj hp (by rw [b, ← hρ]; ring))
  · exact cube_inj hp (by rw [b, ← hρ]; show _ = (_ * _) ^ 3; ring)

variable (E) in
theorem radicand_ne (h3 : ¬3 ∣ N E) (ht : t ≠ 0) : 1 - 4 * E.b * t ^ 2 + 18 * t ^ 4 - 27 * t ^ 8 ≠ 0 := fun e => by
  have T := twin E
  refine HashToGroup.Proof.sixth_radicand_ne_zero (C := curve E) (by rw [T.p_eq]; omega) h3 ((map_ne_zero T.φ).2 ht) ?_
  have := congrArg T.φ e
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_zero, map_ofNat, T.φ_b] at this
  linear_combination 2 * T.φ t * this

variable (E) in
/-- Icart's point at 3t. -/
theorem icart_eq (ht : t ≠ 0) : ∃ ξ, 4 * t ^ 2 * ξ ^ 3 = 1 - 4 * E.b * t ^ 2 + 18 * t ^ 4 - 27 * t ^ 8 ∧
    ICART E (3 * t) = some (ξ + 3 * t ^ 2, 3 * t * (ξ + 3 * t ^ 2) - (9 * t ^ 4 + 1) / (2 * t)) := by
  have h2 : (2 : GF p) ≠ 0 := GF.two_ne_zero'
  have h3 : (3 : GF p) ≠ 0 := by
    have T := twin E
    exact (map_ne_zero T.φ).1 (map_ofNat T.φ 3 ▸ (curve E).three_ne_zero')
  have v : (3 * E.a - (3 * t) ^ 4) / (6 * (3 * t)) = -((9 * t ^ 4 + 1) / (2 * t)) := by
    rw [Admissible.a_eq, numeral, show (6 : GF p) = 2 * 3 by norm_num]; field_simp; ring
  have a : (3 * t) ^ 6 / 27 = 27 * t ^ 6 := by rw [show (27 : GF p) = 3 ^ 3 by norm_num]; field_simp
  have b : (3 * t) ^ 2 / 3 = 3 * t ^ 2 := by field_simp
  refine ⟨_, ?_, by simp only [ICART, numeral, v, a, b, if_neg (mul_ne_zero h3 ht), ← sub_eq_add_neg]; rfl⟩
  rw [← pow_mul, mul_comm _ 3, pow_mul, cube_root hp]; field_simp; ring

/-- The triple of the projective form stands for the sum of the two points. -/
theorem stands_MAP (h3 : ¬3 ∣ N E) (t u : GF p) :
    Code.Stands (MAP E (t, u)) (E.add (ICART E (3 * CMOV t 1 (t = 0))) (affine (TOTAL E u))) := by
  have := Program.represents_iff.1 (Claim.Sums.sixth_root E hp h3 t u)
  rw [toPoint_val ((Claim.Sums.icart E (by omega)).1 _)] at this
  rw [(Claim.Sums.total_branch E u).1.affine_eq]; exact this

theorem almost_eq {x₁ y₁ x₂ y₂ : GF p} (e₁ : ICART E (3 * CMOV t 1 (t = 0)) = some (x₁, y₁))
    (e₂ : affine (TOTAL E u) = some (x₂, y₂)) : ALMOST E (t, u) = if x₁ = x₂ then none else some (chord x₁ y₁ x₂ y₂) := by
  have c₁ := e₁ ▸ (Claim.Sums.icart E (by omega)).1 _
  have c₂ := e₂ ▸ (Claim.Sums.total_branch E u).1.affine_eq ▸ (totalBranch E u).2
  simp only [ALMOST, numeral, e₁, e₂, add_unless_eq c₁ c₂]

variable {t₀ ξ f x n : GF p} (ht : t = CMOV t₀ 1 (t₀ = 0)) (hξ : 4 * t ^ 2 * ξ ^ 3 = f) {y₁ : GF p}
  (hI : ICART E (3 * t) = some (ξ + 3 * t ^ 2, y₁)) (hx : x = X0 E + ETA E * u ^ 2) (hn : n = X1 E * u ^ 2 - ETA E)
include ht hξ hI hx hn

/-- Each factor of the denominator vanishes only in its own branch, and there where the abscissas are equal. -/
theorem branch_p (q : (SQRT (g E x)).1 = true) :
    4 * t ^ 2 * (n - 3 * t ^ 2 * u ^ 2) ^ 3 - f * (u ^ 2) ^ 3 ≠ 0 ∧
      ALMOST E (t₀, u) = if 4 * t ^ 2 * (x - 3 * t ^ 2) ^ 3 - f = 0 then none
        else some (chord (ξ + 3 * t ^ 2) y₁ x (CNEG (SQRT (g E x)).2 (odd u))) := by
  have T : 4 * t ^ 2 ≠ 0 := by
    rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring]; exact pow_ne_zero 2 (mul_ne_zero GF.two_ne_zero' (ht ▸ Program.cmov_ne t₀))
  have s := sqrt_sq (Admissible.p_mod E) (g E x)
  obtain ⟨-, η, -, til⟩ := Claim.tiling E
  refine ⟨fun e => ?_, ?_⟩
  · have e : n - 3 * t ^ 2 * u ^ 2 = ξ * u ^ 2 := cube_inj hp (mul_left_cancel₀ T (by linear_combination e - u ^ 6 * hξ))
    have hu : u ≠ 0 := fun z => Claim.no_root E _ (η.trans (by
      rw [show ETA E = 0 by rw [hn, z] at e; linear_combination -e]; ring))
    have c := (Claim.onCurve_iff E ..).1 (hI ▸ (Claim.Sums.icart E (by omega)).1 _)
    rw [show ξ + 3 * t ^ 2 = X1 E - ETA E / u ^ 2 by field_simp; linear_combination hn - e, til _ (pow_ne_zero 2 hu), ← hx,
      eq_div_iff (by positivity)] at c
    rw [q] at s
    have := (anisotropic (p := p) (by omega) (y₁ * u ^ 3) _ (by rw [s]; show _ + g E x = 0; linear_combination c)).2
    exact Claim.no_root E x (by rw [this] at s; simpa [CNEG, CMOV] using s.symm)
  · rw [almost_eq hp (by rw [← ht, hI]) (x₂ := x) (y₂ := CNEG (SQRT (g E x)).2 (odd u))
      (by simp [TOTAL, ← hx, q, CMOV, affine])]
    refine if_congr ⟨fun e => by rw [← e, ← hξ]; ring, fun e => ?_⟩ rfl rfl
    linear_combination cube_inj hp (a := ξ) (b := x - 3 * t ^ 2) (mul_left_cancel₀ T (by linear_combination hξ - e))

theorem branch_m (q : (SQRT (g E x)).1 = false) :
    u ≠ 0 ∧ 4 * t ^ 2 * (x - 3 * t ^ 2) ^ 3 - f ≠ 0 ∧
      ALMOST E (t₀, u) = if 4 * t ^ 2 * (n - 3 * t ^ 2 * u ^ 2) ^ 3 - f * (u ^ 2) ^ 3 = 0 then none
        else some (chord (ξ + 3 * t ^ 2) y₁ (n / u ^ 2) ((SQRT (g E x)).2 / u ^ 3)) := by
  have T : 4 * t ^ 2 ≠ 0 := by
    rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring]; exact pow_ne_zero 2 (mul_ne_zero GF.two_ne_zero' (ht ▸ Program.cmov_ne t₀))
  have s := sqrt_sq (Admissible.p_mod E) (g E x)
  have hu : u ≠ 0 := right_ne_zero_of_mul (by simpa only [TOTAL, ← hx, q, CMOV, if_true] using total_ne (E := E) u)
  refine ⟨hu, fun e => ?_, ?_⟩
  · have e : ξ = x - 3 * t ^ 2 := cube_inj hp (mul_left_cancel₀ T (by linear_combination hξ - e))
    have c := (Claim.onCurve_iff E ..).1 (hI ▸ (Claim.Sums.icart E (by omega)).1 _)
    rw [e, sub_add_cancel] at c
    rw [q] at s
    have := (anisotropic (p := p) (by omega) y₁ _ (by rw [s, c]; exact add_neg_cancel _)).1
    exact Claim.no_root E x (by rw [← c, this]; ring)
  · rw [almost_eq hp (by rw [← ht, hI]) (x₂ := n / u ^ 2) (y₂ := (SQRT (g E x)).2 / u ^ 3)
      (by simp [TOTAL, ← hx, ← hn, q, CMOV, CNEG, affine, hu]; constructor <;> field_simp)]
    simp only [eq_div_iff (pow_ne_zero 2 hu)]
    refine if_congr ⟨fun e => by rw [← e, ← hξ]; ring, fun e => ?_⟩ rfl rfl
    linear_combination cube_inj hp (a := ξ * u ^ 2) (b := n - 3 * t ^ 2 * u ^ 2)
      (mul_left_cancel₀ T (by linear_combination u ^ 6 * hξ - e))

end HashToGroup.SixthRoot

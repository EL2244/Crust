import Proof.SixthRoot
import Proof.TotalBranch
import Proof.Decimal

/-! # Sums of two maps: numbers for P-384 and P-521 -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

/-- The bound for sums, from integers r and s above the two square roots, with the bias of reading bytes. -/
theorem sum_bound_le_rpow (C : Curve) (κ r s : ℕ) {m : ℕ} {e : ℝ} (he : e = m / 1000)
    (h : C.p ≤ r ^ 2 ∧ C.n * κ ≤ s ^ 2 + C.p ^ 2 ∧ 0 < 2 * C.p * C.p * 2 ^ C.bits ∧
      ((2 * r + 3) * s * 2 ^ C.bits + 2 * (2 ^ C.bits - C.p) * (2 * C.p * C.p)) ^ 1000 * 2 ^ m
        ≤ (2 * C.p * C.p * 2 ^ C.bits) ^ 1000) :
    (2 * √(C.p : ℝ) + 3) * √(C.n * κ - C.p ^ 2) / (2 * C.p * C.p)
      + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) ≤ 2 ^ (-e) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h1 : √(C.p : ℝ) ≤ r := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast h.1⟩
  have h2 : √((C.n : ℝ) * κ - C.p ^ 2) ≤ s :=
    Real.sqrt_le_iff.2 ⟨by positivity, sub_le_iff_le_add.2 (by exact_mod_cast h.2.1)⟩
  refine le_trans ?_ (div_le_rpow he h.2.2)
  push_cast [Nat.cast_sub C.p_upper.le]
  calc _ ≤ (2 * (r : ℝ) + 3) * s / (2 * C.p * C.p) + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by gcongr
    _ = _ := by field_simp

/-- The total branch plus a map with at most κ collisions, from bytes. -/
theorem Consts.tv_bytes_mapTotal_add_le [C.Layout] (k : Consts C) (f : C.F → C.Point) {κ : ℕ} (h : collisions f ≤ κ) :
    tv (fromBytes fun c => k.mapTotal c.1 + f c.2)
      ≤ (2 * √(C.p : ℝ) + 3) * √(C.n * κ - C.p ^ 2) / (2 * C.p * C.p)
        + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  refine (tv_fromBytes_le _).trans (add_le_add_left ((k.tv_mapTotal_add_le f).trans ?_) _)
  rw [card_F]; gcongr

theorem Consts.collisions_mapTotal_le_nat (k : Consts C) {r : ℕ} (h : C.p ≤ r ^ 2) :
    collisions k.mapTotal ≤ (3 * C.p + 1) / 2 + 19 * r := by
  have h1 : √(C.p : ℝ) ≤ r := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast h⟩
  have h2 : (2 * collisions k.mapTotal : ℝ) ≤ 3 * C.p + 1 + 38 * r := by linarith [k.collisions_mapTotal_le]
  have h3 : 2 * collisions k.mapTotal ≤ 3 * C.p + 1 + 38 * r := by exact_mod_cast h2
  omega

theorem Consts.tv_bytes_sixthMap [C.Layout] (k : Consts C) : tv (fromBytes k.sixthMap)
    = tv (fromBytes fun c => k.mapTotal c.1 + icart (3 * if c.2 = 0 then 1 else c.2)) := by
  rw [← tv_comp (fromBytes k.sixthMap) Prod.swap_bijective]
  exact congrArg tv (funext fun c => add_comm _ _)

theorem tv_bytes_twice_384 :
    tv (fromBytes fun c => k384.toConsts.mapTotal c.1 + k384.toConsts.mapTotal c.2) ≤ 2 ^ (-192.499 : ℝ) :=
  (Consts.tv_bytes_mapTotal_add_le _ _ (Consts.collisions_mapTotal_le_nat _ (r := 2 ^ 192) (by decide +kernel))).trans
    (sum_bound_le_rpow P384 _ (2 ^ 192) (46342 * 2 ^ 368) (m := 192499) (by norm_num) (by decide +kernel))

theorem tv_bytes_twice_521 :
    tv (fromBytes fun c => k521.toConsts.mapTotal c.1 + k521.toConsts.mapTotal c.2) ≤ 2 ^ (-260.999 : ℝ) :=
  (Consts.tv_bytes_mapTotal_add_le _ _ (Consts.collisions_mapTotal_le_nat _ (r := 46341 * 2 ^ 245) (by decide +kernel))).trans
    (sum_bound_le_rpow P521 _ (46341 * 2 ^ 245) (46342 * 2 ^ 505) (m := 260999) (by norm_num) (by decide +kernel))

/-- P-384: the total branch plus any map with at most 4p + 21 collisions. -/
theorem tv_bytes_add_384 (f : P384.F → P384.Point) (h : collisions f ≤ 4 * P384.p + 21) :
    tv (fromBytes fun c => k384.toConsts.mapTotal c.1 + f c.2) ≤ 2 ^ (-191.207 : ℝ) :=
  (Consts.tv_bytes_mapTotal_add_le _ _ h).trans
    (sum_bound_le_rpow P384 _ (2 ^ 192) (113512 * 2 ^ 368) (m := 191207) (by norm_num) (by decide +kernel))

/-- P-521: the same. -/
theorem tv_bytes_add_521 (f : P521.F → P521.Point) (h : collisions f ≤ 4 * P521.p + 21) :
    tv (fromBytes fun c => k521.toConsts.mapTotal c.1 + f c.2) ≤ 2 ^ (-259.707 : ℝ) :=
  (Consts.tv_bytes_mapTotal_add_le _ _ h).trans
    (sum_bound_le_rpow P521 _ (46341 * 2 ^ 245) (113512 * 2 ^ 505) (m := 259707) (by norm_num) (by decide +kernel))

theorem tv_bytes_sixth_384 : tv (fromBytes k384.toConsts.sixthMap) ≤ 2 ^ (-191.207 : ℝ) :=
  (Consts.tv_bytes_sixthMap _).trans_le (tv_bytes_add_384 (fun t => icart (3 * if t = 0 then 1 else t))
    ((Consts.collisions_sixth_le (by decide +kernel)).trans (Nat.add_le_add_left (by norm_num) _)))

end HashToGroup.Proof

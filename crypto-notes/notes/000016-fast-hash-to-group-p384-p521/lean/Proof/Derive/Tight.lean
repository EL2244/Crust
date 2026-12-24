import Proof.Derive.Degenerate
import Proof.ByteWeight

/-! # The counts are attained -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

namespace Consts
variable (k : Consts C)

theorem other_of_x0 {P : C.Point} (h : xOf P = k.x0) : k.other P = k.bad := by
  simp [other, h, x1, div_self k.eta_ne_zero]

/-- P0 has (p + 1)/2 + 2 bad preimages, about 3p/2. -/
theorem fibre_base : fibre k.mapMixed k.base = (C.p + 1) / 2 + 2 * k.bad := by
  obtain ⟨hx, hy⟩ := (k.isP0_iff k.base_ne_zero).2 rfl
  rw [fibre_mapMixed, k.fibre_mapCore k.base_ne_zero, k.other_of_x0 hx]
  simp [direct, hx, hy]; ring

/-- -P0 has (p - 1)/2 + bad preimages. -/
theorem fibre_neg_base : fibre k.mapMixed (-k.base) = (C.p - 1) / 2 + k.bad := by
  have a := k.base_isAff.neg
  obtain ⟨hx, hy⟩ := IsAff.xOf_eq a
  have : ¬root (yOf (-k.base) ^ 2) = yOf (-k.base) := by
    rw [hy, neg_sq, root_sq_of_isSquare k.isSquare_eta_cube]
    exact ne_neg_self' (root_ne_zero (pow_ne_zero 3 k.eta_ne_zero))
  rw [fibre_mapMixed, k.fibre_mapCore a.ne_zero, k.other_of_x0 hx]
  simp [direct, hx, this]

theorem otherW_eq {P : C.Point} {W : C.F} (h : xOf P = k.x0 + k.eta * W) :
    k.eta / (k.x1 - xOf P) = (1 - W)⁻¹ := by
  rw [h, x1, show k.x0 + k.eta - (k.x0 + k.eta * W) = k.eta * (1 - W) by ring, div_mul_cancel_left₀ k.eta_ne_zero]

/-- A point with both sources in the total branch has the largest count. -/
theorem exists_fibre_max {t w y : C.F} (ht : t ≠ 0) (hw : 1 - t ^ 2 = w ^ 2)
    (hy : y ^ 2 = g C (k.x0 + k.eta * t ^ 2)) : ∃ P, P ≠ 0 ∧ ¬k.IsP0 P ∧ fibre k.mapMixed P = 2 * k.bad := by
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) hy
  obtain ⟨hx, -⟩ := IsAff.xOf_eq hP
  have h1 := ((k.direct_iff (P := P) _).1 hx.symm).symm
  refine ⟨P, hP.ne_zero, fun h => ht ?_, ?_⟩
  · rw [h.1, sub_self, zero_div] at h1; simpa using h1.symm
  · have s1 : IsSquare (t ^ 2) := ⟨t, sq t⟩
    have s2 : IsSquare (w ^ 2)⁻¹ := IsSquare.inv ⟨w, sq w⟩
    rw [fibre_mapMixed, k.fibre_mapCore hP.ne_zero]
    simp only [direct, other, h1, k.otherW_eq hx, hw, s1, s2, pow_ne_zero 2 ht, if_true, if_false]
    ring

/-- A point with both sources in the partial branch and the rarer parity twice has the least count. -/
theorem exists_fibre_min (hp : C.p % 8 = 7) {s u c d : C.F} (hs : s ≠ 0) (hu : u ^ 2 * (1 + s ^ 2) = -1)
    (ho : odd u) (hy : (-c ^ 2) ^ 2 = g C (k.x0 + k.eta * -s ^ 2)) (hd : -c ^ 2 * u = d ^ 2) :
    ∃ P, P ≠ 0 ∧ ¬k.IsP0 P ∧ fibre k.mapMixed P = C.p - 1 := by
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) hy
  obtain ⟨hx, ey⟩ := IsAff.xOf_eq hP
  have h1 := ((k.direct_iff (P := P) _).1 hx.symm).symm
  have ns {a : C.F} (ha : a ≠ 0) : ¬IsSquare (-a ^ 2) := fun e =>
    (isSquare_neg_iff (pow_ne_zero 2 ha)).1 e ⟨a, sq a⟩
  have hu0 : u ≠ 0 := ne_zero_of_odd ho
  have hc : c ≠ 0 := by rintro rfl; exact yOf_ne_zero hP.ne_zero (by simpa using ey)
  have h2 : k.eta / (k.x1 - xOf P) = -u ^ 2 := by
    rw [k.otherW_eq hx]; exact inv_eq_of_mul_eq_one_right (by linear_combination -hu)
  refine ⟨P, hP.ne_zero, fun h => hs ?_, ?_⟩
  · rw [h.1, sub_self, zero_div] at h1; simpa using h1.symm
  · have e := eq_rootPar (neg_ne_zero.2 (pow_ne_zero 2 hu0)) rfl ho
    have s3 : IsSquare (-c ^ 2 * u ^ 3) := ⟨d * u, by linear_combination u ^ 2 * hd⟩
    rw [fibre_mapMixed, k.fibre_mapCore hP.ne_zero]
    simp only [direct, other, h1, h2, ← e, root_sq_eq_iff hp, ey, ns hs, ns hc, ns hu0, s3,
      neg_ne_zero.2 (pow_ne_zero 2 hs), if_true, if_false]
    have := C.p_mod_four; omega

end Consts

theorem exists_max_of_nat (k : Consts C) (x0 eta t w y : ℕ) (h0 : k.x0 = x0) (h1 : k.eta = eta)
    (h : t % C.p ≠ 0 ∧ 1 % C.p = (w ^ 2 + t ^ 2) % C.p ∧
      (y ^ 2 + 3 * (x0 + eta * t ^ 2)) % C.p = ((x0 + eta * t ^ 2) ^ 3 + C.b) % C.p) :
    ∃ P, P ≠ 0 ∧ ¬k.IsP0 P ∧ fibre k.mapMixed P = 2 * k.bad := by
  have a := cast_eq_of_mod h.2.1
  have b := cast_eq_of_mod h.2.2
  push_cast at a b
  refine k.exists_fibre_max (t := t) (w := w) (y := y) (fun e => h.1 ?_) (by linear_combination a)
    (by rw [g, h0, h1]; linear_combination b)
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e)

theorem exists_min_of_nat (k : Consts C) (x0 eta s u c d : ℕ) (h0 : k.x0 = x0) (h1 : k.eta = eta)
    (h : C.p % 8 = 7 ∧ s % C.p ≠ 0 ∧ (u ^ 2 * (1 + s ^ 2) + 1) % C.p = 0 % C.p ∧ u % C.p % 2 = 1 ∧
      (c ^ 4 + 3 * x0 + 3 * x0 ^ 2 * (eta * s ^ 2) + (eta * s ^ 2) ^ 3) % C.p
        = (x0 ^ 3 + 3 * x0 * (eta * s ^ 2) ^ 2 + 3 * (eta * s ^ 2) + C.b) % C.p ∧
      (c ^ 2 * u + d ^ 2) % C.p = 0 % C.p) :
    ∃ P, P ≠ 0 ∧ ¬k.IsP0 P ∧ fibre k.mapMixed P = C.p - 1 := by
  obtain ⟨hp, hs, hu, ho, hy, hd⟩ := h
  have a := cast_eq_of_mod hu
  have b := cast_eq_of_mod hy
  have e := cast_eq_of_mod hd
  push_cast at a b e
  refine k.exists_fibre_min hp (s := s) (u := u) (c := c) (d := d) (fun e => hs ?_) (by linear_combination a)
    (by rw [odd, ZMod.val_natCast]; exact ho) (by rw [g, h0, h1]; linear_combination b) (by linear_combination -e)
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e)

theorem exists_max_384 : ∃ P, P ≠ 0 ∧ ¬k384.toConsts.IsP0 P ∧ fibre k384.toConsts.mapMixed P = 2 * k384.toConsts.bad :=
  exists_max_of_nat _ n384.x0 n384.eta 32
    0x3bbc1c6fac4fadefef1f50f55a98b329e4ba2d84fbd78fff4db06bf828b4c4197a274bd40f437b93ea57e417b85cac91
    0xbab15bb227ca8b1e9a7e84a24cc836632fd423903102ceaf78809e1aad75100685fa25a902d44622cc6ee91195663f63
    rfl rfl (by decide +kernel)

theorem exists_min_384 : ∃ P, P ≠ 0 ∧ ¬k384.toConsts.IsP0 P ∧ fibre k384.toConsts.mapMixed P = P384.p - 1 :=
  exists_min_of_nat _ n384.x0 n384.eta 15
    0x7d421667812bfd53e350c8918827525cb17c082d2d158a9d49acbbd1d28b2b430cc2d29ff845a213f40eb7fa81076db5
    0x183a5af12739489fbc67065f8732f603b35d0bda3fdfa4e2dc7f30626c6b6a0b05fb0e760f466cf4e0c6fe8e9247547a
    0x6ff0e043fcdf4df8f4712f5457db640b624eaa18c3961a82badb604a464fe5e83fa01ef1c2742910ec2e7ceefd528f2e
    rfl rfl (by decide +kernel)

theorem exists_max_521 : ∃ P, P ≠ 0 ∧ ¬k521.toConsts.IsP0 P ∧ fibre k521.toConsts.mapMixed P = 2 * k521.toConsts.bad :=
  exists_max_of_nat _ n521.x0 n521.eta 2
    0x64e9248d9de718ab17084cb97d28a98b610c49ab96294d2c6d4e02244e25f95cbf55f40855ad86648ea416233fab0579ab405e87d002691f11ee69bb61683eb673
    0x19c507bbba7ed87604c181b7821c89d817e7ccaad407db66f7ff629a59677545aa2f6ed003a93818b50bcdff4ed466a93fb7fcaeb51ed7437c7221c9eda6b54e0a0
    rfl rfl (by decide +kernel)

theorem exists_min_521 : ∃ P, P ≠ 0 ∧ ¬k521.toConsts.IsP0 P ∧ fibre k521.toConsts.mapMixed P = P521.p - 1 :=
  exists_min_of_nat _ n521.x0 n521.eta 8
    0x549337342909e507e0b62d72c2e59d10584fb78c762e4dcae31e809e59794116a4e36cb82c3c7e4063b09d190d05bba40201d8f355f251b173f143c5724c7e6dfb
    0x1bbd4d11627783600b31943a441bef847605da257a494b62812d541245982f1d76d5099c76a1f00879c5b8fb27f142d2720edc952186c817c7c0ed8933fef5c199f
    0x36023a09ba16b352de24a0b5ab645902d06f4e3343a7232a13c3d1fc54070f6cf5838b4734f5c2ff53674fe0abeff44cf1a4e456260dfa4fcb0c52dd1065b3b1ff
    rfl rfl (by decide +kernel)

end HashToGroup.Proof

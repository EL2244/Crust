import Theorems.Rfc9380.Isogeny
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Sections 2.1, 7 and G.3: the groups of points of BLS12-381, and clearing their cofactors. -/
namespace Standards.Rfc9380
open Weierstrass BLS12381

/-! ## Finite groups -/

section
variable {G : Type} [AddCommGroup G] {l : ℕ}

private theorem dvd_card (hl : l.Prime) {P : G} (h0 : P ≠ 0) (hP : l • P = 0) : l ∣ Nat.card G :=
  have := Fact.mk hl
  addOrderOf_eq_prime hP h0 ▸ addOrderOf_dvd_natCard P

private theorem sq_dvd_card (hl : l.Prime) {P Q : G} (h0 : P ≠ 0) (hP : l • P = 0) (hQ : l • Q = 0)
    (h : Q ∉ AddSubgroup.zmultiples P) : l ^ 2 ∣ Nat.card G := by
  have := Fact.mk hl
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (.zmultiples P), Nat.card_zmultiples,
    addOrderOf_eq_prime hP h0, sq]
  exact Nat.mul_dvd_mul_right (dvd_card hl (P := QuotientAddGroup.mk Q) (mt (QuotientAddGroup.eq_zero_iff _).1 h)
    (by rw [← QuotientAddGroup.mk_nsmul, hQ, QuotientAddGroup.mk_zero])) _

/-- If `φ² + 1 = φ` then `φ P = k P` only for `k² + 1 = k` modulo `l`. This has no root, or the roots `μ` and `1 - μ`. -/
private theorem notMem_zmultiples (hl : l.Prime) {φ : G →+ G} {P : G} (h0 : P ≠ 0) (hP : l • P = 0)
    (h : φ (φ P) + P = φ P) {μ : ℕ}
    (c : l % 3 = 2 ∨ μ ≤ l ∧ (μ ^ 2 + 1) % l = μ % l ∧ φ P ≠ μ • P ∧ φ P ≠ (l + 1 - μ) • P) :
    φ P ∉ AddSubgroup.zmultiples P := by
  have := Fact.mk hl
  rintro ⟨k, hk⟩
  have key {a b : ℤ} : a • P = b • P ↔ (a : ZMod l) = b := by
    rw [zsmul_eq_zsmul_iff_modEq, addOrderOf_eq_prime hP h0, ZMod.intCast_eq_intCast_iff]
  have e : (k : ZMod l) * k + 1 = k := by
    simpa using key (a := k * k + 1) |>.1 (by rw [← hk, map_zsmul, ← hk] at h; rw [add_zsmul, one_zsmul, mul_zsmul, h])
  obtain c | ⟨le, c, c₁, c₂⟩ := c
  · have h1 : (-k : ZMod l) ^ (l - 1) = 1 := ZMod.pow_card_sub_one_eq_one fun z => by simp [neg_eq_zero.1 z] at e
    rw [show l - 1 = 3 * (l / 3) + 1 by omega, pow_succ, pow_mul,
      show (-k : ZMod l) ^ 3 = 1 by linear_combination -(k + 1) * e, one_pow, one_mul] at h1
    have : ((3 : ℕ) : ZMod l) = 0 := by push_cast; linear_combination e + (k - 2) * h1
    rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hl Nat.prime_three] at this
    omega
  · have c := (ZMod.natCast_eq_natCast_iff' ..).2 c
    have : ((k : ZMod l) - μ) * (k - (1 - μ)) = 0 := by push_cast at c; linear_combination e - c
    rw [← hk, ← natCast_zsmul, Ne, key] at c₁ c₂
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at this
    exact this.elim (c₁ <| by simpa using ·) (c₂ <| by simpa [Nat.cast_sub (show μ ≤ l + 1 by omega)] using ·)

end

/-! ## Multiples of points in the kernel -/

section
variable {F : Type} [Field F] [DecidableEq F]

/-- Evaluates `x` before `k` is entered, like `seq`. -/
private class Strict (F : Type) where
  force {α : Type} : F → (F → α) → α
  force_eq {α : Type} (x) (k : F → α) : force x k = k x

private instance {p : ℕ} [NeZero p] : Strict (GF p) :=
  ⟨fun x k => seq x.val fun n => k (.ofNat p n), by simp [seq_eq, GF.ofNat_val]⟩
private instance {p : ℕ} [NeZero p] {β : GF p} : Strict (GFp2 p β) :=
  ⟨fun x k => seq x.x_1.val fun m => seq x.x_2.val fun n => k ⟨.ofNat p m, .ofNat p n⟩, by simp [seq_eq, GF.ofNat_val]⟩

open Strict
variable [Strict F]

/-- The addition of points for `a = 0`, in Jacobian coordinates. -/
private def addJ : F × F × F → F × F × F → F × F × F
  | (X₁, Y₁, Z₁), (X₂, Y₂, Z₂) =>
    if Z₁ = 0 then (X₂, Y₂, Z₂) else if Z₂ = 0 then (X₁, Y₁, Z₁) else
    force (Z₁ * Z₁) fun A => force (Z₂ * Z₂) fun B => force (X₁ * B) fun U₁ => force (X₂ * A) fun U₂ =>
    force (Y₁ * B * Z₂) fun S₁ => force (Y₂ * A * Z₁) fun S₂ =>
    if U₁ = U₂ ∧ S₁ = -S₂ then (0, 0, 0) else
    force (if U₁ = U₂ then 2 * S₁ else U₂ - U₁) fun H => force (if U₁ = U₂ then 3 * U₁ * U₁ else S₂ - S₁) fun M =>
    force (H * H) fun HH => force (M * M - HH * (U₁ + U₂)) fun X => force (M * (U₁ * HH - X) - S₁ * HH * H) fun Y =>
    force (Z₁ * Z₂ * H) fun Z => (X, Y, Z)

private def ofJ (J : F × F × F) : Option (F × F) :=
  if J.2.2 = 0 then none else force (Jacobian.toAffine J).1 fun x => force (Jacobian.toAffine J).2 fun y => some (x, y)

private def toJ : Option (F × F) → F × F × F
  | none => (0, 0, 0)
  | some (x, y) => force x fun x => force y fun y => ofAffine (x, y)

private def addA (P Q : Option (F × F)) : Option (F × F) := ofJ (addJ (toJ P) (toJ Q))
private def mulJ (k : ℕ) (P : Option (F × F)) : Option (F × F) := ofJ (iterate addJ (0, 0, 0) (toJ P) k)

private theorem ofJ_toJ (P : Option (F × F)) : ofJ (toJ P) = P := by
  obtain _ | ⟨x, y⟩ := P <;> simp [ofJ, toJ, force_eq, ofAffine, Jacobian.toAffine]

variable {W : Weierstrass F} [W.Smooth] (ha : W.a = 0)
include ha

private theorem ofJ_addJ (J₁ J₂ : F × F × F) (P Q : W.Point) (h₁ : ofJ J₁ = P.1) (h₂ : ofJ J₂ = Q.1) :
    ofJ (addJ J₁ J₂) = (P + Q).1 := by
  obtain ⟨X₁, Y₁, Z₁⟩ := J₁
  obtain ⟨X₂, Y₂, Z₂⟩ := J₂
  have e₁ := h₁ ▸ P.2; have e₂ := h₂ ▸ Q.2
  rw [Point.val_add, ← h₁, ← h₂, addJ]
  split_ifs with z₁ z₂
  · simp [ofJ, z₁, add]
  · simp [ofJ, z₁, z₂, add, force_eq]
  have scale (X Y : F) {Z : F} (z : Z ≠ 0) : ∃ x y, X = x * Z ^ 2 ∧ Y = y * Z ^ 3 :=
    ⟨X / Z ^ 2, Y / Z ^ 3, by simp [z], by simp [z]⟩
  obtain ⟨x₁, y₁, rfl, rfl⟩ := scale X₁ Y₁ z₁
  obtain ⟨x₂, y₂, rfl, rfl⟩ := scale X₂ Y₂ z₂
  have aff {x y X Y Z : F} (z : Z ≠ 0) (hx : X = x * Z ^ 2) (hy : Y = y * Z ^ 3) : ofJ (X, Y, Z) = some (x, y) := by
    simp [ofJ, Jacobian.toAffine, force_eq, *]
  rw [aff z₁ rfl rfl, OnCurve] at e₁; rw [aff z₂ rfl rfl, OnCurve] at e₂
  have z := mul_ne_zero z₁ z₂
  have two := ‹W.Smooth›.two
  simp only [force_eq, aff z₁ rfl rfl, aff z₂ rfl rfl, add, ha,
    show ∀ x, x * Z₁ ^ 2 * (Z₂ * Z₂) = x * (Z₁ * Z₂) ^ 2 by intro; ring,
    show ∀ x, x * Z₂ ^ 2 * (Z₁ * Z₁) = x * (Z₁ * Z₂) ^ 2 by intro; ring,
    show ∀ y, y * Z₁ ^ 3 * (Z₂ * Z₂) * Z₂ = y * (Z₁ * Z₂) ^ 3 by intro; ring,
    show ∀ y, y * Z₂ ^ 3 * (Z₁ * Z₁) * Z₁ = y * (Z₁ * Z₂) ^ 3 by intro; ring,
    ← neg_mul, mul_left_inj' (pow_ne_zero _ z)]
  generalize Z₁ * Z₂ = Z at z
  split_ifs with c d
  · simp [ofJ]
  · have : y₁ ≠ 0 := by rintro rfl; exact c ⟨d, by simpa [← d, ← e₁] using e₂⟩
    exact aff (by simp [*]) (by rw [d]; field_simp; ring) (by rw [d]; field_simp; ring)
  · have := sub_ne_zero.2 (Ne.symm d)
    exact aff (by simp [← sub_mul, *]) (by field_simp; ring) (by field_simp; ring)

private theorem val_add (P Q : W.Point) : (P + Q).1 = addA P.1 Q.1 :=
  (ofJ_addJ ha _ _ P Q (ofJ_toJ _) (ofJ_toJ _)).symm

private theorem val_nsmul (k : ℕ) (P : W.Point) : (k • P).1 = mulJ k P.1 :=
  (iterate_nsmul (fun J (P : W.Point) => ofJ J = P.1) (ofJ_toJ none) (ofJ_toJ _) (ofJ_addJ ha) k).symm

private theorem val_zsmul (k : ℤ) (P : W.Point) :
    (k • P).1 = mulJ k.natAbs (if k < 0 then neg P.1 else P.1) ∧
    (k • P).1 = W.mul k.natAbs (if k < 0 then neg P.1 else P.1) := by
  have : k • P = k.natAbs • if k < 0 then -P else P := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;> rcases n.eq_zero_or_pos with rfl | h <;> simp [*, not_lt.2]
  rw [this, ← Point.val_neg, ← apply_ite Subtype.val]
  exact ⟨val_nsmul ha .., Point.val_nsmul ..⟩

/-- `P` has order `l`, and for `i = 2` the test that `f P` is no multiple of `P`. -/
private abbrev Independent (f : Option (F × F) → Option (F × F)) (l i μ : ℕ) (P : Option (F × F)) :=
  P ≠ none ∧ mulJ l P = none ∧ (i = 1 ∨ i = 2 ∧ addA (f (f P)) P = f P ∧
    (l % 3 = 2 ∨ μ ≤ l ∧ (μ ^ 2 + 1) % l = μ % l ∧ f P ≠ mulJ μ P ∧ f P ≠ mulJ (l + 1 - μ) P))

/-- An entry `((l, i, μ), k, T)` shows by the point `k T` that `l ^ i` divides the order of a subgroup that holds `T`
and is closed under `φ`. If the product exceeds `q`, it is the number of points, which is at most `2 q + 1`. -/
private theorem generate {p m n : ℕ} [NeZero p] [Basis F p m] [Basis.Lawful F] {φ : W.Point →+ W.Point}
    {f : Option (F × F) → Option (F × F)} (hf : ∀ P, (φ P).1 = f P.1) (L : List ((ℕ × ℕ × ℕ) × ℕ × W.Point))
    (prime : ∀ t ∈ L, t.1.1.Prime) (c : ∀ t ∈ L, Independent f t.1.1 t.1.2.1 t.1.2.2 (mulJ t.2.1 t.2.2.1))
    (hn : let l := L.map fun t => t.1.1 ^ t.1.2.1; l.Pairwise Nat.Coprime ∧ l.prod = n ∧ q F < n)
    (K : AddSubgroup W.Point) (hK : ∀ P ∈ K, φ P ∈ K) (mem : ∀ t ∈ L, t.2.2 ∈ K) : K = ⊤ ∧ Nat.card W.Point = n := by
  have := finite (F := F); have := Fintype.ofFinite F
  have prod {l : List ℕ} (co : l.Pairwise Nat.Coprime) (h : ∀ a ∈ l, a ∣ Nat.card K) : l.prod ∣ Nat.card K := by
    induction co with
    | nil => simp
    | cons co _ ih =>
      exact (Nat.coprime_list_prod_right_iff.2 co).mul_dvd_of_dvd_of_dvd (h _ (.head _)) (ih fun a e => h a (.tail _ e))
  have d : n ∣ Nat.card K := hn.2.1 ▸ prod hn.1 (List.forall_mem_map.2 fun ⟨⟨l, i, μ⟩, k, T⟩ t => by
    have hP := K.nsmul_mem (mem _ t) k
    obtain ⟨h0, hl, h⟩ := c _ t
    simp only [← val_nsmul ha, ← hf, ← val_add ha, ← Point.val_zero (W := W), ne_eq, Subtype.val_inj] at h0 hl h
    have h0' : (⟨_, hP⟩ : K) ≠ 0 := mt Subtype.ext_iff.1 h0
    obtain rfl | ⟨rfl, h, h'⟩ := h
    · simpa using dvd_card (prime _ t) h0' (Subtype.ext hl)
    · refine sq_dvd_card (prime _ t) h0' (Subtype.ext hl) (Q := ⟨_, hK _ hP⟩) (Subtype.ext ?_) fun ⟨j, e⟩ =>
        notMem_zmultiples (prime _ t) h0 hl h h' ⟨j, congrArg Subtype.val e⟩
      exact (map_nsmul ..).symm.trans (by rw [hl, map_zero]; rfl))
  have le := (Nat.card_congr (Point.ofAffine (W := W))).symm.trans_le Pt.card_le
  rw [← Nat.card_eq_fintype_card, card_eq (F := F)] at le
  obtain ⟨k, hk⟩ := d.trans K.card_addSubgroup_dvd_card
  have pos : 0 < Nat.card W.Point := Nat.card_pos
  obtain rfl : k = 1 := by
    have : n * k < n * 2 := by omega
    have := lt_of_mul_lt_mul_left this (Nat.zero_le _)
    have : k ≠ 0 := by rintro rfl; omega
    omega
  rw [mul_one] at hk
  exact ⟨K.eq_top_of_le_card (hk ▸ Nat.le_of_dvd Nat.card_pos d), hk⟩

end

/-! ## Clearing the cofactor -/

/-- 2.1 and 7: `E` has `h * r` points and one subgroup `G` of order `r`. `clear_cofactor` maps onto `G`, and
multiplication by `h` is another map. -/
structure Clears {F : Type} [Field F] [DecidableEq F] (E : Weierstrass F) [E.Smooth] (h r h_eff : ℕ) : Prop where
  card : Nat.card E.Point = h * r
  unique : ∃! G : AddSubgroup E.Point, Nat.card G = r
  onto : ∀ G : AddSubgroup E.Point, Nat.card G = r → ∀ Q, Q ∈ G ↔ ∃ P : E.Point, clear_cofactor E h_eff P.1 = Q.1
  ne : ∃ P : E.Point, clear_cofactor E h P.1 ≠ clear_cofactor E h_eff P.1

private theorem clears {F : Type} [Field F] [DecidableEq F] [Finite F] {E : Weierstrass F} [E.Smooth] {h r h_eff : ℕ}
    (hr : r.Prime) (card : Nat.card E.Point = h * r) (zero : ∀ P : E.Point, r • h_eff • P = 0)
    (c : r.Coprime h ∧ r.Coprime h_eff ∧ h % r ≠ h_eff % r) : Clears E h r h_eff := by
  have := Fact.mk hr
  have inv {k : ℕ} (co : r.Coprime k) {P : E.Point} (e : r • P = 0) : ∃ j : ℕ, k • j • P = P := by
    obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime co.symm hr.one_lt
    exact ⟨j, by rw [← mul_nsmul', nsmul_eq_mod_nsmul _ e, hj, one_nsmul]⟩
  have mem {G : AddSubgroup E.Point} (hG : Nat.card G = r) (P) : P ∈ G ↔ r • P = 0 := by
    refine ⟨fun e => congrArg Subtype.val (hG ▸ card_nsmul_eq_zero' (x := (⟨P, e⟩ : G))), fun e => ?_⟩
    obtain ⟨j, hj⟩ := inv c.1 e
    have : G.index = h := Nat.eq_of_mul_eq_mul_right hr.pos (by rw [← card, ← G.index_mul_card, hG])
    exact hj ▸ this ▸ G.nsmul_index_mem _
  obtain ⟨R, hR⟩ := exists_prime_addOrderOf_dvd_card' (G := E.Point) r ⟨h, by rw [card, mul_comm]⟩
  have hZ := (Nat.card_zmultiples R).trans hR
  have val (k) (P : E.Point) : clear_cofactor E k P.1 = (k • P).1 := (Point.val_nsmul k P).symm
  refine ⟨card, ⟨_, hZ, fun G hG => AddSubgroup.ext fun P => by rw [mem hG, mem hZ]⟩, fun G hG Q => ?_, R, ?_⟩
  · simp only [val, mem hG, Subtype.val_inj]
    exact ⟨fun e => (inv c.2.1 e).elim fun _ e => ⟨_, e⟩, by rintro ⟨P, rfl⟩; exact zero P⟩
  · rw [val, val, Ne, Subtype.val_inj, nsmul_eq_nsmul_iff_modEq, hR]; exact c.2.2

namespace BLS12381G1

/-- Points of orders `1 - x` and `r`, and an automorphism of order 6. -/
private def T : E.Point := ⟨some (
  0x178cf212a88384eeba278f88dc49d07e78bd6bc9e80907828aea86c2d89ab60fd47cb711c5c18403b3e2e70015106da,
  0xa90c1976f6db32296cd1e2d10e4866f52bc6fc7576b9b5cb08db4ff0927e55ef98085ec024c8f2cca700e9ded6b1567),
  show _ = _ by decide +kernel⟩
private def R : E.Point := ⟨some (
  0x980f9cf243655c6ca509ca57b20c178beceef30d6f0ce38e59fb67363d08129332a94064cb70424c656db8654ef01ee,
  0x5d53bb66f5e577ced72ed1598dd1f757cbefd61d87e1ef3e1a8acd8305fd84bf2880a249f312227de30c82d3a39eef9),
  show _ = _ by decide +kernel⟩
private noncomputable def φ : E.Point →+ E.Point := Point.map (.id F) (2 ^ ((p - 1) / 3)) (-1) (by decide +kernel)

private theorem generated (K : AddSubgroup E.Point) (hK : ∀ P ∈ K, φ P ∈ K) (mem : T ∈ K ∧ R ∈ K) :
    K = ⊤ ∧ Nat.card E.Point = h * r :=
  generate (W := E) rfl (f := Option.map fun (x, y) => (2 ^ ((p - 1) / 3) * x, -1 * y)) (fun _ => rfl)
    (((r, 1, 0), 1, R) ::
      [(3, 1, 0), (11, 2, 0), (10177, 2, 4774), (859267, 2, 119572), (52437899, 2, 0)].map
        fun t => (t, (1 - x).toNat / t.1, T))
    (by have := cofactors.2.2; simp_all [prime_r]) (by decide +kernel) (by decide +kernel) K hK (by simp [mem])

/-- 7 and 8.8.1. -/
theorem clear (P : E.Point) : r • BLS12381G1_XMD_SHA256_SSWU_RO.h_eff • P = 0 := by
  rw [← mul_nsmul']
  refine (generated (nsmulAddMonoidHom _).ker (fun P e => ?_) ?_).1.ge (AddSubgroup.mem_top P)
  · rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at *; rw [← map_nsmul, e, map_zero]
  · simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, mul_nsmul', Subtype.ext_iff, val_nsmul (W := E) rfl]
    decide +kernel

theorem clears : Clears E h r BLS12381G1_XMD_SHA256_SSWU_RO.h_eff :=
  Rfc9380.clears prime_r (generated ⊤ (by simp) (by simp)).2 clear (by decide +kernel)

end BLS12381G1

namespace BLS12381G2

/-- G.3. -/
theorem frobenius_eq (x : F) : frobenius x = x ^ p := by
  have := charP (F := F)
  have fix (a : GF p) : (embed a : F) ^ p = embed a := by rw [embed_eq, ← frobenius_def, map_natCast]
  conv_rhs => rw [eq_embed_add x, add_pow_char, mul_pow, fix, fix, show (I : F) ^ p = -I by decide +kernel]
  rw [mul_neg, ← sub_eq_add_neg, mul_comm]; rfl

private noncomputable def σ : F →+* F := have := charP (F := F); _root_.frobenius F p
private theorem σ_apply (x : F) : frobenius x = σ x := frobenius_eq x

/-- G.3. -/
theorem psi2_eq : psi2 = psi ∘ psi := funext fun (xn, xd, yn, yd) => by
  have σσ (x : F) : σ (σ x) = x := (pow_mul x p p).symm.trans (sq p ▸ pow_q x)
  simp only [psi, psi2, Function.comp, σ_apply, map_mul, σσ, ← mul_assoc]
  rw [neg_eq_neg_one_mul yn]
  congr 4 <;> rw [← σ_apply] <;> decide +kernel

/-- G.3: the denominators can be ignored. -/
theorem affine_toAffine (R : Ratios F) :
    affine psi (some R.toAffine) = some (psi R).toAffine ∧ affine psi2 (some R.toAffine) = some (psi2 R).toAffine := by
  simp [affine, psi, psi2, Ratios.toAffine, σ_apply, mul_div_assoc, neg_div]

private noncomputable def ψ : E.Point →+ E.Point :=
  Point.map σ (1 / (1 + I) ^ ((p - 1) / 3)) (1 / (1 + I) ^ ((p - 1) / 2)) (by simp only [← σ_apply]; decide +kernel)

private theorem val_ψ (P : E.Point) : (ψ P).1 = affine psi P.1 := by
  obtain ⟨_ | ⟨x, y⟩, _⟩ := P
  · rfl
  · simp only [affine, psi, Ratios.toAffine, σ_apply, map_one, div_one]; rfl

private theorem val_ψψ (P : E.Point) : (ψ (ψ P)).1 = affine psi2 P.1 := by
  rw [val_ψ, val_ψ, psi2_eq]
  obtain ⟨_ | ⟨x, y⟩, _⟩ := P
  exacts [rfl, (affine_toAffine _).1]

/-- G.3: `psi` and `psi2` are endomorphisms. -/
theorem endomorphisms : ∀ f ∈ [psi, psi2], ∃ φ : E.Point →+ E.Point, ∀ P, (φ P).1 = affine f P.1 :=
  List.forall_mem_cons.2 ⟨⟨ψ, val_ψ⟩, List.forall_mem_singleton.2 ⟨ψ.comp ψ, val_ψψ⟩⟩

/-- Points of orders `13 * 23 * 2713 * 11953 * 262069`, `c` and `r`. -/
private def T : E.Point := ⟨some (⟨
  0x4cb927b9a31cd1ea14a0bac91bd30b79d9ec6655d57545f9a5232146fd7bf91ad48e40778fb6a141adcedbf98fcfec9,
  0xcf95b9116ccdb5df61b11ddf5ed3063b725c31384972124ff878f12a41c5aa274da1237be10f3060433b547ad069f7d⟩, ⟨
  0x7f4ca4e435f799e212226d6e78c263ba441270d8b44ff09875f2cb7952f08a3c7687c6d8218567c03f8b886b0ee260f,
  0xe87da89a92b94433f30ab6b5af866b834a1d3fc18bafcb93af5107a729fa3ccd77fbe59768f16e79eaba5386c6c9c2a⟩),
  show _ = _ by decide +kernel⟩
private def C : E.Point := ⟨some (⟨
  0xb24f2743f5b4f3ebe36db6f5754c42ac3011f300c87c56763b77f73e61f12ad8a526923a9911042dbcbea62730f8115,
  0x11758e4d4f5c27be84b2bb30621f428b50d8f868fb330a6d6da699471422eb853386adb788b9c89a6371df5507222d37⟩, ⟨
  0xd550aa35da7236ce65745ca7170a5af98d0eef38066330d6d9cf79888bd3070d5b384d4a4ad386634bc711b481f248,
  0x15a4222f30c5c1a4753d7dd1a2cc443bab3d0e220bb522564614036013b10b3598c6cc7c5afc629e5133d93af89f8fad⟩),
  show _ = _ by decide +kernel⟩
private def R : E.Point := ⟨some (⟨
  0x161ff9c6c8d96d83420a4bb1267c90a1f810b1e69018bb5dc4ef006313cc70417b75a733c740b27f04eaadbaaab5f492,
  0x22755b68654e821ffc891348200a839aab5f7f12dc59c587df604760ca20ce587dfeec39cac2ecaeb1656fbec2b1e14⟩, ⟨
  0x1d62a63b41701845e8acceb2851778ba70dda38d3f61c83e0012e03a5363b203386d9e8f90fcc6b54cbbed353721746,
  0x2db3c24f5ed15d6dd7ee67fdf956a249cc301baa135f106fac18447aa7bb88bf872c2ac3d6bbd9de0a109e0927fc459⟩),
  show _ = _ by decide +kernel⟩

private theorem generated (K : AddSubgroup E.Point) (hK : ∀ P ∈ K, ψ P ∈ K) (mem : ∀ P ∈ [T, C, R], P ∈ K) :
    K = ⊤ ∧ Nat.card E.Point = h * r :=
  generate rfl (φ := ψ.comp ψ) val_ψψ (((r, 1, 0), 1, R) :: ((c, 1, 0), 1, C) ::
      [(13, 2, 4), (23, 2, 0), (2713, 1, 0), (11953, 1, 0), (262069, 1, 0)].map
        fun t => (t, 13 * 23 * 2713 * 11953 * 262069 / t.1, T))
    (by have := cofactors.2.2; simp_all [prime_r]) (by decide +kernel) (by decide +kernel) K
    (fun P e => hK _ (hK P e)) (by simp_all)

/-- 7 and 8.8.2. -/
theorem clear (P : E.Point) : r • BLS12381G2_XMD_SHA256_SSWU_RO.h_eff • P = 0 := by
  obtain ⟨k, hk⟩ : h ∣ BLS12381G2_XMD_SHA256_SSWU_RO.h_eff := by decide +kernel
  rw [hk, mul_nsmul', ← mul_nsmul', mul_comm, ← (generated ⊤ (by simp) (by simp)).2, card_nsmul_eq_zero']

theorem clears : Clears E h r BLS12381G2_XMD_SHA256_SSWU_RO.h_eff :=
  have := finite (F := F)
  Rfc9380.clears prime_r (generated ⊤ (by simp) (by simp)).2 clear (by decide +kernel)

/-- The steps of `clear_cofactor_bls12381_g2` in the group. -/
private noncomputable def fast (c1 : ℤ) : E.Point →+ E.Point :=
  .mk' (fun P => ψ (ψ ((2 : ℤ) • P)) - ψ P + c1 • (c1 • P + ψ P) - c1 • P - P) fun P Q => by
    simp only [map_add, smul_add]; abel

private theorem fast_eq : ∀ P ∈ [T, C, R], fast x P = BLS12381G2_XMD_SHA256_SSWU_RO.h_eff • P := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, fast,
    AddMonoidHom.mk'_apply, Subtype.ext_iff, sub_eq_add_neg, val_add (W := E) rfl, Point.val_neg, ↓val_ψψ, val_ψ,
    val_nsmul (W := E) rfl, fun k P => (val_zsmul (W := E) rfl k P).1]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem val_fast (P : E.Point) : (fast x P).1 = clear_cofactor_bls12381_g2 P.1 := by
  simp only [fast, AddMonoidHom.mk'_apply, sub_eq_add_neg, Point.val_add, Point.val_neg, ↓val_ψψ, val_ψ,
    fun k P => (val_zsmul (W := E) rfl k P).2]
  rfl

private theorem eq_of_fast {k : ℕ} (h : ∀ P ∈ [T, C, R], fast x P = k • P) (P : E.Point) :
    clear_cofactor_bls12381_g2 P.1 = clear_cofactor E k P.1 := by
  have ext {f g : E.Point →+ E.Point} (hf : ∀ P, f (ψ P) = ψ (f P)) (hg : ∀ P, g (ψ P) = ψ (g P))
      (h : ∀ P ∈ [T, C, R], f P = g P) : f P = g P :=
    (generated (f.eqLocus g) (fun P (e : f P = g P) => (hf P).trans (e ▸ (hg P).symm)) h).1.ge (AddSubgroup.mem_top P)
  rw [← val_fast, ext (g := nsmulAddMonoidHom k) (by simp [fast]) (fun P => (map_nsmul ..).symm) h]
  exact Point.val_nsmul ..

/-- G.3. -/
theorem clear_cofactor_bls12381_g2_eq (P : E.Point) :
    clear_cofactor_bls12381_g2 P.1 = clear_cofactor E BLS12381G2_XMD_SHA256_SSWU_RO.h_eff P.1 :=
  eq_of_fast fast_eq P

end BLS12381G2

end Standards.Rfc9380

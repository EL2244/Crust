import Theorems.Domain
import Theorems.Sp800186.Maps
import Theorems.Sp800186.Primes

/-! Sections 2 and 3.2, A.1 and H.2: the curves over prime fields, their orders and those of their twists. -/
namespace Standards.Sp800186
open Rfc7748
set_option exponentiation.threshold 521
variable {p : ℕ} [NeZero p] [GF.OddPrime p]

/-- A curve of prime order, from its base point and a point `(x, y)` of the twist by `d`. -/
theorem valid_of_twist (D : Domain (.prime p)) (hn : D.n.Prime) (d x y : GF p)
    (c : (4 * D.a ^ 3 + 27 * D.b ^ 2 ≠ 0 ∧ D.G.2 ^ 2 = D.G.1 ^ 3 + D.a * D.G.1 + D.b) ∧ (2 < D.n ∧ D.h = 1) ∧
      isOrder p D.a.val D.G.1.val D.G.2.val D.n ∧ 2 * p + 1 < 3 * D.n ∧ d ^ (p / 2) = -1 ∧
      y ^ 2 = x ^ 3 + D.a * d ^ 2 * x + D.b * d ^ 3 ∧ isMulFinite p (D.a * d ^ 2).val (2 * p + 2 - 2 * D.n) x.val y.val) :
    D.Valid :=
  have : D.toCurve.Smooth := ⟨c.1.1⟩
  have := Curve.Smooth.weierstrass D.toCurve
  have o := Weierstrass.addOrderOf_eq (W := D.weierstrass) c.1.2 hn c.2.2.1
  ⟨c.1.2, hn, c.2.1.1, o, by
    rw [c.2.1.2, one_mul]; exact Weierstrass.card_eq o c.2.2.2.1 d x y c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2⟩

instance P192.valid : P192.Valid := valid_of_twist _ P192.prime_n 11 1
  0x7b6df3e66a5e76060abe00eb3eaaf9d8561223289dff88b6
  (by decide +kernel)
instance P224.valid : P224.Valid := valid_of_twist _ P224.prime_n 11 2
  0x7dcbd482d3e62d66ba9a86ae27835c254f9c275bd777f93b4721080
  (by decide +kernel)
instance P256.valid : P256.Valid := valid_of_twist _ P256.prime_n 3 1
  0x19491ba72f2b43b6db85214a07d0a7235de3da4aa93c8eb6bb778de0b2c0b9c4
  (by decide +kernel)
instance P384.valid : P384.Valid := valid_of_twist _ P384.prime_n 19 1
  0x3666ddffbc221bef996ac9d86ac38b6dfb57fd25c5bbe9dbbfdede21413ce71f4fc64a0f9fc52b714017fbd800981d3b
  (by decide +kernel)
instance P521.valid : P521.Valid := valid_of_twist _ P521.prime_n 3 7
  0xdf210359555178c031a7ad5770b01707c19e379e4506cc3157c913bb67aa0b65ed0431e10d23e81dc6479cedd2be84eb1d060f64c14cf084754a1ebd42b0456aae
  (by decide +kernel)
instance secp256k1.valid : secp256k1.Valid := valid_of_twist _ secp256k1.prime_n 3 2
  0x10d02a1a34acc6d5cf6e47350fa66362ae95da0b197ebb5976d5a1230452b1bd
  (by decide +kernel)

/-- 3.2.2: `G` has the prime order `n`, and the curve has `h n` points. -/
def MontgomeryDomain.Valid (D : MontgomeryDomain p) [D.Smooth] : Prop :=
  D.n.Prime ∧ ∃ h : D.OnCurve (some D.G), addOrderOf (⟨_, h⟩ : D.Point) = D.n ∧ Nat.card D.Point = D.h * D.n

/-- 3.2.3. -/
def EdwardsDomain.Valid (D : EdwardsDomain p) [D.Complete] : Prop :=
  D.n.Prime ∧ ∃ h : D.OnCurve D.G, addOrderOf (⟨_, h⟩ : D.Point) = D.n ∧ Nat.card D.Point = D.h * D.n

theorem Curve25519.valid : Curve25519.Valid := ⟨primes25519.2.1, curve25519.base.2, order_curve25519⟩
theorem Curve448.valid : Curve448.Valid := ⟨primes448.2.1, curve448.base.2, order_curve448⟩
theorem Edwards448.valid : Edwards448.Valid := ⟨primes448.2.1, edwards448.base.2, order_edwards448⟩

theorem Edwards25519.valid : Edwards25519.Valid := by
  obtain ⟨φ, -, e⟩ := edwards25519_curve25519
  obtain ⟨hn, h, o, c⟩ := Curve25519.valid
  refine ⟨hn, show _ = _ by decide +kernel, ?_, (Nat.card_congr φ.toEquiv).trans c⟩
  rw [← addOrderOf_neg, ← φ.symm.addOrderOf_eq] at o
  refine (congrArg addOrderOf ?_).trans o
  rw [map_neg, eq_neg_iff_add_eq_zero, add_eq_zero_iff_neg_eq]
  exact Subtype.ext (toEdwards_base.1.symm.trans (e ⟨_, h⟩).symm)

theorem E448.valid : E448.Valid := by
  obtain ⟨φ, -, e⟩ := e448_curve448
  obtain ⟨hn, h, o, c⟩ := Curve448.valid
  refine ⟨hn, show _ = _ by decide +kernel, ?_, (Nat.card_congr φ.toEquiv).trans c⟩
  rw [← φ.symm.addOrderOf_eq] at o
  exact (congrArg addOrderOf (Subtype.ext (toEdwards_base.2.symm.trans (e ⟨_, h⟩).symm))).trans o

private theorem valid_of_montgomery (D : Domain (.prime p)) (M : MontgomeryDomain p) [M.Smooth] (v : M.Valid)
    (e : weierstrassOf M.toMontgomery = D.weierstrass) (g : montgomeryToWeierstrass M.toMontgomery (some M.G) = some D.G)
    (c : (3 : GF p) ≠ 0 ∧ 2 < D.n ∧ D.n = M.n ∧ D.h = M.h) : D.Valid := by
  have := montgomery_weierstrass M.toMontgomery c.1
  rw [e] at this
  obtain ⟨s, φ, hφ⟩ := this
  obtain ⟨hn, h, o, card⟩ := v
  have : D.toCurve.Smooth := ⟨s.disc⟩
  have e := (hφ ⟨_, h⟩).trans g
  rw [← φ.addOrderOf_eq, ← c.2.2.1] at o
  exact .mk (smooth := this) (e ▸ (φ ⟨_, h⟩).2) (c.2.2.1 ▸ hn) c.2.1
    ((congrArg addOrderOf (Subtype.ext e.symm : (⟨_, e ▸ (φ ⟨_, h⟩).2⟩ : D.weierstrass.Point) = _)).trans o)
    (c.2.2.1 ▸ c.2.2.2 ▸ (Nat.card_congr φ.toEquiv).symm.trans card)

instance W25519.valid : W25519.Valid :=
  valid_of_montgomery _ _ Curve25519.valid weierstrassOf_eq.1 toWeierstrass_base.1 (by decide +kernel)
instance W448.valid : W448.Valid :=
  valid_of_montgomery _ _ Curve448.valid weierstrassOf_eq.2 toWeierstrass_base.2 (by decide +kernel)

/-- 2: a curve with the trace `t` has `q + 1 - t` points, and its twist has `q + 1 + t`. -/
theorem card_twist (D : Domain (.prime p)) [h : D.Valid] {d : GF p} (hd : ¬IsSquare d) :
    (Nat.card D.Point : ℤ) = p + 1 - tr p D.h D.n ∧
    (Nat.card (D.weierstrass.twist d).Point : ℤ) = p + 1 + tr p D.h D.n := by
  have := D.weierstrass.card_add_card_twist GF.two_ne_zero' hd
  rw [GF.card, show Nat.card D.weierstrass.Point = _ from h.card] at this
  rw [h.card, tr]; push_cast; omega

/-- 2: the discrete logarithm. -/
theorem existsUnique_log {K : Fq} [K.Valid] {E : Curve K} [E.Smooth] {P R : E.Point} (h : R ∈ AddSubgroup.zmultiples P) :
    ∃! k, k < addOrderOf P ∧ k • P = R := by
  obtain ⟨k, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 h
  have := Nat.mod_lt k (addOrderOf_pos P)
  exact ⟨_, ⟨this, mod_addOrderOf_nsmul ..⟩, fun j hj =>
    nsmul_injOn_Iio_addOrderOf hj.1 this (hj.2.trans (mod_addOrderOf_nsmul ..).symm)⟩

/-- 2: a curve of prime order is cyclic. -/
theorem cyclic_of_prime {K : Fq} [K.Valid] (D : Domain K) [h : D.Valid] (one : D.h = 1) : IsAddCyclic D.Point :=
  have := Fact.mk h.prime
  isAddCyclic_of_prime_card (p := D.n) (by rw [h.card, one, one_mul])

/-- 2: the bound on the trace holds for the curves of 3.3. -/
theorem tr_sq_le_binary : ∀ D ∈ ([⟨_, K163⟩, ⟨_, K233⟩, ⟨_, K283⟩, ⟨_, K409⟩, ⟨_, K571⟩, ⟨_, B163⟩, ⟨_, B233⟩, ⟨_, B283⟩,
    ⟨_, B409⟩, ⟨_, B571⟩] : List (Σ K, Domain K)), tr D.1.q D.2.h D.2.n ^ 2 ≤ 4 * D.1.q := by
  decide +kernel

/-- 2: the bound on the trace holds for the curves of 3.2. -/
theorem tr_sq_le : ∀ c ∈ [(P192.p, P192.h, P192.n), (P224.p, P224.h, P224.n), (P256.p, P256.h, P256.n),
    (P384.p, P384.h, P384.n), (P521.p, P521.h, P521.n), (p25519, W25519.h, W25519.n), (p448, W448.h, W448.n),
    (secp256k1.p, secp256k1.h, secp256k1.n)], tr c.1 c.2.1 c.2.2 ^ 2 ≤ 4 * c.1 := by decide +kernel

/-- 3.2: a group of order `h₁ n₁` with `n₁` prime. -/
def HasCofactor (G : Type) (h₁ : ℕ) : Prop := ∃ n₁ : ℕ, n₁.Prime ∧ Nat.card G = h₁ * n₁

omit [NeZero p] [GF.OddPrime p] in
private theorem cofactor {G G' : Type} {k h₁ : ℕ} (s : Nat.card G + Nat.card G' = 2 * Fintype.card (GF p) + 2)
    (c : Nat.card G = k) (hp : ((2 * (p + 1) - k) / h₁).Prime) (d : h₁ ∣ 2 * (p + 1) - k) : HasCofactor G' h₁ :=
  ⟨_, hp, by rw [Nat.mul_div_cancel' d]; rw [GF.card] at s; omega⟩

private theorem twist (D : Domain (.prime p)) [h : D.Valid] {d : GF p} (hd : ¬IsSquare d) {h₁ : ℕ}
    (hp : ((2 * (p + 1) - D.h * D.n) / h₁).Prime) (e : h₁ ∣ 2 * (p + 1) - D.h * D.n) :
    HasCofactor (D.weierstrass.twist d).Point h₁ :=
  cofactor (D.weierstrass.card_add_card_twist GF.two_ne_zero' hd) h.card hp e

theorem P224.twist {d} (hd : ¬IsSquare d) :
    HasCofactor (P224.weierstrass.twist d).Point (3 ^ 2 * 11 * 47 * 3015283 * 40375823 * 267983539294927) :=
  Sp800186.twist _ hd (by convert P224.prime_n₁ using 1; decide +kernel) (by decide +kernel)
theorem P256.twist {d} (hd : ¬IsSquare d) :
    HasCofactor (P256.weierstrass.twist d).Point (3 * 5 * 13 * 179) :=
  Sp800186.twist _ hd (by convert P256.prime_n₁ using 1; decide +kernel) (by decide +kernel)
theorem P384.twist {d} (hd : ¬IsSquare d) :
    HasCofactor (P384.weierstrass.twist d).Point 1 :=
  Sp800186.twist _ hd (by convert P384.prime_n₁ using 1; decide +kernel) (by decide +kernel)
theorem P521.twist {d} (hd : ¬IsSquare d) :
    HasCofactor (P521.weierstrass.twist d).Point (5 * 7 * 69697531 * 635884237) :=
  Sp800186.twist _ hd (by convert P521.prime_n₁ using 1; decide +kernel) (by decide +kernel)
theorem W25519.twist {d} (hd : ¬IsSquare d) : HasCofactor (W25519.weierstrass.twist d).Point 4 :=
  Sp800186.twist _ hd primes25519.2.2 (by decide +kernel)
theorem W448.twist {d} (hd : ¬IsSquare d) : HasCofactor (W448.weierstrass.twist d).Point 4 :=
  Sp800186.twist _ hd primes448.2.2 (by decide +kernel)

/-- 3.2.1.2, footnote 1. -/
theorem P224.n₁_eq : (2 * P224.p + 2 - P224.n) / (3 ^ 2 * 11 * 47 * 3015283 * 40375823 * 267983539294927) =
    177594041488131583478651368420021457 := by decide +kernel

theorem Curve25519.twist {d} (hd : ¬IsSquare d) : HasCofactor (Montgomery.Point ⟨Curve25519.A, Curve25519.B * d⟩) 4 :=
  cofactor (Curve25519.card_add_card_twist (by decide +kernel) hd) valid.2.2.2 primes25519.2.2 (by decide +kernel)
theorem Curve448.twist {d} (hd : ¬IsSquare d) : HasCofactor (Montgomery.Point ⟨Curve448.A, Curve448.B * d⟩) 4 :=
  cofactor (Curve448.card_add_card_twist (by decide +kernel) hd) valid.2.2.2 primes448.2.2 (by decide +kernel)

/-- The twist of a complete Edwards curve is not complete, so its points are counted in the Montgomery model. -/
private theorem twist_edwards (D : EdwardsDomain p) [D.Complete] (v : D.Valid) {δ : GF p} (hd : ¬IsSquare δ)
    (three : (3 : GF p) ≠ 0) (hp : ((2 * (p + 1) - D.h * D.n) / 4).Prime) (e : 4 ∣ 2 * (p + 1) - D.h * D.n) :
    HasCofactor (montgomeryOf ⟨D.a * δ, D.d * δ⟩).Point 4 := by
  obtain ⟨φ, -⟩ := edwards_montgomery D.toEdwards
  have : δ ≠ 0 := fun e => hd (e ▸ IsSquare.zero)
  rw [show montgomeryOf ⟨D.a * δ, D.d * δ⟩ = ⟨(montgomeryOf D.toEdwards).A, (montgomeryOf D.toEdwards).B * δ⁻¹⟩ by
    simp only [montgomeryOf, ← sub_mul]; congr 1 <;> field_simp]
  exact cofactor (Montgomery.card_add_card_twist _ three (by simpa)) ((Nat.card_congr φ.toEquiv).symm.trans v.2.2.2) hp e

theorem Edwards25519.twist {δ} (hd : ¬IsSquare δ) :
    HasCofactor (montgomeryOf ⟨Edwards25519.a * δ, Edwards25519.d * δ⟩).Point 4 :=
  twist_edwards _ valid hd (by decide +kernel) primes25519.2.2 (by decide +kernel)
theorem Edwards448.twist {δ} (hd : ¬IsSquare δ) :
    HasCofactor (montgomeryOf ⟨Edwards448.a * δ, Edwards448.d * δ⟩).Point 4 :=
  twist_edwards _ valid hd (by decide +kernel) primes448.2.2 (by decide +kernel)
theorem E448.twist {δ} (hd : ¬IsSquare δ) : HasCofactor (montgomeryOf ⟨E448.a * δ, E448.d * δ⟩).Point 4 :=
  twist_edwards _ valid hd (by decide +kernel) primes448.2.2 (by decide +kernel)

private theorem isSquare {x : GF p} (h : x ^ (p / 2) = 1 ∧ (-1 : GF p) ≠ 1 ∧ x ≠ 0) : IsSquare x :=
  (GF.pow_half x h.2.2).elim (·.1) fun e => absurd (e.2.symm.trans h.1) h.2.1

/-- 3.2.2.1, 3.2.2.2, C.2.2. -/
theorem squares_montgomery :
    (¬IsSquare (Curve25519.A ^ 2 - 4) ∧ IsSquare (Curve25519.A + 2)) ∧
    (¬IsSquare (Curve448.A ^ 2 - 4) ∧ IsSquare (Curve448.A - 2) ∧ ¬IsSquare (Curve448.A + 2)) :=
  ⟨⟨GF.not_isSquare (by decide +kernel), isSquare (by decide +kernel)⟩, GF.not_isSquare (by decide +kernel),
    isSquare (by decide +kernel), GF.not_isSquare (by decide +kernel)⟩

/-- 3.2.3. -/
theorem complete_edwards : Edwards25519.Complete ∧ Edwards448.Complete ∧ E448.Complete :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ## A.1 The formulas for doubling -/

theorem double_weierstrass (W : Weierstrass (GF p)) {x₁ y₁ : GF p} (h : some (x₁, y₁) ≠ Weierstrass.neg (some (x₁, y₁))) :
    W.add (some (x₁, y₁)) (some (x₁, y₁)) =
      let l := (3 * x₁ ^ 2 + W.a) / (2 * y₁); let x := l ^ 2 - 2 * x₁; some (x, l * (x₁ - x) - y₁) := by
  simp [Weierstrass.neg] at h
  simp [Weierstrass.add, h, sub_sub, two_mul x₁]

theorem double_montgomery (M : Montgomery (GF p)) {u₁ v₁ : GF p} (h : some (u₁, v₁) ≠ Montgomery.neg (some (u₁, v₁))) :
    M.add (some (u₁, v₁)) (some (u₁, v₁)) =
      let l := (3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) / (2 * M.B * v₁); let u := M.B * l ^ 2 - M.A - 2 * u₁
      some (u, l * (u₁ - u) - v₁) := by
  simp [Montgomery.neg] at h
  simp [Montgomery.add, h, sub_sub, two_mul u₁, add_assoc]

theorem double_edwards (E : Edwards (GF p)) (x₁ y₁ : GF p) : E.add (x₁, y₁) (x₁, y₁) =
    (2 * x₁ * y₁ / (1 + E.d * x₁ ^ 2 * y₁ ^ 2), (y₁ ^ 2 - E.a * x₁ ^ 2) / (1 - E.d * x₁ ^ 2 * y₁ ^ 2)) := by
  simp only [Edwards.add]; congr 2 <;> ring

theorem order_two_edwards (E : Edwards (GF p)) [E.Complete] :
    addOrderOf (⟨(0, -1), by simp [Edwards.OnCurve]⟩ : E.Point) = 2 :=
  addOrderOf_eq_prime ((Edwards.Point.two_nsmul_eq_zero _).2 rfl) fun e =>
    GF.two_ne_zero' (p := p) (by have : (-1 : GF p) = 1 := congrArg (·.1.2) e; linear_combination -this)

end Standards.Sp800186

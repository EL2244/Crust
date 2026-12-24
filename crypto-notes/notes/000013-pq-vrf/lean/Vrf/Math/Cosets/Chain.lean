import Vrf.Math.Cosets.Statement
/-! # The ring (Z/2^e)[X]/(X^d + 1) is a chain ring -/
noncomputable section
namespace Vrf.Math.Cosets
open Common Digest Vrf.Math.Ring Finset

section general
variable {A : Type} [CommRing A] {π : A}
/-- If π is nilpotent and each element is a unit or a multiple of π, each element is a unit times a power of π, or 0. -/
theorem unit_mul_pow (nil : IsNilpotent π) (h : ∀ a : A, IsUnit a ∨ π ∣ a) (a : A) :
    a = 0 ∨ ∃ (j : ℕ) (u : Aˣ), a = u * π ^ j := by
  obtain ⟨n, hn⟩ := nil
  have key : ∀ m, (∃ (j : ℕ) (u : Aˣ), a = u * π ^ j) ∨ π ^ m ∣ a := by
    intro m
    induction m with
    | zero => exact .inr (by simp)
    | succ m ih =>
      rcases ih with ih | ⟨b, rfl⟩
      · exact .inl ih
      · rcases h b with ⟨u, rfl⟩ | ⟨c, rfl⟩
        · exact .inl ⟨m, u, mul_comm ..⟩
        · exact .inr ⟨c, by ring⟩
  rcases key n with k | k
  · exact .inr k
  · exact .inl (by rwa [hn, zero_dvd_iff] at k)
theorem dvd_pow_of_not_dvd (nil : IsNilpotent π) (h : ∀ a : A, IsUnit a ∨ π ∣ a) {a : A} {j : ℕ} (ha : ¬ π ^ (j + 1) ∣ a) :
    a ∣ π ^ j := by
  rcases unit_mul_pow nil h a with rfl | ⟨i, u, rfl⟩
  · exact absurd (dvd_zero _) ha
  · rw [Units.mul_left_dvd]
    exact pow_dvd_pow _ (by by_contra c; exact ha (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _))
theorem ideal_eq_span (nil : IsNilpotent π) (h : ∀ a : A, IsUnit a ∨ π ∣ a) (I : Ideal A) : ∃ j, I = Ideal.span {π ^ j} := by
  classical
  have ex : ∃ j, π ^ j ∈ I := by obtain ⟨n, hn⟩ := nil; exact ⟨n, hn ▸ I.zero_mem⟩
  refine ⟨Nat.find ex, le_antisymm (fun a ha => Ideal.mem_span_singleton.2 ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 (Nat.find_spec ex))⟩
  rcases unit_mul_pow nil h a with rfl | ⟨i, u, rfl⟩
  · exact dvd_zero _
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.find_min' ex ((I.unit_mul_mem_iff_mem u.isUnit).1 ha))) _
/-- (1 + x)^(2^(k+1)) = 1 + x^(2^(k+1)) + 2·(x^(2^k) + 2g). -/
theorem one_add_pow (x : A) (k : ℕ) : ∃ g, (1 + x) ^ 2 ^ (k + 1) = 1 + x ^ 2 ^ (k + 1) + 2 * (x ^ 2 ^ k + 2 * g) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(x ^ 2 ^ k + 2 * g) * (1 + x ^ 2 ^ (k + 1)) + (x ^ 2 ^ k + 2 * g) ^ 2, ?_⟩
    rw [pow_succ 2 (k + 1), pow_mul, pow_mul, hg]; ring
end general

variable {d q : ℕ} {ι : Type} [Pow2 d] [hq : Pow2 q]

omit hq in
theorem two_pow_eq_zero {s : ℕ} (h : q ∣ 2 ^ s) : (2 : Poly d (ZMod q)) ^ s = 0 := by
  rw [← map_ofNat (const : ZMod q →+* Poly d (ZMod q)) 2, ← map_pow, show (2 : ZMod q) ^ s = 0 by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 h, map_zero]
theorem two_nilpotent : IsNilpotent (2 : Poly d (ZMod q)) := let ⟨e, he⟩ := hq.out; ⟨e, two_pow_eq_zero he.dvd⟩
theorem two : Two d q := fun hd => by
  obtain ⟨k, hk⟩ := Pow2.out (d := d)
  obtain _ | k := k
  · omega
  obtain ⟨g, hg⟩ := one_add_pow (X : Poly d (ZMod q)) k
  rw [← hk, X_pow_d] at hg
  have u : IsUnit ((X : Poly d (ZMod q)) ^ 2 ^ k + 2 * g) :=
    ((Commute.all ..).isNilpotent_mul_right two_nilpotent).isUnit_add_left_of_commute (isUnit_X.pow _) (Commute.all ..)
  exact ⟨u.unit⁻¹, by rw [hg, Units.eq_inv_mul_iff_mul_eq]; simp [mul_comm]⟩
/-- The generator of the maximal ideal: 1 + X, or 2 where d = 1 and 1 + X is 0. -/
def gen (d q : ℕ) [NeZero d] : Poly d (ZMod q) := if d = 1 then 2 else 1 + X
omit hq in
theorem gen_eq (hd : 1 < d) : gen d q = 1 + X := if_neg (by omega)
theorem two_eq_gen : ∃ u : (Poly d (ZMod q))ˣ, (2 : Poly d (ZMod q)) = (u : Poly d (ZMod q)) * gen d q ^ d := by
  by_cases h : d = 1
  · exact ⟨1, by simp [gen, h]⟩
  · have hd : 1 < d := by have := NeZero.ne d; omega
    rw [gen_eq hd]; exact two hd
theorem gen_nilpotent : IsNilpotent (gen d q) := by
  obtain ⟨u, hu⟩ := two_eq_gen (d := d) (q := q)
  have := two_nilpotent (d := d) (q := q)
  rw [hu, IsUnit.isNilpotent_unit_mul_of_commute_iff u.isUnit (Commute.all ..)] at this
  exact IsNilpotent.of_pow this
theorem unit_or_two (a : ZMod q) : IsUnit a ∨ 2 ∣ a := by
  obtain ⟨e, he⟩ := hq.out
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | h
  · exact .inr ⟨m, by push_cast; ring⟩
  · exact .inl ((ZMod.isUnit_iff_coprime n q).2 (he ▸ (Nat.coprime_two_right.2 h).pow_right e))
theorem unit_or_gen (a : Poly d (ZMod q)) : IsUnit a ∨ gen d q ∣ a := by
  have one : gen d q ∣ 1 + X := by
    by_cases h : d = 1
    · have := X_pow_d (d := d) (S := ZMod q)
      conv at this => lhs; rw [show ∀ x : Poly d (ZMod q), x ^ d = x by simp [h]]
      simp [this]
    · rw [gen, if_neg h]
  have two : gen d q ∣ 2 := by
    obtain ⟨u, hu⟩ := two_eq_gen (d := d) (q := q)
    exact hu ▸ Dvd.dvd.mul_left (dvd_pow_self _ (NeZero.ne d)) _
  obtain ⟨b, hb⟩ : gen d q ∣ a - const (∑ k, a k * (-1) ^ (k : ℕ)) := by
    conv => rhs; lhs; rw [eq_sum a]
    rw [map_sum, ← sum_sub_distrib]
    refine dvd_sum fun k _ => ?_
    rw [map_mul, ← mul_sub, map_pow, map_neg, map_one]
    exact Dvd.dvd.mul_left (one.trans (by simpa [add_comm] using sub_dvd_pow_sub_pow (X : Poly d (ZMod q)) (-1) k)) _
  rw [sub_eq_iff_eq_add.1 hb]
  rcases unit_or_two (∑ k, a k * (-1) ^ (k : ℕ)) with h | h
  · exact .inl (((Commute.all ..).isNilpotent_mul_right gen_nilpotent).isUnit_add_right_of_commute (h.map _) (Commute.all ..))
  · exact .inr (dvd_add (dvd_mul_right ..) (two.trans (by simpa [map_ofNat] using map_dvd (const : ZMod q →+* Poly d (ZMod q)) h)))
theorem ideals : Ideals d q := fun hd I => gen_eq (q := q) hd ▸ ideal_eq_span gen_nilpotent unit_or_gen I

theorem two_pow_eq_gen (s : ℕ) : ∃ u : (Poly d (ZMod q))ˣ, (2 : Poly d (ZMod q)) ^ s = (u : Poly d (ZMod q)) * gen d q ^ (d * s) := by
  obtain ⟨u, hu⟩ := two_eq_gen (d := d) (q := q)
  exact ⟨u ^ s, by rw [hu, mul_pow, pow_mul, Units.val_pow_eq_pow_val]⟩
omit hq in
theorem two_pow_mul_apply (s : ℕ) (a : Poly d (ZMod q)) (u : Fin d) : ((2 : Poly d (ZMod q)) ^ s * a : Poly d (ZMod q)) u = 2 ^ s * a u := by
  simpa using Poly.natCast_mul_apply (2 ^ s) a u
/-- An element that is nonzero modulo 2^s stays so modulo q, unless 2^s is 0 there. -/
theorem not_dvd_cast {s : ℕ} {a : Poly d ℤ} (h : ∃ u, ¬ 2 ^ s ∣ a u) (hs : 2 ^ s ∣ q) : ¬ (2 : Poly d (ZMod q)) ^ s ∣ cast (ZMod q) a := by
  rintro ⟨b, hb⟩
  obtain ⟨u, hu⟩ := h
  have := congrFun hb u
  rw [show cast (ZMod q) a u = (a u : ZMod q) from rfl, two_pow_mul_apply] at this
  have := congrArg (ZMod.castHom hs (ZMod (2 ^ s))) this
  rw [map_intCast, map_mul, map_pow, map_ofNat, show (2 : ZMod (2 ^ s)) ^ s = 0 by exact_mod_cast ZMod.natCast_self (2 ^ s),
    zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  exact hu (by exact_mod_cast this)
theorem two_pow_dvd_or (s : ℕ) : 2 ^ s ∣ q ∨ q ∣ 2 ^ (s - 1) := by
  obtain ⟨e, rfl⟩ := hq.out
  by_cases h : s ≤ e
  · exact .inl (pow_dvd_pow _ h)
  · exact .inr (pow_dvd_pow _ (by omega))
/-- An element that is nonzero modulo 2^(s + 1) divides 2^s·(1 + X)^(d - 1). -/
theorem dvd_fine {s : ℕ} {a : Poly d ℤ} (h : ∃ u, ¬ 2 ^ (s + 1) ∣ a u) : cast (ZMod q) a ∣ 2 ^ s * (1 + X) ^ (d - 1) := by
  rcases two_pow_dvd_or (q := q) (s + 1) with hs | hs
  · have := not_dvd_cast h hs
    obtain ⟨u, hu⟩ := two_pow_eq_gen (d := d) (q := q) (s + 1)
    obtain ⟨v, hv⟩ := two_pow_eq_gen (d := d) (q := q) s
    have hd := Nat.pos_of_neZero d
    rw [hu, Units.mul_left_dvd, show d * (s + 1) = d * s + (d - 1) + 1 by rw [mul_add]; omega] at this
    have e : (1 + X : Poly d (ZMod q)) ^ (d - 1) = gen d q ^ (d - 1) := by
      by_cases h1 : d = 1
      · rw [show d - 1 = 0 by omega, pow_zero, pow_zero]
      · rw [gen, if_neg h1]
    rw [hv, e, mul_assoc, Units.dvd_mul_left, ← pow_add]
    exact dvd_pow_of_not_dvd gen_nilpotent unit_or_gen this
  · rw [two_pow_eq_zero (s := s) hs, zero_mul]; exact dvd_zero _
theorem dvd_two_pow {s : ℕ} {a : Poly d ℤ} (h : ∃ u, ¬ 2 ^ s ∣ a u) : cast (ZMod q) a ∣ 2 ^ s := by
  rcases two_pow_dvd_or (q := q) s with hs | hs
  · have := not_dvd_cast h hs
    obtain ⟨u, hu⟩ := two_pow_eq_gen (d := d) (q := q) s
    rw [hu, Units.mul_left_dvd] at this
    rw [hu, Units.dvd_mul_left]
    exact dvd_pow_of_not_dvd gen_nilpotent unit_or_gen fun c => this ((pow_dvd_pow _ (Nat.le_succ _)).trans c)
  · rw [two_pow_eq_zero (hs.trans (pow_dvd_pow _ (Nat.sub_le ..)))]; exact dvd_zero _
omit hq in
/-- A multiple of one entry is a combination of all. -/
theorem exists_sum [Fintype ι] {x : ι → Poly d ℤ} {l : ι} {y : Poly d (ZMod q)} (h : cast (ZMod q) (x l) ∣ y) :
    ∃ g : ι → Poly d (ZMod q), ∑ l, g l * cast (ZMod q) (x l) = y := by
  classical
  obtain ⟨b, rfl⟩ := h
  exact ⟨Pi.single l b, by rw [Fintype.sum_eq_single l] <;> simp +contextual [mul_comm]⟩
theorem contains [Fintype ι] : Contains d q ι := fun _ _ ⟨_, u, h⟩ => exists_sum (dvd_two_pow ⟨u, by exact_mod_cast h⟩)
end Vrf.Math.Cosets

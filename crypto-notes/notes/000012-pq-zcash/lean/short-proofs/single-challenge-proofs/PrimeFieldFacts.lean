import Mathlib
/-! The field facts at the primes q1, q2: the fields reg and two of Sch, and packed defects. -/
open Finset Polynomial
namespace QuarticPacking
theorem anis {F : Type*} [Field F] {n : F} (h : ¬ IsSquare n) {u v : F} (e : u^2 = n * v^2) : u = 0 ∧ v = 0 := by
  have : v = 0 := by
    by_contra z; exact h ⟨u / v, by field_simp; linear_combination -e⟩
  subst this; exact ⟨by simpa using e, rfl⟩
/-- 3 and -3 non-squares: every nonzero a+bx+cx²+dx³ with x⁴=3 is a unit (two norm steps). -/
theorem unit4 {F E : Type*} [Field F] [CommRing E] (φ : F →+* E) (h3 : ¬ IsSquare (3:F)) (hm : ¬ IsSquare (-3:F))
    (x : E) (hx : x^4 = 3) (a b c d : F) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    IsUnit (φ a + φ b * x + φ c * x^2 + φ d * x^3) := by
  have n : (a^2+3*c^2-6*b*d)^2 - 3 * (2*a*c - b^2 - 3*d^2)^2 ≠ 0 := fun z => by
    obtain ⟨u, v⟩ := anis h3 (sub_eq_zero.1 z)
    obtain ⟨k, l⟩ := anis hm (u := a^2 - 3*c^2) (v := b^2 - 3*d^2) (by
      linear_combination (a^2+3*c^2+6*b*d) * u - 3 * (2*a*c + b^2 + 3*d^2) * v)
    obtain ⟨a0, c0⟩ := anis h3 (sub_eq_zero.1 k)
    obtain ⟨b0, d0⟩ := anis h3 (sub_eq_zero.1 l)
    exact h ⟨a0, b0, c0, d0⟩
  have u := (n.isUnit).map φ
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at u
  generalize φ a = a at *; generalize φ b = b at *; generalize φ c = c at *; generalize φ d = d at *
  have s1 : (a + b*x + c*x^2 + d*x^3) * (a - b*x + c*x^2 - d*x^3) = (a^2+3*c^2-6*b*d) + (2*a*c - b^2 - 3*d^2) * x^2 := by
    linear_combination (c^2 - 2*b*d - d^2*x^2) * hx
  refine isUnit_of_mul_isUnit_left (y := (a - b*x + c*x^2 - d*x^3) * ((a^2+3*c^2-6*b*d) - (2*a*c - b^2 - 3*d^2) * x^2)) ?_
  convert u using 1
  rw [← mul_assoc, s1]; linear_combination (-(2*a*c - b^2 - 3*d^2)^2) * hx
theorem dig (p : ℤ) (m : ℕ) : ∀ f : ℕ → ℤ, (∀ i, |f i| < p) →
    |∑ i ∈ range m, p^i * f i| < p^m ∧ (∑ i ∈ range m, p^i * f i = 0 → ∀ i < m, f i = 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro f hf
    obtain ⟨a, b⟩ := ih (fun i => f (i+1)) (fun i => hf _)
    have e : ∑ i ∈ range (m+1), p^i * f i = p * (∑ i ∈ range m, p^i * f (i+1)) + f 0 := by
      rw [sum_range_succ', mul_sum]; simp [pow_succ', mul_assoc]
    have p0 : 0 < p := (abs_nonneg _).trans_lt (hf 0)
    have h0 := abs_lt.1 (hf 0)
    rw [e]; rw [abs_lt] at a
    refine ⟨abs_lt.2 ⟨by rw [pow_succ']; nlinarith, by rw [pow_succ']; nlinarith⟩, fun z => ?_⟩
    have s : ∑ i ∈ range m, p^i * f (i+1) = 0 := by
      rcases lt_trichotomy (∑ i ∈ range m, p^i * f (i+1)) 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rintro (_ | i) hi
    · simpa [s] using z
    · exact b s i (by omega)
theorem grp {E : Type*} [AddCommMonoid E] (g : ℕ → E) (m : ℕ) :
    ∑ a ∈ range (4*m), g a = ∑ i ∈ range m, (g (4*i) + g (4*i+1) + g (4*i+2) + g (4*i+3)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ← ih, show 4*(m+1) = 4*m+1+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]; simp only [add_assoc]
theorem small {q : ℕ} {z : ℤ} (h : |z| < q) (e : (z : ZMod q) = 0) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).1 e) h
theorem reg1 {q : ℕ} [Fact q.Prime] {E : Type*} [CommRing E] (φ : ZMod q →+* E) (h3 : ¬ IsSquare (3:ZMod q))
    (hm : ¬ IsSquare (-3:ZMod q)) (x : E) (hx : x^4 = 3) (p e : ℕ) (hp : p^((e+3)/4) < q)
    (nb : Fin e → ℤ) (h0 : nb ≠ 0) (hb : ∀ a, |nb a| < p) : IsUnit (∑ a : Fin e, nb a • (x^(a.1 % 4) * (p:E)^(a.1 / 4))) := by
  obtain ⟨a0, ha0⟩ := Function.ne_iff.1 h0
  let f : ℕ → ℤ := fun a => if h : a < e then nb ⟨a, h⟩ else 0
  have hf : ∀ a, |f a| < p := fun a => by
    simp only [f]; split_ifs
    · exact hb _
    · simpa using (abs_nonneg _).trans_lt (hb a0)
  set m := (e+3)/4 with hmm
  let co : ℕ → ℤ := fun s => ∑ i ∈ range m, (p:ℤ)^i * f (4*i+s)
  have e1 : ∑ a : Fin e, nb a • (x^(a.1 % 4) * (p:E)^(a.1 / 4)) = ∑ a ∈ range (4*m), f a • (x^(a % 4) * (p:E)^(a / 4)) := by
    rw [← sum_subset (range_mono (show e ≤ 4*m by omega)) (fun a _ ha => by simp [f, show ¬ a < e by simpa using ha]), sum_range]
    exact sum_congr rfl fun a _ => by simp [f]
  have e2 : ∑ a ∈ range (4*m), f a • (x^(a % 4) * (p:E)^(a / 4)) = φ (co 0) + φ (co 1) * x + φ (co 2) * x^2 + φ (co 3) * x^3 := by
    rw [grp]; simp only [map_intCast, co]; push_cast
    simp only [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show 4*i % 4 = 0 by omega, show (4*i+1) % 4 = 1 by omega, show (4*i+2) % 4 = 2 by omega, show (4*i+3) % 4 = 3 by omega,
      show 4*i / 4 = i by omega, show (4*i+1) / 4 = i by omega, show (4*i+2) / 4 = i by omega, show (4*i+3) / 4 = i by omega]
    simp only [zsmul_eq_mul, add_zero]; ring
  rw [e1, e2]
  refine unit4 φ h3 hm x hx _ _ _ _ fun ⟨c0, c1, c2, c3⟩ => ha0 ?_
  have k : ∀ s, (co s : ZMod q) = 0 → ∀ i < m, f (4*i+s) = 0 := fun s z =>
    have d := dig p m (fun i => f (4*i+s)) (fun i => hf _)
    d.2 (small (d.1.trans (by exact_mod_cast hp)) z)
  have a := a0.2
  have : f (4 * (a0.1/4) + a0.1 % 4) = 0 := by
    refine k _ ?_ _ (by omega)
    have : a0.1 % 4 = 0 ∨ a0.1 % 4 = 1 ∨ a0.1 % 4 = 2 ∨ a0.1 % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> assumption
  rw [Nat.div_add_mod] at this
  simpa [f] using this

abbrev q1 : ℕ := 1125899302862849
abbrev q2 : ℕ := 1125898849878017
theorem q_eq : q1 = 2^50 - 36 * 2^24 + 1 ∧ q2 = 2^50 - 63 * 2^24 + 1 := by norm_num
theorem fac {r a b k : ℕ} (hr : r.Prime) (ha : a.Prime) (hb : b.Prime) (h : r ∣ 2^k * a * b) : r = 2 ∨ r = a ∨ r = b := by
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr ha).1 h))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr hb).1 h))
theorem q1_prime : q1.Prime := by
  refine lucas_primality _ 3 (by reduce_mod_char) fun r hr h => ?_
  rcases fac (k := 26) (a := 4093) (b := 4099) hr (by norm_num) (by norm_num) h with rfl | rfl | rfl <;>
    (reduce_mod_char; decide)
theorem q2_prime : q2.Prime := by
  refine lucas_primality _ 3 (by reduce_mod_char) fun r hr h => ?_
  rcases fac (k := 24) (a := 1699) (b := 39499) hr (by norm_num) (by norm_num) h with rfl | rfl | rfl <;>
    (reduce_mod_char; decide)
instance : Fact q1.Prime := ⟨q1_prime⟩
instance : Fact q2.Prime := ⟨q2_prime⟩
theorem n1 : ¬ IsSquare (3 : ZMod q1) ∧ ¬ IsSquare (-3 : ZMod q1) := by
  constructor <;> (rw [ZMod.euler_criterion _ (by decide)]; reduce_mod_char; decide)
theorem n2 : ¬ IsSquare (3 : ZMod q2) ∧ ¬ IsSquare (-3 : ZMod q2) := by
  constructor <;> (rw [ZMod.euler_criterion _ (by decide)]; reduce_mod_char; decide)
abbrev Ef (q : ℕ) := AdjoinRoot (X^4 - C 3 : (ZMod q)[X])
theorem rt (q : ℕ) : (AdjoinRoot.root _ : Ef q)^4 = 3 := by
  have := AdjoinRoot.eval₂_root (X^4 - C 3 : (ZMod q)[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, map_ofNat (AdjoinRoot.of _)] at this
  exact sub_eq_zero.1 this
instance nt (q : ℕ) [Fact q.Prime] : Nontrivial (Ef q) :=
  AdjoinRoot.nontrivial _ (by rw [degree_X_pow_sub_C (by norm_num)]; decide)
abbrev R := Ef q1 × Ef q2
noncomputable def x : R := (AdjoinRoot.root _, AdjoinRoot.root _)
noncomputable def th (p e : ℕ) (a : Fin e) : R := x^(a.1 % 4) * (p:R)^(a.1 / 4)
/-- field reg of Sch, p = 2p'+1 -/
theorem reg (p' e : ℕ) (hp : (2*p'+1)^((e+3)/4) < q2) (nb : Fin e → ℤ) (h0 : nb ≠ 0) (hb : ∀ a, |nb a| ≤ 2 * p') :
    IsUnit (∑ a, nb a • th (2*p'+1) e a) := by
  have hb' : ∀ a, |nb a| < (2*p'+1 : ℕ) := fun a => by have := hb a; push_cast; omega
  refine Prod.isUnit_iff.2 ⟨?_, ?_⟩
  · rw [Prod.fst_sum]; exact reg1 (AdjoinRoot.of _) n1.1 n1.2 _ (rt q1) _ e (hp.trans (by norm_num)) nb h0 hb'
  · rw [Prod.snd_sum]; exact reg1 (AdjoinRoot.of _) n2.1 n2.2 _ (rt q2) _ e hp nb h0 hb'
theorem two : IsUnit (2 : R) := by
  simpa [th] using reg 1 1 (by norm_num) (fun _ => 2) (by decide) (by simp)
theorem zero1 {q : ℕ} [Fact q.Prime] (h3 : ¬ IsSquare (3:ZMod q)) (hm : ¬ IsSquare (-3:ZMod q)) (a b c d : ℤ)
    (h : (a : Ef q) + (b : Ef q) * AdjoinRoot.root _ + (c : Ef q) * AdjoinRoot.root _ ^2 + (d : Ef q) * AdjoinRoot.root _ ^3 = 0) :
    (q:ℤ) ∣ a ∧ (q:ℤ) ∣ b ∧ (q:ℤ) ∣ c ∧ (q:ℤ) ∣ d := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra n
  have := unit4 (AdjoinRoot.of _) h3 hm _ (rt q) _ _ _ _ n
  simp only [map_intCast] at this
  exact this.ne_zero h
/-- packed integer defects: zero in R and of size below q1 q2 means zero over Z -/
theorem pack (a b c d : ℤ) (ha : |a| < q1 * q2) (hb : |b| < q1 * q2) (hc : |c| < q1 * q2) (hd : |d| < q1 * q2)
    (h : (a + b * x + c * x^2 + d * x^3 : R) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨a1, b1, c1, d1⟩ := zero1 n1.1 n1.2 a b c d (congrArg Prod.fst h)
  obtain ⟨a2, b2, c2, d2⟩ := zero1 n2.1 n2.2 a b c d (congrArg Prod.snd h)
  have co : IsCoprime (q1:ℤ) (q2:ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes q1_prime q2_prime).2 (by norm_num))
  exact ⟨Int.eq_zero_of_abs_lt_dvd (co.mul_dvd a1 a2) ha, Int.eq_zero_of_abs_lt_dvd (co.mul_dvd b1 b2) hb,
    Int.eq_zero_of_abs_lt_dvd (co.mul_dvd c1 c2) hc, Int.eq_zero_of_abs_lt_dvd (co.mul_dvd d1 d2) hd⟩
end QuarticPacking
#print axioms QuarticPacking.reg
#print axioms QuarticPacking.two
#print axioms QuarticPacking.pack

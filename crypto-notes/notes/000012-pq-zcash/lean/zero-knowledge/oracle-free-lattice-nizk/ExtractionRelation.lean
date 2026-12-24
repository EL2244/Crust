import Mathlib
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RingExtraction
open Finset
section
variable {R d κ ι σ ρ μ : Type} [CommRing R] [Fintype d] [Fintype κ] [Fintype ι] [Fintype σ] [Fintype ρ] [Fintype μ]
  (bs : Module.Basis d ℤ R)
noncomputable def co (x : R) (k : d) : ℝ := (bs.repr x k : ℤ)
noncomputable def n2 (x : R) : ℝ := ∑ k, co bs x k ^ 2
theorem n2_nn (x : R) : 0 ≤ n2 bs x := sum_nonneg fun _ _ => sq_nonneg _
theorem co_le (x : R) (k : d) : |co bs x k| ≤ √(n2 bs x) :=
  Real.abs_le_sqrt (single_le_sum (f := fun k => co bs x k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))
theorem co_int (z : ℤ) (x : R) (k : d) : co bs (z * x) k = z * co bs x k := by rw [← zsmul_eq_mul]; simp [co, -zsmul_eq_mul]
theorem co_add (x y : R) (k : d) : co bs (x + y) k = co bs x k + co bs y k := by simp [co]
theorem co_sub (x y : R) (k : d) : co bs (x - y) k = co bs x k - co bs y k := by simp [co]
theorem lift0 (q : ℤ) (x : R) (h : (q:R) ∣ x) (b : ∀ k, |co bs x k| < q) : x = 0 := by
  obtain ⟨z, rfl⟩ := h
  refine bs.repr.injective (Finsupp.ext fun k => ?_)
  have := b k
  unfold co at this
  refine (Int.eq_zero_of_abs_lt_dvd (m := q) ⟨bs.repr z k, by rw [← zsmul_eq_mul]; simp [-zsmul_eq_mul]⟩ (by exact_mod_cast this)).trans (by simp)
theorem cls {x T : ℝ} (T0 : 0 < T) (h : x / T ^ 2 ≤ 1) : √x ≤ T :=
  Real.sqrt_le_iff.2 ⟨T0.le, by rwa [div_le_one (by positivity)] at h⟩
/-- public data: crs a, h, g (a_a a_b = Σ g Bg), sent t, f1, f2, statement τ, wiring, LN = L∘(slot map), all lifted to R; ip = 1/p mod q. -/
structure Pub (R κ ι σ ρ : Type) [CommRing R] where
  (ip : ℤ) (a t : κ → R) (h Bg f1 f2 : ι → R) (g : σ → ι → R) (wa wb wc : σ → κ) (LN : (κ → R) →ₗ[ℤ] ρ → ℤ) (τ : ρ → ℤ)
variable (P : Pub R κ ι σ ρ)
def Pub.us (r : σ) : R := (P.t (P.wa r) * P.t (P.wb r) - P.t (P.wc r)) * P.ip
def Pub.ps (r : σ) (s1 s2 : R) : R := ((P.a (P.wa r) * P.t (P.wb r) + P.a (P.wb r) * P.t (P.wa r) - P.a (P.wc r)) * P.ip
  - ∑ i, P.g r i * P.f1 i) * s1 + (∑ i, P.g r i * P.f2 i) * s2
/-- the relation -/
def Wit {p : ℕ} (L : ρ → κ → μ → ZMod p) (w : κ → μ → ZMod p) : Prop :=
  (∀ r m, w (P.wa r) m * w (P.wb r) m = w (P.wc r) m) ∧ ∀ j, ∑ k, ∑ m, L j k m * w k m = P.τ j
/-- setup facts and the lift condition -/
structure Cond (p : ℕ) (q : ℤ) (sl : μ → R →+* ZMod p) (L : ρ → κ → μ → ZMod p) (D Ts Tw Te Tx Tk go Lo : ℝ) : Prop where
  cs : ∀ x y k, |co bs (x * y) k| ≤ √(n2 bs x) * √(n2 bs y)
  hp : q ∣ p * P.ip - 1
  hg : ∀ r, (q:R) ∣ P.a (P.wa r) * P.a (P.wb r) - ∑ i, P.g r i * P.Bg i
  gop : ∀ r (e : ι → R), √(n2 bs (∑ i, P.g r i * e i)) ≤ go * √(∑ i, n2 bs (e i))
  Lop : ∀ x j, |(P.LN x j : ℝ)| ≤ Lo * √(∑ k, n2 bs (x k))
  hL : ∀ x j, (P.LN x j : ZMod p) = ∑ k, ∑ m, L j k m * sl m (x k)
  hτ : ∀ j, |(P.τ j : ℝ)| ≤ p
  pos : 0 < Ts ∧ 0 < Tw ∧ 0 < Te ∧ 0 < Tx ∧ 0 < Tk ∧ 0 ≤ go ∧ 0 ≤ Lo
  Dp : D < p
  a1 : Tw ^ 2 + D * Tw + p * (go * (Te * Ts / 2)) + D * p * Tx < q
  a2 : Lo * Tw + D * p + p * Tk < q
theorem ext {p : ℕ} [Fact p.Prime] {q : ℤ} {sl : μ → R →+* ZMod p} {L : ρ → κ → μ → ZMod p} {D Ts Tw Te Tx Tk go Lo : ℝ}
    (c : Cond bs P p q sl L D Ts Tw Te Tx Tk go Lo) (δ : ℕ) (d1 : 1 ≤ δ) (dD : (δ:ℝ) ≤ D)
    (s1 s2 : R) (φ : κ → R) (e1 e2 : ι → R) (ex : σ → R) (ek : ρ → ℤ)
    (hw : ∀ k, (q:R) ∣ δ * P.t k - P.a k * s1 - φ k)
    (h1 : ∀ i, (q:R) ∣ δ * P.f1 i - (P.h i * s2 + P.Bg i * P.ip * s1) - e1 i)
    (h2 : ∀ i, (q:R) ∣ δ * P.f2 i - P.h i * s1 - e2 i)
    (hx : ∀ r, (q:R) ∣ δ * P.us r - P.ps r s1 s2 - ex r)
    (hk : ∀ j, q ∣ δ * (P.ip * (P.LN P.t j - P.τ j)) - P.ip * P.LN (fun k => P.a k * s1) j - ek j)
    (bud : (n2 bs s1 + n2 bs s2) / Ts ^ 2 + (∑ k, n2 bs (φ k)) / Tw ^ 2 + (∑ i, n2 bs (e1 i) + ∑ i, n2 bs (e2 i)) / Te ^ 2
      + (∑ r, n2 bs (ex r)) / Tx ^ 2 + (∑ j, (ek j : ℝ) ^ 2) / Tk ^ 2 ≤ 1) :
    Wit P L fun k m => sl m (φ k) / δ := by
  obtain ⟨Ts0, Tw0, Te0, Tx0, Tk0, go0, Lo0⟩ := c.pos
  have n : (δ : ZMod p) ≠ 0 := fun z => by
    have := Nat.le_of_dvd d1 ((ZMod.natCast_eq_zero_iff _ _).1 z)
    have h : (δ:ℝ) < p := dD.trans_lt c.Dp
    have : δ < p := by exact_mod_cast h
    omega
  have nn := n2_nn bs
  have sn : ∀ {α : Type} [Fintype α] (x : α → R), 0 ≤ ∑ i, n2 bs (x i) := fun x => sum_nonneg fun _ _ => nn _
  have b1 : 0 ≤ (n2 bs s1 + n2 bs s2) / Ts ^ 2 := div_nonneg (add_nonneg (nn _) (nn _)) (sq_nonneg _)
  have b2 := div_nonneg (sn φ) (sq_nonneg Tw)
  have b3 := div_nonneg (add_nonneg (sn e1) (sn e2)) (sq_nonneg Te)
  have b4 := div_nonneg (sn ex) (sq_nonneg Tx)
  have b5 : 0 ≤ (∑ j, (ek j : ℝ) ^ 2) / Tk ^ 2 := by positivity
  have cw : √(∑ k, n2 bs (φ k)) ≤ Tw := cls Tw0 (by linarith)
  have cw' : ∀ k, √(n2 bs (φ k)) ≤ Tw := fun k =>
    (Real.sqrt_le_sqrt (single_le_sum (f := fun k => n2 bs (φ k)) (fun _ _ => nn _) (mem_univ k))).trans cw
  have cx : ∀ r, √(n2 bs (ex r)) ≤ Tx := fun k =>
    (Real.sqrt_le_sqrt (single_le_sum (f := fun k => n2 bs (ex k)) (fun _ _ => nn _) (mem_univ k))).trans (cls Tx0 (by linarith))
  have ck : ∀ j, |(ek j : ℝ)| ≤ Tk := fun j =>
    (Real.abs_le_sqrt (single_le_sum (f := fun k => (ek k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))).trans (cls Tk0 (by linarith))
  have cr : √(∑ i, n2 bs (e1 i)) * √(n2 bs s1) + √(∑ i, n2 bs (e2 i)) * √(n2 bs s2) ≤ Te * Ts / 2 := by
    have h : (n2 bs s1 + n2 bs s2) / Ts ^ 2 + (∑ i, n2 bs (e1 i) + ∑ i, n2 bs (e2 i)) / Te ^ 2 ≤ 1 := by linarith
    rw [← Real.sq_sqrt (nn s1), ← Real.sq_sqrt (nn s2), ← Real.sq_sqrt (sn e1), ← Real.sq_sqrt (sn e2),
      div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)] at h
    generalize √(∑ i, n2 bs (e1 i)) = A at *; generalize √(∑ i, n2 bs (e2 i)) = B at *
    generalize √(n2 bs s1) = x at *; generalize √(n2 bs s2) = y at *
    refine le_of_mul_le_mul_left ?_ (mul_pos Te0 Ts0)
    nlinarith [sq_nonneg (A * Ts - x * Te), sq_nonneg (B * Ts - y * Te)]
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have dl0 : (0:ℝ) ≤ δ := Nat.cast_nonneg _
  constructor
  · intro r m
    have id : φ (P.wa r) * φ (P.wb r) - ((δ:ℤ):R) * φ (P.wc r) + ((p:ℤ):R) * ((∑ i, P.g r i * e1 i) * s1 - (∑ i, P.g r i * e2 i) * s2)
        - ((δ * p : ℤ):R) * ex r = 0 := by
      refine lift0 bs q _ ?_ fun k => ?_
      · have hp : (q:R) ∣ p * P.ip - 1 := by exact_mod_cast map_dvd (Int.castRingHom R) c.hp
        have E1 := dvd_sum (s := univ) fun i _ => (h1 i).mul_left (P.g r i)
        have E2 := dvd_sum (s := univ) fun i _ => (h2 i).mul_left (P.g r i)
        have a1 : ∑ i, P.g r i * (δ * P.f1 i - (P.h i * s2 + P.Bg i * P.ip * s1) - e1 i) = δ * ∑ i, P.g r i * P.f1 i
            - s2 * ∑ i, P.g r i * P.h i - P.ip * s1 * ∑ i, P.g r i * P.Bg i - ∑ i, P.g r i * e1 i := by
          simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        have a2 : ∑ i, P.g r i * (δ * P.f2 i - P.h i * s1 - e2 i) = δ * ∑ i, P.g r i * P.f2 i
            - s1 * ∑ i, P.g r i * P.h i - ∑ i, P.g r i * e2 i := by
          simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [a1] at E1; rw [a2] at E2
        obtain ⟨z1, E1⟩ := E1; obtain ⟨z2, E2⟩ := E2; obtain ⟨zp, hp⟩ := hp; obtain ⟨zg, hg⟩ := c.hg r
        obtain ⟨za, ha⟩ := hw (P.wa r); obtain ⟨zb, hb⟩ := hw (P.wb r); obtain ⟨zc, hc⟩ := hw (P.wc r)
        obtain ⟨zx, hx⟩ := hx r
        unfold Pub.us Pub.ps at hx
        push_cast
        set ta := P.t (P.wa r); set tb := P.t (P.wb r); set tc := P.t (P.wc r)
        set aa := P.a (P.wa r); set ab := P.a (P.wb r); set ac := P.a (P.wc r)
        exact ⟨-(za * φ (P.wb r)) - (δ * ta - aa * s1) * zb + δ * zc - p * s1 * z1 + p * s2 * z2 + δ * p * zx + p * P.ip * s1 ^ 2 * zg
          - (δ ^ 2 * (ta * tb - tc) - δ * (aa * tb + ab * ta - ac) * s1 + s1 ^ 2 * aa * ab) * zp, by
          linear_combination -(φ (P.wb r)) * ha - (δ * ta - aa * s1) * hb + δ * hc - p * s1 * E1 + p * s2 * E2 + δ * p * hx
            + p * P.ip * s1 ^ 2 * hg - (δ ^ 2 * (ta * tb - tc) - δ * (aa * tb + ab * ta - ac) * s1 + s1 ^ 2 * aa * ab) * hp⟩
      · rw [co_sub, co_add, co_sub, co_int, co_int, co_int, co_sub]; push_cast
        have u1 := abs_le.1 ((c.cs _ _ k).trans (mul_le_mul (cw' (P.wa r)) (cw' (P.wb r)) (Real.sqrt_nonneg _) Tw0.le))
        have u2 := abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul ((abs_of_nonneg dl0).le.trans dD) ((co_le bs _ k).trans (cw' (P.wc r))) (abs_nonneg _) (dl0.trans dD)))
        have u3 := (c.cs _ s1 k).trans (mul_le_mul_of_nonneg_right (c.gop r e1) (Real.sqrt_nonneg _))
        have u4 := (c.cs _ s2 k).trans (mul_le_mul_of_nonneg_right (c.gop r e2) (Real.sqrt_nonneg _))
        have u5 := ((abs_sub _ _).trans (add_le_add u3 u4)).trans (by linarith [mul_le_mul_of_nonneg_left cr go0] : _ ≤ go * (Te * Ts / 2))
        have u6 := abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul (abs_of_nonneg p0).le u5 (abs_nonneg _) p0))
        have u7 := abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul ((abs_of_nonneg (mul_nonneg dl0 p0)).le.trans (mul_le_mul_of_nonneg_right dD p0))
          ((co_le bs _ k).trans (cx r)) (abs_nonneg _) (mul_nonneg (dl0.trans dD) p0)))
        have := c.a1
        rw [abs_lt]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, u6.1, u6.2, u7.1, u7.2]
    have := congrArg (sl m) id
    simp only [map_sub, map_add, map_mul, map_intCast, map_zero, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, map_natCast] at this
    field_simp; linear_combination this
  · intro j
    choose z hz using hw
    have e : φ = (δ:ℤ) • P.t - (fun k => P.a k * s1) - q • z := by
      funext k; simp only [Pi.sub_apply, Pi.smul_apply]; simp only [zsmul_eq_mul, Int.cast_natCast]; linear_combination -hz k
    have e' : P.LN φ j = δ * P.LN P.t j - P.LN (fun k => P.a k * s1) j - q * P.LN z j := by
      rw [e, map_sub, map_sub, map_smul, map_smul]; rfl
    have id : P.LN φ j - δ * P.τ j - p * ek j = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := q) ?_ ?_
      · obtain ⟨zp, hp⟩ := c.hp; obtain ⟨zk, hk⟩ := hk j
        exact ⟨p * zk - P.LN z j - (δ * (P.LN P.t j - P.τ j) - P.LN (fun k => P.a k * s1) j) * zp, by
          linear_combination e' + p * hk - (δ * (P.LN P.t j - P.τ j) - P.LN (fun k => P.a k * s1) j) * hp⟩
      · have u1 := abs_le.1 ((c.Lop φ j).trans (mul_le_mul_of_nonneg_left cw Lo0))
        have u2 := abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul ((abs_of_nonneg dl0).le.trans dD) (c.hτ j) (abs_nonneg _) (dl0.trans dD)))
        have u3 := abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul (abs_of_nonneg p0).le (ck j) (abs_nonneg _) p0))
        have := c.a2
        have h : |(P.LN φ j : ℝ) - δ * P.τ j - p * ek j| < q := by
          rw [abs_lt]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2]
        exact_mod_cast h
    have := congrArg (Int.cast : ℤ → ZMod p) id
    push_cast at this
    rw [c.hL, ZMod.natCast_self] at this
    simp only [← mul_div_assoc, ← sum_div]; rw [div_eq_iff n]; linear_combination this
end
section Negacyclic
open Polynomial
variable (n : ℕ)
lemma monic_f : (X ^ (n + 1) + 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ℤ) (Nat.succ_ne_zero n)
abbrev Rd := AdjoinRoot (X ^ (n + 1) + 1 : ℤ[X])
noncomputable def pb : PowerBasis ℤ (Rd n) := AdjoinRoot.powerBasis' (monic_f n)
lemma pb_dim : (pb n).dim = n + 1 := by
  show (X ^ (n + 1) + 1 : ℤ[X]).natDegree = n + 1
  rw [← C_1]; exact natDegree_X_pow_add_C
lemma gen_pow : (pb n).gen ^ (n + 1) = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ (n + 1) + 1 : ℤ[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this
/-- Cond.cs holds in Z[X]/(X^d+1) with the coefficient basis. -/
theorem cs_neg (x y : Rd n) (k) : |co (pb n).basis (x * y) k| ≤ √(n2 (pb n).basis x) * √(n2 (pb n).basis y) := by
  have hd := pb_dim n
  have hk := k.2
  let s : Fin (pb n).dim → Fin (pb n).dim := fun i =>
    if h : i.1 ≤ k.1 then ⟨k.1 - i.1, by omega⟩ else ⟨k.1 + (n + 1) - i.1, by omega⟩
  have inj : Function.Injective s := fun i j h => by
    have := i.2; have := j.2
    simp only [s] at h; split_ifs at h <;> simp only [Fin.ext_iff] at h ⊢ <;> omega
  have step : ∀ i l : Fin (pb n).dim, (pb n).basis i * (pb n).basis l =
      if h : i.1 + l.1 < (pb n).dim then (pb n).basis ⟨i.1 + l.1, h⟩ else - (pb n).basis ⟨i.1 + l.1 - (n + 1), by omega⟩ := by
    intro i l
    split_ifs with h
    · simp [pow_add]
    · simp only [PowerBasis.coe_basis]
      rw [← pow_add, show i.1 + l.1 = n + 1 + (i.1 + l.1 - (n + 1)) by omega, pow_add, gen_pow]; simp
  have one : ∀ i, co (pb n).basis ((pb n).basis i * y) k = (if i.1 ≤ k.1 then 1 else -1) * co (pb n).basis y (s i) := fun i => by
    have : ((pb n).basis.coord k) ∘ₗ (LinearMap.mulLeft ℤ ((pb n).basis i)) = (if i.1 ≤ k.1 then 1 else -1 : ℤ) • (pb n).basis.coord (s i) :=
      (pb n).basis.ext fun l => by
        have := l.2; have := i.2
        show (pb n).basis.repr ((pb n).basis i * (pb n).basis l) k = _ * (pb n).basis.repr ((pb n).basis l) (s i)
        rw [step]; simp only [s]
        split_ifs <;> simp only [map_neg, Module.Basis.repr_self, Finsupp.neg_apply, Finsupp.single_apply, Fin.ext_iff] <;>
          split_ifs <;> omega
    have h2 : (pb n).basis.repr ((pb n).basis i * y) k = (if i.1 ≤ k.1 then 1 else -1) * (pb n).basis.repr y (s i) := LinearMap.congr_fun this y
    unfold co; rw [h2]; push_cast; rfl
  have ex : co (pb n).basis (x * y) k = ∑ i, co (pb n).basis x i * co (pb n).basis ((pb n).basis i * y) k := by
    conv_lhs => rw [← (pb n).basis.sum_repr x, sum_mul]
    simp only [co, map_sum, smul_mul_assoc, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]; push_cast; rfl
  have e2 : ∑ i, co (pb n).basis ((pb n).basis i * y) k ^ 2 = n2 (pb n).basis y := by
    rw [n2, ← (Finite.injective_iff_bijective.1 inj).sum_comp (fun k => co (pb n).basis y k ^ 2)]
    exact sum_congr rfl fun i _ => by rw [one]; split_ifs <;> ring
  rw [ex, ← Real.sqrt_mul (n2_nn _ _), ← e2]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
end Negacyclic
end RingExtraction
#print axioms RingExtraction.ext
#print axioms RingExtraction.cs_neg

import Proof.Weil.Lang
import Proof.Weil.Bombieri
import Proof.Weil.Euler

/-! # Points with given trace and given character -/
namespace HashToGroup.Proof.Weil.Data
open NistP Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K] [IsAlgClosed K] (d : Data K p)

theorem orb_succ {X : Type*} (f : X → X) (k : ℕ) (x : X) : orb f (k + 1) x = f^[k] x ::ₘ orb f k x := by
  simp [orb, Multiset.range_succ]

theorem iterate_sub_pt (k : ℕ) (P Q : d.P) : d.fr^[k] (P - Q) = d.fr^[k] P - d.fr^[k] Q := by
  rw [eq_sub_iff_add_eq, ← d.iterate_add_pt, sub_add_cancel]

/-- The trace of `Frobenius Q - Q` telescopes. -/
theorem orb_sum_lang (Q : d.P) (k : ℕ) : (orb d.fr k (d.fr Q - Q)).sum = d.fr^[k] Q - Q := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [orb_succ, Multiset.sum_cons, ih, d.iterate_sub_pt, ← Function.iterate_succ_apply]
    abel

theorem xf_iterate (P : d.P) (k : ℕ) : d.xf (d.fr^[k] P) = d.xf P ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', d.xf_fr, ih, ← pow_mul, ← pow_succ]

include d in
theorem p_eq : p = 2 * (p / 2) + 1 := by
  have h3 := d.three_lt
  have := (Fact.out : p.Prime).eq_two_or_odd
  omega

/-- A power of Frobenius multiplies a square root of `x(P) - c` by the character of the norm. -/
theorem sqrt_pow (P : d.P) {w : K} (hw : w ^ 2 = d.xf P) (k : ℕ) :
    w ^ p ^ k = ((orb d.fr k P).map d.xf).prod ^ (p / 2) * w := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [orb_succ, Multiset.map_cons, Multiset.prod_cons, mul_pow, mul_assoc, ← ih, d.xf_iterate, ← hw]
    have : p ^ (k + 1) = 2 * p ^ k * (p / 2) + p ^ k := by
      conv_lhs => rw [pow_succ]; arg 2; rw [d.p_eq]
      ring
    rw [this, pow_add, pow_mul, pow_mul]

/-- A point whose abscissa lies in the prime field is fixed by the square of Frobenius. -/
theorem mem_fix_two {Q : d.P} {x y : K} (hQ : IsAff Q x y) (hx : x ^ p = x) : Q ∈ fix d.fr 2 := by
  have h1 := d.isAff_iterate hQ 1
  rw [pow_one, hx] at h1
  simp only [Function.iterate_one] at h1
  have := (h1.x_eq_iff hQ).1 rfl
  show d.fr (d.fr Q) = Q
  rcases this with h | h
  · rw [h, h]
  · have hn : d.fr (-Q) = - d.fr Q := map_neg d.frHom Q
    rw [h, hn, h, neg_neg]

/-- Translation by a fixed point, as rational functions with one denominator. -/
theorem exists_data (σ : d.P) (hσ : d.fr σ = σ) (e : K) :
    ∃ X' Y' W' D : R2 d.g (d.Phi d.c), ∀ (Q : d.P) (x y x2 y2 w : K), IsAff Q x y → x ^ p ≠ x →
      IsAff (Q + σ) x2 y2 → ∀ hZ : OnY d.g (d.Phi d.c) (x, y, w * (x ^ p - x)),
        ev hZ D ≠ 0 ∧ x2 * ev hZ D = ev hZ X' ∧ y2 * ev hZ D = ev hZ Y' ∧
          e * w * (x2 ^ p - x2) * ev hZ D = ev hZ W' := by
  by_cases h0 : σ = 0
  · subst h0
    refine ⟨rx _ _, ry _ _, algebraMap K _ e * rw _ _, 1, ?_⟩
    intro Q x y x2 y2 w hQ hx h2 hZ
    rw [add_zero] at h2
    obtain ⟨rfl, rfl⟩ := hQ.unique h2
    simp only [map_one, map_mul, ev_rx, ev_ry, ev_rw, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    refine ⟨one_ne_zero, mul_one _, mul_one _, by ring⟩
  · obtain ⟨s, t, hs⟩ := exists_isAff h0
    have hsp : s ^ p = s := by
      have h1 := d.isAff_iterate hs 1
      rw [pow_one] at h1
      simp only [Function.iterate_one, hσ] at h1
      exact (h1.unique hs).1
    let u := rx d.g (d.Phi d.c)
    let v := ry d.g (d.Phi d.c)
    let δ := u - algebraMap K _ s
    let A := (v - algebraMap K _ t) ^ 2 - (u + algebraMap K _ s) * δ ^ 2
    let B := (v - algebraMap K _ t) * (u * δ ^ 2 - A) - v * δ ^ 3
    refine ⟨A * (δ ^ 2) ^ p * δ * (u ^ p - u), B * (δ ^ 2) ^ p * (u ^ p - u),
      algebraMap K _ e * rw _ _ * (A ^ p * δ ^ 3 - A * (δ ^ 2) ^ p * δ), (δ ^ 2) ^ p * δ ^ 3 * (u ^ p - u), ?_⟩
    intro Q x y x2 y2 w hQ hx h2 hZ
    have hxs : x ≠ s := by rintro rfl; exact hx hsp
    have hd : x - s ≠ 0 := sub_ne_zero.2 hxs
    have hadd := hQ.add hs hxs (l := (y - t) / (x - s)) (by field_simp)
    obtain ⟨hx2, hy2⟩ := h2.unique hadd
    have hA : (y - t) ^ 2 - (x + s) * (x - s) ^ 2 = x2 * (x - s) ^ 2 := by rw [hx2]; field_simp; ring
    have hB : (y - t) * (x * (x - s) ^ 2 - x2 * (x - s) ^ 2) - y * (x - s) ^ 3 = y2 * (x - s) ^ 3 := by
      rw [hy2, ← hx2]; field_simp
    simp only [u, v, δ, A, B, map_mul, map_sub, map_add, map_pow, ev_rx, ev_ry, ev_rw, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, hA, hB]
    refine ⟨?_, by ring, by ring, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd)) (pow_ne_zero _ hd)) (sub_ne_zero.2 hx)
    · rw [mul_pow]; ring

theorem upper_large (σ : d.P) (e : ℤ) (he : e = 1 ∨ e = -1) : ∃ C j0 : ℕ, ∀ j, j0 ≤ j →
    2 * (fix d.fr 1).ncard *
      {P ∈ fix d.fr (2 * j) | (orb d.fr (2 * j) P).sum = σ ∧ d.chiD (orb d.fr (2 * j) P) = e}.ncard
      ≤ p ^ (2 * j) + C * p ^ j := by
  classical
  by_cases hσ : d.fr σ = σ
  swap
  · refine ⟨0, 0, fun j _ => ?_⟩
    have : {P ∈ fix d.fr (2 * j) | (orb d.fr (2 * j) P).sum = σ ∧ d.chiD (orb d.fr (2 * j) P) = e} = ∅ := by
      ext P
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hP, rfl, -⟩
      exact hσ (d.sum_fixed (orb_stable hP).1)
    rw [this]; simp
  have hp2 : p ≠ 2 := by have := d.three_lt; omega
  obtain ⟨X', Y', W', D, hdata⟩ := d.exists_data σ hσ (e : K)
  obtain ⟨C, j0, hC⟩ := bombieri (p := p) d.good X' Y' W' D
  let bad := (d.fix_finite (k := 2) (by norm_num)).toFinset
  refine ⟨C + 2 * bad.card, j0 + 1, fun j hj => ?_⟩
  set k := 2 * j with hk
  have hk0 : 0 < k := by omega
  have hMfin : {P ∈ fix d.fr k | (orb d.fr k P).sum = σ ∧ d.chiD (orb d.fr k P) = e}.Finite :=
    (d.fix_finite hk0).subset (fun P hP => hP.1)
  have hFfin := d.fix_finite (k := 1) one_pos
  rw [Set.ncard_eq_toFinset_card _ hMfin, Set.ncard_eq_toFinset_card _ hFfin]
  set M := hMfin.toFinset with hM
  set F := hFfin.toFinset with hF
  choose sec hsec using d.lang_surjective
  have hlang : ∀ R ∈ F, ∀ P, d.fr (sec P + R) - (sec P + R) = P := by
    intro R hR P
    have hR' : d.fr R = R := by simpa [hF, fix] using hR
    have : d.fr (sec P + R) = d.fr (sec P) + d.fr R := map_add d.frHom _ _
    rw [this, hR']
    have := hsec P
    rw [add_sub_add_right_eq_sub, this]
  let T := (F ×ˢ M).image (fun RP => sec RP.2 + RP.1)
  have hT : T.card = F.card * M.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨R, P⟩ h1 ⟨R', P'⟩ h2 h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    simp only at h
    have hPP : P = P' := by rw [← hlang R h1.1 P, h, hlang R' h2.1 P']
    subst hPP
    rw [add_left_cancel h]
  have hTM : ∀ Q ∈ T, d.fr Q - Q ∈ M := by
    intro Q hQ
    obtain ⟨⟨R, P⟩, h1, rfl⟩ := Finset.mem_image.1 hQ
    rw [Finset.mem_product] at h1
    simp only
    rw [hlang R h1.1 P]; exact h1.2
  let cond : K × K × K → Prop := fun Z => ∃ hZ : OnY d.g (d.Phi d.c) Z, ev hZ D ≠ 0 ∧
      Z.1 ^ p ^ k * ev hZ D = ev hZ X' ∧ Z.2.1 ^ p ^ k * ev hZ D = ev hZ Y' ∧ Z.2.2 ^ p ^ k * ev hZ D = ev hZ W'
  have key : ∀ Q ∈ T \ bad, ∃ x y W, IsAff Q x y ∧ W ≠ 0 ∧ cond (x, y, W) ∧ cond (x, y, -W) := by
    intro Q hQ
    rw [Finset.mem_sdiff] at hQ
    have hnb : Q ∉ fix d.fr 2 := by simpa [bad] using hQ.2
    have hQ0 : Q ≠ 0 := by rintro rfl; exact hnb (d.iterate_zero_pt 2)
    obtain ⟨x, y, hxy⟩ := exists_isAff hQ0
    have hx : x ^ p ≠ x := fun h => hnb (d.mem_fix_two hxy h)
    have hm := hTM Q hQ.1
    simp only [hM, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    obtain ⟨hfix, hsum, hchi⟩ := hm
    obtain ⟨x', y', hP, hPhi⟩ := d.lang_x hxy hx d.c
    have hxf : d.xf (d.fr Q - Q) = x' - d.c := by
      obtain ⟨h, h'⟩ := hP
      rw [h']; rfl
    have h2 : IsAff (Q + σ) (x ^ p ^ k) (y ^ p ^ k) := by
      have := d.isAff_iterate hxy k
      rw [← hsum, d.orb_sum_lang, add_sub_cancel]
      exact this
    have hn : ((orb d.fr k (d.fr Q - Q)).map d.xf).prod ^ (p / 2) = (e : K) := by
      rw [← chi_cast hp2 (d.prod_fixed (orb_stable hfix).1), ← hchi]; rfl
    have he0 : (e : K) ≠ 0 := by rcases he with h | h <;> simp [h]
    have hc : ∀ w : K, w ^ 2 = x' - d.c → cond (x, y, w * (x ^ p - x)) := by
      intro w hw
      have hZ : OnY d.g (d.Phi d.c) (x, y, w * (x ^ p - x)) := by
        refine ⟨?_, ?_⟩
        · simpa [g] using hxy.eqn
        · simp only [mul_pow, hw, hPhi]
      obtain ⟨a1, a2, a3, a4⟩ := hdata Q x y _ _ w hxy hx h2 hZ
      refine ⟨hZ, a1, a2, a3, ?_⟩
      rw [← a4]
      have hw' := d.sqrt_pow (d.fr Q - Q) (hw.trans hxf.symm) k
      simp only
      rw [mul_pow, hw', hn, sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm p]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (x' - d.c) (n := 2) (by norm_num)
    have hw0 : w ≠ 0 := by
      rintro rfl
      have hz : d.xf (d.fr Q - Q) = 0 := by rw [hxf, ← hw]; simp
      have hmem : (0 : K) ∈ (orb d.fr k (d.fr Q - Q)).map d.xf := by
        refine Multiset.mem_map.2 ⟨_, ?_, hz⟩
        exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hk0, rfl⟩
      rw [Multiset.prod_eq_zero hmem, zero_pow (by have := d.three_lt; omega)] at hn
      exact he0 hn.symm
    refine ⟨x, y, w * (x ^ p - x), hxy, mul_ne_zero hw0 (sub_ne_zero.2 hx), hc w hw, ?_⟩
    have := hc (-w) (by rw [neg_sq, hw])
    rwa [neg_mul] at this
  choose! fx fy fW hf using key
  let S := ((T \ bad) ×ˢ (Finset.univ : Finset Bool)).image
    (fun Qb => (fx Qb.1, fy Qb.1, if Qb.2 then fW Qb.1 else - fW Qb.1))
  have hS : S.card = (T \ bad).card * 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    · simp
    rintro ⟨Q, b⟩ h1 ⟨Q', b'⟩ h2 h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    simp only [Prod.mk.injEq] at h
    obtain ⟨h3, h4, h5⟩ := h
    have hQ : Q = Q' := (hf Q h1.1).1.point_eq (by rw [h3, h4]; exact (hf Q' h2.1).1)
    subst hQ
    have hW := (hf Q h1.1).2.1
    have hne : fW Q ≠ - fW Q := fun h => mul_ne_zero d.two_ne hW (by linear_combination h)
    cases b <;> cases b' <;> simp only [if_true, Bool.false_eq_true, if_false] at h5
    · rfl
    · exact absurd h5.symm hne
    · exact absurd h5 hne
    · rfl
  have hB := hC j (by omega) S (by
    intro Z hZ
    obtain ⟨⟨Q, b⟩, h1, rfl⟩ := Finset.mem_image.1 hZ
    have h2 := hf Q (Finset.mem_product.1 h1).1
    cases b
    · exact h2.2.2.2
    · exact h2.2.2.1)
  have h1 : T.card ≤ (T \ bad).card + bad.card := Finset.card_le_card_sdiff_add_card
  have h2 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [mul_assoc, ← hT, add_mul]
  have h3 : 2 * bad.card ≤ 2 * bad.card * p ^ j := Nat.le_mul_of_pos_right _ h2
  rw [← hk] at hB
  omega

theorem upper (σ : d.P) (e : ℤ) (he : e = 1 ∨ e = -1) : ∃ C : ℕ, ∀ j, 1 ≤ j →
    2 * (fix d.fr 1).ncard *
      {P ∈ fix d.fr (2 * j) | (orb d.fr (2 * j) P).sum = σ ∧ d.chiD (orb d.fr (2 * j) P) = e}.ncard
      ≤ p ^ (2 * j) + C * p ^ j := by
  obtain ⟨C, j0, h⟩ := d.upper_large σ e he
  obtain ⟨C', h'⟩ := absorb (Fact.out : p.Prime).pos _ (fun j => p ^ (2 * j)) C j0 h
  exact ⟨C', fun j _ => h' j⟩

end HashToGroup.Proof.Weil.Data

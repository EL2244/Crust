import VrfRefine.Rotatable.Proof.Bits
/-! # The field K and the two rings -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust (nextOf Span index_loop)
open Aeneas.Std.WP ControlFlow

theorem word_fe (x : U128) : (fe x).word = x.val := rfl
theorem fe_eq (x : U128) : fe x = Gf.ofWord x.val := (Gf.ofWord_word (fe x)).symm
theorem fe_injective : Function.Injective fe := fun _ _ h => UScalar.eq_of_val_eq (congrArg Gf.word h)
theorem fe_of_zero {x : U128} (h : x.val = 0) : fe x = 0 := Gf.word_injective h
theorem fe_of_one {x : U128} (h : x.val = 1) : fe x = 1 := Gf.word_injective (h.trans (by decide +kernel))
@[simp] theorem fe_default : fe default = 0 := fe_of_zero (by simp)
@[step] theorem new_spec (x : U128) : arch.poly.Gf128.new x ⦃ r => r = x ⦄ := by simp [arch.poly.Gf128.new]
@[step] theorem bits_spec (x : U128) : arch.poly.Gf128.bits x ⦃ r => r = x ⦄ := by simp [arch.poly.Gf128.bits]
@[step] theorem gf_add_spec (a b : U128) : arch.poly.Gf128.add a b ⦃ r => fe r = fe a + fe b ⦄ := by
  simp only [arch.poly.Gf128.add, lift, bind_tc_ok, spec_ok]; rfl
@[step] theorem gf_mul_spec (a b : U128) : arch.poly.Gf128.mul a b ⦃ r => fe r = fe a * fe b ⦄ :=
  spec_bind (Primitives.mul_spec a b) fun _ h => (spec_ok _).2 h
@[step] theorem unreduced_zero_spec : arch.poly.Unreduced.zero ⦃ u => Primitives.Sums u 0 ⦄ :=
  spec_bind Primitives.zero_spec fun _ h => (spec_ok _).2 h
@[step] theorem add_product_spec {s} (u a b) (h : Primitives.Sums u s) :
    arch.poly.Unreduced.add_product u a b ⦃ v => Primitives.Sums v (s + fe a * fe b) ⦄ :=
  spec_bind (Primitives.add_product_spec u a b h) fun _ h => (spec_ok _).2 h
@[step] theorem reduce_spec {s} (u) (h : Primitives.Sums u s) : arch.poly.Unreduced.reduce u ⦃ r => fe r = s ⦄ :=
  spec_bind (Primitives.reduce_spec u h) fun _ h => (spec_ok _).2 h
@[step] theorem clmul_spec (a b : U64) : arch.poly.clmul a b ⦃ r => r.val = Faest.clmul a.val b.val ⦄ := Primitives.clmul_spec a b
@[step] theorem zero_spec : field.gf128.Gf128.zero ⦃ r => fe r = 0 ⦄ := (spec_ok _).2 (fe_of_zero rfl)
@[step] theorem one_spec : field.gf128.Gf128.one ⦃ r => fe r = 1 ⦄ := (spec_ok _).2 (fe_of_one rfl)
@[step] theorem select_spec {v} (a : U128) (b : U64) (h : IsBit b v) : field.gf128.Gf128.select a b ⦃ r => fe r = v • fe a ⦄ := by
  unfold field.gf128.Gf128.select
  step as ⟨m, hm⟩
  simp only [lift, bind_tc_ok, arch.poly.Gf128.bits, arch.poly.Gf128.new]
  step as ⟨w, hw, _⟩
  have c : (UScalar.cast .U128 m).val = m.val := by simp
  rcases h.cases with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [zero_smul]
    refine fe_of_zero ?_
    simp [hw, hm]
  · rw [one_smul]
    refine congrArg fe (UScalar.eq_of_val_eq ?_)
    rw [Rust.Scalar.and_low (k := 128), Nat.mod_eq_of_lt (b := 2 ^ 128) a.hBounds]
    rw [UScalar.val_or, hw, c, hm]
    simp only [U128.size, U128.numBits]; decide +kernel
@[step] theorem from_bit_spec {v} (b : U64) (h : IsBit b v) : field.gf128.Gf128.from_bit b ⦃ r => fe r = algebraMap F2 K v ⦄ := by
  unfold field.gf128.Gf128.from_bit
  step as ⟨o, ho⟩
  step as ⟨r, hr⟩
  rw [hr, ho, Algebra.algebraMap_eq_smul_one]
@[step] theorem is_zero_spec (a : U128) : field.gf128.Gf128.is_zero a ⦃ r => r = decide (fe a = 0) ⦄ := by
  simp only [field.gf128.Gf128.is_zero, arch.poly.Gf128.bits, bind_tc_ok, spec_ok, decide_eq_decide]
  exact ⟨fun e => fe_of_zero (e ▸ rfl), fun e => fe_injective (e.trans (fe_of_zero rfl).symm)⟩
/-- The power q - 2 inverts in a field of q elements. -/
theorem pow_card_sub_two {F : Type} [Field F] [Fintype F] {q : ℕ} (e : Fintype.card F = q) (h : 2 < q) (a : F) :
    a ^ (q - 2) = a⁻¹ := by
  subst e
  by_cases z : a = 0
  · rw [z, inv_zero, zero_pow (by omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, ← FiniteField.pow_card_sub_one_eq_one a z]; congr 1; omega
@[step] theorem invert_spec (a : U128) : field.gf128.Gf128.invert a ⦃ r => fe r = (fe a)⁻¹ ⦄ := by
  unfold field.gf128.Gf128.invert field.gf128.Gf128.invert_loop
  step as ⟨o, ho⟩
  refine index_loop _ (fun k (s : U128 × U128) => 1 ≤ k ∧ fe s.1 = fe a ^ 2 ^ (k - 1) ∧ fe s.2 = fe a ^ (2 ^ k - 2)) _ _ _ _
    (by simp) ⟨le_rfl, by simp, by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨s, r⟩ - e ⟨h0, h1, h2⟩
    simp only [field.gf128.Gf128.invert_loop.body, e, bind_tc_ok]
    step as ⟨s', hs⟩
    step as ⟨r', hr⟩
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    have hs : fe s' = fe a ^ 2 ^ i.val := by rw [hs, h1, ← pow_add, hk, pow_succ, Nat.mul_two]; rfl
    refine ⟨_, rfl, by omega, hs, ?_⟩
    rw [hr, h2, hs, ← pow_add, hk]
    have := Nat.two_pow_pos k
    congr 1; simp only [pow_succ]; omega
  · rintro it it' ⟨s, r⟩ e ⟨-, -, h⟩
    simp only [field.gf128.Gf128.invert_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.trans (pow_card_sub_two (Gf.card.trans (by simp)) (by simp) _)⟩
@[step] theorem dot_spec (a b : Slice U128) (h : a.val.length ≤ b.val.length) :
    field.gf128.dot a b ⦃ r => fe r = ∑ i ∈ Finset.range a.val.length, fe a.val[i]! * fe b.val[i]! ⦄ := by
  unfold field.gf128.dot field.gf128.dot_loop
  dsimp only
  step as ⟨p, hp, hl⟩
  step as ⟨z, hz⟩
  refine spec_bind (each_loop _ (fun k u => Primitives.Sums u (∑ i ∈ Finset.range k, fe a.val[i]! * fe b.val[i]!)) _ _ _
    (by simp) hz ?_ fun _ _ _ e => by simp [field.gf128.dot_loop.body, e]) fun u hu => reduce_spec u hu
  intro i it it' u hi e hu
  simp only [field.gf128.dot_loop.body, e, bind_tc_ok]
  have hi : i.val < a.val.length := by simpa using hi
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨v, hv⟩
  refine ⟨_, rfl, ?_⟩
  rw [Finset.sum_range_succ, getElem!_pos a.val i.val hi, getElem!_pos b.val i.val (by omega), ← hx]
  convert hv
  simp [hy, hp, List.slice]
theorem graded_field : Graded FieldRing fe fun _ => 0 where
  copy _ := rfl
  constant _ := (spec_ok _).2 ⟨rfl, rfl⟩
  plus a b _ _ := spec_mono (gf_add_spec a b) fun _ h => ⟨h, le_rfl⟩
  times a b _ := spec_mono (gf_mul_spec a b) fun _ h => ⟨h, le_rfl⟩
  scale a b _ := spec_mono (gf_mul_spec a b) fun _ h => ⟨h, le_rfl⟩

/-! ## Polynomials -/
abbrev Coeffs := Array U128 10#usize
/-- The value at t of the coefficients below n. -/
def upTo (t : K) (a : Coeffs) (n : ℕ) : K := ∑ i ∈ Finset.range n, fe a.val[i]! * t ^ i
def Above (a : Coeffs) (d : ℕ) : Prop := ∀ i, d < i → i < 10 → fe a.val[i]! = 0
theorem get_set (a : Coeffs) (i : Usize) (h : i.val < 10) (y : U128) (j : ℕ) :
    (a.set i y).val[j]! = if j = i.val then y else a.val[j]! := by
  split
  · subst_vars; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem upTo_set (t : K) (a : Coeffs) (i : Usize) (h : i.val < 10) {y : U128} {d : K} (e : fe y = fe a.val[i.val]! + d) :
    upTo t (a.set i y) 10 = upTo t a 10 + d * t ^ i.val := by
  have : ∀ j, fe (a.set i y).val[j]! * t ^ j = fe a.val[j]! * t ^ j + if j = i.val then d * t ^ j else 0 := fun j => by
    rw [get_set a i h]; split
    · subst_vars; rw [e, add_mul]
    · rw [add_zero]
  simp only [upTo, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, h, if_true]
theorem Above.upTo {a : Coeffs} {d : ℕ} (h : Above a d) (l : d ≤ 9) (t : K) : upTo t a 10 = upTo t a (d + 1) :=
  (Finset.sum_subset (Finset.range_mono (by omega)) fun i hi n => by
    rw [h i (by simpa using n) (by simpa using hi), zero_mul]).symm
theorem deg_good {p : vole.ring.Polynomial} (h : polyDeg p ≤ 9) :
    polyDeg p = p.degree.val ∧ p.degree.val ≤ 9 ∧ Above p.coefficients p.degree.val := by
  unfold polyDeg at *
  split at h
  · next c => exact ⟨if_pos c, c⟩
  · omega
theorem deg_eq {a : Coeffs} {d : Usize} (l : d.val ≤ 9) (h : Above a d.val) : polyDeg ⟨a, d⟩ = d.val := if_pos ⟨l, h⟩
theorem get_repeat {z : U128} (h : fe z = 0) (i : ℕ) : fe (Array.repeat 10#usize z).val[i]! = 0 := by
  simp only [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split
  · exact h
  · exact fe_default
theorem constant_run (c : U128) : vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.constant c ⦃ r => r.degree.val = 0 ∧
    ∀ i, fe r.coefficients.val[i]! = if i = 0 then fe c else 0 ⦄ := by
  unfold vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.constant
  step as ⟨z, hz⟩
  step as ⟨a, ha⟩
  refine ⟨rfl, fun i => ?_⟩
  rw [ha, get_set _ _ (by simp), apply_ite fe, get_repeat hz]; rfl
@[step] theorem committed_spec (a v : U128) :
    vole.ring.Polynomial.committed a v ⦃ p => polyDeg p = 1 ∧ ∀ t, polyVal t p = fe a + t * fe v ⦄ := by
  unfold vole.ring.Polynomial.committed
  step with constant_run as ⟨c, _, hc⟩
  step as ⟨x, hx⟩
  have h : Above x 1 := fun i l _ => by rw [hx, get_set _ _ (by simp), if_neg (by simpa using l.ne'), hc, if_neg (by omega)]
  refine ⟨deg_eq (by simp) h, fun t => (h.upTo (by omega) t).trans ?_⟩
  simp only [upTo, Finset.sum_range_succ, hx, get_set _ 1#usize (by simp)]
  simp only [apply_ite fe, hc]
  simp [mul_comm]
theorem plus_run (t : K) (a b) (ha : polyDeg a ≤ 9) (hb : polyDeg b ≤ 9) :
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus a b ⦃ r => polyVal t r = polyVal t a + polyVal t b ∧ polyDeg r ≤ max (polyDeg a) (polyDeg b) ⦄ := by
  obtain ⟨a1, a2, a3⟩ := deg_good ha
  obtain ⟨b1, b2, b3⟩ := deg_good hb
  unfold vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop
    vole.params.DEGREE
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun k (s : vole.ring.Polynomial) => s.degree = a.degree ∧ ∀ j, fe s.coefficients.val[j]! =
    fe a.coefficients.val[j]! + if j < k then fe b.coefficients.val[j]! else 0) (fun r => r.2 = b ∧ r.1.degree = a.degree ∧
      ∀ j < 10, fe r.1.coefficients.val[j]! = fe a.coefficients.val[j]! + fe b.coefficients.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, h1, fun j => ?_⟩
    rw [hc, get_set _ _ (by omega)]; split
    · next c =>
      subst c
      rw [hz, hx, hy, ← getElem!_pos, ← getElem!_pos, h2, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [h2]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨h1, h2⟩
    simp only [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, fun j l => by rw [h2, if_pos (by omega)]⟩
  · rintro ⟨⟨c, d⟩, b'⟩ ⟨e, e', h⟩
    dsimp only at e e' h
    subst b' d
    have v : upTo t c 10 = polyVal t a + polyVal t b := by
      rw [polyVal, polyVal, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j l => by rw [h j (by simpa using l), add_mul]
    have z : ∀ d, a.degree.val ≤ d → b.degree.val ≤ d → Above c d := fun d l l' j _ _ => by
      rw [h j ‹_›, a3 j (by omega) ‹_›, b3 j (by omega) ‹_›, add_zero]
    rw [a1, b1]
    simp only [uncurry_apply_pair]
    split
    · exact (spec_ok _).2 ⟨v, (deg_eq b2 (z _ (by scalar_tac) le_rfl)).trans_le (le_max_right ..)⟩
    · exact (spec_ok _).2 ⟨v, (deg_eq a2 (z _ le_rfl (by scalar_tac))).trans_le (le_max_left ..)⟩
theorem scale_run (t : K) (a c) (ha : polyDeg a ≤ 9) :
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale a c ⦃ r => polyVal t r = polyVal t a * fe c ∧ polyDeg r ≤ polyDeg a ⦄ := by
  obtain ⟨a1, a2, a3⟩ := deg_good ha
  unfold vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop
  step as ⟨n, hn⟩
  refine spec_bind (each_loop _ (fun k (s : Coeffs) => ∀ j, fe s.val[j]! = fe a.coefficients.val[j]! * if j < k then fe c else 1)
    _ _ _ (by simp) (by simp) ?_ fun _ _ _ e => by simp [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop.body, e]) ?_
  · intro i it it' s hi e h
    simp only [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [hy, get_set _ _ (by omega)]; split
    · next c =>
      subst c
      rw [hz, hx, ← getElem!_pos, h, if_neg (by omega), if_pos (by omega), mul_one]
    · rw [h]; congr 1; exact if_congr (by omega) rfl rfl
  · intro s h
    have z : Above s a.degree.val := fun j l l' => by rw [h, a3 j l l', zero_mul]
    refine (spec_ok _).2 ⟨(z.upTo a2 t).trans ?_, (deg_eq a2 z).trans_le a1.ge⟩
    rw [show polyVal t a = _ from a3.upTo a2 t, upTo, upTo, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j l => by rw [h, if_pos (by simpa [hn] using l), mul_right_comm]
theorem row_run (t : K) (a b c : Coeffs) (i n : Usize) {d} (l : i.val + n.val ≤ d + 1) (l' : d ≤ 9) (hi : i.val < 10) (hc : Above c d) :
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0 ⟨0#usize, n⟩ a b c i
      ⦃ r => upTo t r 10 = upTo t c 10 + fe a.val[i.val]! * t ^ i.val * upTo t b n.val ∧ Above r d ⦄ := by
  refine each_loop _ (fun k (r : Coeffs) => upTo t r 10 = upTo t c 10 + fe a.val[i.val]! * t ^ i.val * upTo t b k ∧ Above r d)
    _ _ _ (by simp) ⟨by simp [upTo], hc⟩ ?_
    fun _ _ _ e => by simp [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0.body, e]
  rintro j it it' s hj e ⟨h1, h2⟩
  simp only [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0.body, e, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨p, hp⟩
  step as ⟨k, hk⟩
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  step as ⟨k', hk'⟩
  step as ⟨r, hr⟩
  obtain rfl : k' = k := by scalar_tac
  refine ⟨_, rfl, ?_, fun m l _ => by rw [hr, get_set _ _ (by omega), if_neg (by omega)]; exact h2 m l ‹_›⟩
  rw [hr, upTo_set t s k' (by omega) (d := fe p) (by rw [hw, hu, ← getElem!_pos]), h1, hp, hx, hy, ← getElem!_pos, ← getElem!_pos, hk]
  simp only [upTo, Finset.sum_range_succ _ j.val]; ring
theorem times_run (t : K) (a b) (h : polyDeg a + polyDeg b ≤ 9) :
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times a b ⦃ r => polyVal t r = polyVal t a * polyVal t b ∧ polyDeg r ≤ polyDeg a + polyDeg b ⦄ := by
  obtain ⟨a1, a2, a3⟩ := deg_good (p := a) (by omega)
  obtain ⟨b1, b2, b3⟩ := deg_good (p := b) (by omega)
  rw [a1, b1] at h ⊢
  unfold vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0
  step as ⟨z, hz⟩
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun k (s : Coeffs) => upTo t s 10 = upTo t a.coefficients k * polyVal t b ∧
    Above s (a.degree.val + b.degree.val)) (fun r => r.1 = b ∧ upTo t r.2 10 = polyVal t a * polyVal t b ∧
      Above r.2 (a.degree.val + b.degree.val)) _ _ _ (by simp)
    ⟨by simp only [upTo, get_repeat hz]; simp, fun j _ _ => get_repeat hz j⟩ ?_ ?_) ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    refine spec_bind (row_run t _ _ s i m (by omega) h (by omega) h2) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, r2⟩
    rw [r1, h1, hm, show polyVal t b = _ from b3.upTo b2 t, upTo.eq_1 t _ (i.val + 1), Finset.sum_range_succ, add_mul]; rfl
  · rintro it it' s e ⟨h1, h2⟩
    simp only [vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [h1, hn, show polyVal t a = _ from a3.upTo a2 t], h2⟩
  · rintro ⟨b', c⟩ ⟨e, h1, h2⟩
    obtain rfl : b = b' := e.symm
    step as ⟨d, hd⟩
    exact ⟨h1, (deg_eq (by omega) (hd ▸ h2)).trans_le hd.le⟩
theorem graded_poly (t : K) : Graded PolyRing (polyVal t) polyDeg where
  copy _ := rfl
  constant c := spec_mono (constant_run c) fun ⟨a, d⟩ ⟨h1, h2⟩ =>
    ⟨by simp only [polyVal, h2]; simp, (deg_eq (h1.trans_le (by omega)) fun i l _ => by rw [h2, if_neg (by omega)]).trans h1⟩
  plus := plus_run t
  times := times_run t
  scale := scale_run t
end VrfRefine.Rotatable

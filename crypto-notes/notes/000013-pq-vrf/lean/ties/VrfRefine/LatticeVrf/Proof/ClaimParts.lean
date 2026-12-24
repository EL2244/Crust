import VrfRefine.LatticeVrf.Proof.Function
import Vrf.Lattice.Proof.Claims.Count
/-! # Centres and prefixes -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem fits : Claims.Fits cat1 := ⟨by decide, by decide, by decide⟩
theorem places_eq (n : ℕ) : cat1.places n = 2 * n := by rw [Params.places, show cat1.m = 4 by rfl]; omega
theorem unit_eq {n : ℕ} (h : n ≤ 99) : cat1.unit n = 2 ^ (200 - 2 * n) := by rw [fits.unit h, places_eq]; rfl
theorem centres_eq {b : Bytes} (h : b.length ≤ 99) (i) :
    centres cat1 b i = ((2 * unpack (2 * b.length) b i + 1) * 2 ^ (199 - 2 * b.length) : ℕ) := by
  rw [centres, places_eq, unit_eq h, show 200 - 2 * b.length = 199 - 2 * b.length + 1 by omega, pow_succ,
    Nat.mul_div_cancel _ two_pos]
  congr 1; ring
theorem centre_lt {n a : ℕ} (h : n ≤ 99) (ha : a < 2 ^ (2 * n)) : (2 * a + 1) * 2 ^ (199 - 2 * n) < 2 ^ 200 := by
  rw [show 200 = 2 * n + 1 + (199 - 2 * n) by omega, pow_add, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
@[step] theorem places_spec (n : Usize) (h : n.val ≤ 99) : claim.places n ⦃ r => r.val = 2 * n.val ⦄ := by
  unfold claim.places
  have := scalars_val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, this]; omega
theorem cast32 (x : Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ h
theorem centre_of_spec (b : Slice U8) (h : b.val.length ≤ 99) (i : Usize) (hi : i.val < 4) : claim.centre b i ⦃ r =>
    num r = (2 * unpack (2 * b.val.length) (bytes b.val) i.val + 1) * 2 ^ (199 - 2 * b.val.length) ⦄ := by
  unfold claim.centre claim.centre_loop
  have := value_bits_val
  step as ⟨p, hp⟩
  rw [Slice.len_val, Slice.length] at hp
  have m : (i.val + 1) * p.val ≤ 4 * p.val := Nat.mul_le_mul_right _ hi
  have m' : (i.val + 1) * p.val = p.val * i.val + p.val := by ring
  refine WP.spec_bind (index_loop _ (fun k t => num t = Vrf.Lattice.le (bytes b.val) / 2 ^ ((i.val + 1) * p.val - k) % 2 ^ k)
    (fun t => num t = unpack p.val (bytes b.val) i.val) _ _ _ (by simp) (by simp [num_zero, Nat.mod_one]) ?_ ?_) ?_
  · rintro k it it' t hk e ht
    simp only [claim.centre_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [h1] at h2
    step as ⟨i3, h3⟩
    step as ⟨s, h4⟩
    step as ⟨x, hx⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    have q : 2 ^ k.val ≤ 2 ^ 200 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mod_lt (Vrf.Lattice.le (bytes b.val) / 2 ^ ((i.val + 1) * p.val - k.val)) (show 0 < 2 ^ k.val by positivity)
    rw [show (i.val + 1) * p.val - (k.val + 1) = s.val by omega, pow_succ', Nat.mod_mul, Nat.div_div_eq_div_mul, ← pow_succ,
      show s.val + 1 = (i.val + 1) * p.val - k.val by omega, ← ht]
    rw [← ht] at this
    omega
  · rintro it it' t e ht
    simp only [claim.centre_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, by rw [ht, m', Nat.add_sub_cancel, unpack]⟩
  intro t ht
  have lt := unpack_lt p.val (bytes b.val) i.val
  have q : 2 ^ p.val ≤ 2 ^ 200 := Nat.pow_le_pow_right (by norm_num) (by omega)
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨j, hj⟩
  replace hj : j.val = p.val := by rw [hj, cast32 _ (by omega)]
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  step as ⟨r, hr⟩
  rw [num_one] at hv
  rw [hr, show num v = 2 * unpack p.val (bytes b.val) i.val + 1 by omega, show l.val = 199 - p.val by omega, hp]
  rw [hp] at lt
  exact Nat.mod_eq_of_lt ((centre_lt h lt).trans (by norm_num))
theorem bit_of (x : ℕ) {P k : ℕ} (h : 0 < P) : x / 2 ^ k % 2 = x / 2 ^ (P * (k / P)) % 2 ^ P / 2 ^ (k % P) % 2 := by
  have := Nat.mod_lt k h
  rw [show 2 ^ P = 2 ^ (k % P) * 2 ^ (P - k % P) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.div_div_eq_div_mul, ← pow_add, Nat.div_add_mod]
theorem prefix_bit (w) (hw : ∀ i, value w i < 2 ^ 200) {n k : ℕ} (h0 : 0 < n) (h : n ≤ 99) (hk : k < 8 * n) :
    unpack 1 (prefixClaim cat1 (value w) n) k = num w.val[k / (2 * n)]! / 2 ^ (200 - (2 * n - k % (2 * n))) % 2 := by
  have d : k / (2 * n) < 4 := Nat.div_lt_of_lt_mul (by omega)
  have := Nat.mod_lt k (show 0 < 2 * n by omega)
  have e (i) : (value w i / cat1.unit n).toNat = num w.val[i.val]! / 2 ^ (200 - 2 * n) := by
    rw [value, unit_eq h, ← Int.natCast_div, Int.toNat_natCast]
  rw [unpack, one_mul, pow_one, bit_of _ (show 0 < 2 * n by omega), ← unpack, prefixClaim, places_eq, unpack_pack,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact d), List.getElem_ofFn, e, Nat.div_div_eq_div_mul, ← pow_add,
    show 200 - 2 * n + k % (2 * n) = 200 - (2 * n - k % (2 * n)) by omega]
  · rw [List.length_ofFn, show cat1.m = 4 by rfl]; omega
  · simp only [List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    have := hw i
    rw [e, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 2 * n + (200 - 2 * n) = 200 by omega]
    rw [value] at this; omega
theorem prefix_spec (w) (hw : ∀ i, value w i < 2 ^ 200) (n : Usize) (h0 : 0 < n.val) (h : n.val ≤ 99) :
    claim.prefix w n ⦃ r => bytes r.val = prefixClaim cat1 (value w) n.val ⦄ := by
  unfold claim.prefix claim.prefix_loop
  have := value_bits_val; have := scalars_val; have := usize_big
  step as ⟨p, hp⟩
  step as ⟨m, hm⟩
  replace hm : m.val = 8 * n.val := by rw [hm, hp, scalars_val]; ring
  set c := prefixClaim cat1 (value w) n.val with hc
  refine WP.spec_bind (index_loop _ (fun k (t : alloc.vec.Vec I64) => ints t.val = (List.range k).map fun j => (unpack 1 c j : ℤ))
    (fun t => ints t.val = (List.range (8 * n.val)).map fun j => (unpack 1 c j : ℤ)) _ _ _ (by simp) (by simp [ints]) ?_ ?_) ?_
  · rintro k it it' t hk e ht
    simp only [claim.prefix_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have lt : t.val.length = k.val := by simpa using congrArg List.length ht
    have d : k.val / p.val < 4 := Nat.div_lt_of_lt_mul (by omega)
    have := Nat.mod_lt k.val (show 0 < p.val by omega)
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    replace hj' : j'.val = j.val := by rw [hj', cast32 _ (by omega)]
    step as ⟨s, hs⟩
    step as ⟨l, hl⟩
    step as ⟨u, hu⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ht', ints, List.map_append, ← ints, ht, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hy,
      hcast64 _ (by omega), hx, hc, prefix_bit w hw h0 h (by omega), get_bang hu, hs, hj', hj, hi, hl, hp, value_bits_val, pow_one]
  · rintro it it' t e ht
    simp only [claim.prefix_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, hm ▸ ht⟩
  intro t ht
  have lt : t.val.length = 8 * n.val := by simpa using congrArg List.length ht
  refine WP.spec_mono (pack_spec _ _ _ (by simp) (by simp [lt]) (fun x hx => ?_) (by simp [lt]; omega)) fun r hr => ?_
  · have : x.val ∈ ints t.val := List.mem_map_of_mem (by simpa using hx)
    rw [ht] at this
    obtain ⟨j, -, e⟩ := List.mem_map.1 this
    have := unpack_lt 1 c j
    simp; omega
  · rw [hr, ← pack_unpack (L := 1) (n := 8 * n.val) (b := c) (by rw [hc, fits.length]; ring)]
    refine (List.nil_append _).trans (congrArg _ ?_)
    rw [deref_val, show t.val.map (·.val.toNat) = (ints t.val).map Int.toNat by simp [ints], ht]
    apply List.ext_getElem <;> simp
end VrfRefine.LatticeVrf

import VrfRefine.LatticeVrf.Proof.FanBase
/-! # Fan: shares, bands and rounding -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open expand.fan Aeneas.Std.WP Rust.Scalar
theorem share_spec (c : Poly) (j τ : Usize) (hτ : τ.val ∣ 256) (hj : j.val < τ.val) :
    challenge_share c j τ ⦃ a => poly a = strided τ.val j.val (poly c) ⦄ := by
  unfold challenge_share challenge_share_loop
  obtain ⟨m, hm⟩ := hτ
  have h0 : 0 < τ.val := by omega
  step as ⟨i, hi⟩
  have him : i.val = m := by rw [hi, deg256, hm, Nat.mul_div_cancel_left _ h0]
  refine index_loop _ (fun k (x : Poly) => ∀ u < 256, x.val[u]! = if u % τ.val = 0 ∧ u / τ.val < k then c.val[j.val + u]! else 0#i32)
    _ _ _ _ (by simp) (fun u hu => by rw [get_repeat _ _ hu, if_neg (by simp)]) ?_ ?_
  · intro n it it' s hn e hs
    enter_body challenge_share_loop.body e
    have : (n.val + 1) * τ.val ≤ 256 := by rw [hm, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    rw [add_mul, one_mul] at this
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨x, hx⟩; step as ⟨d, hd⟩; step as ⟨y, hy⟩
    refine ⟨_, rfl, fun u hu => ?_⟩
    rw [hy, aset_get _ _ _ (by simp; omega), hs u hu, hd]
    by_cases h : u = n.val * τ.val
    · rw [if_pos h, if_pos (by rw [h]; simp [h0]), hx, h, ← ha, ← hb, getElem!_pos]
    · rw [if_neg h]
      refine if_congr (and_congr_right fun h1 => ⟨by omega, fun h2 => ?_⟩) rfl rfl
      refine lt_of_le_of_ne (by omega) fun h3 => h ?_
      rw [← h3, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)]
  · intro it it' s e hs
    enter_body challenge_share_loop.body e
    refine ⟨_, rfl, ?_⟩
    ext u
    have h1 : u.val / τ.val < i.val := by rw [him]; exact Nat.div_lt_of_lt_mul (hm ▸ u.isLt)
    simp only [poly, strided, Digest.Poly.of_apply, hs u u.isLt, h1, and_true]
    split_ifs with h
    · have : (u.val / τ.val + 1) * τ.val ≤ 256 := by
        refine le_of_le_of_eq ?_ hm.symm; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      rw [add_mul, one_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)] at this
      exact (at_poly c (by omega)).symm
    · rfl
theorem band_spec (c : Poly) (j τ : Usize) (hτ : τ.val ∣ 256) (hj : j.val < τ.val) :
    guard_band c j τ ⦃ b => b.val = odds (poly c) j.val τ.val ∧ 0 ≤ b.val ∧ b.val ≤ 256 ⦄ := by
  unfold guard_band guard_band_loop
  obtain ⟨m, hm⟩ := hτ
  have h0 : 0 < τ.val := by omega
  step as ⟨i, hi⟩
  have him : i.val = m := by rw [hi, deg256, hm, Nat.mul_div_cancel_left _ h0]
  have hm' : m ≤ 256 := by rw [hm]; exact Nat.le_mul_of_pos_left _ h0
  refine index_loop _ (fun k (x : I32) => x.val = ∑ n ∈ Finset.range k, at' (poly c) (j.val + n * τ.val) % 2 ∧ 0 ≤ x.val ∧ x.val ≤ k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' s hn e ⟨h1, h2, h3⟩
    enter_body guard_band_loop.body e
    have : (n.val + 1) * τ.val ≤ 256 := by rw [hm, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    rw [add_mul, one_mul] at this
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨x, hx⟩; step as ⟨d, hd⟩
    rw [i32_and_low _ _ (k := 1) (by norm_num) (by simp)] at hd
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by omega, by push_cast; omega⟩
    rw [Finset.sum_range_succ, hy, h1, hd, at_poly c (by omega), hx, ← ha, ← hb, getElem!_pos]; rfl
  · rintro it it' s e ⟨h1, h2, h3⟩
    enter_body guard_band_loop.body e
    exact ⟨_, rfl, by rw [h1, odds_eq _ hm hj, him], h2, by omega⟩
theorem round_spec (φ : Res) (hφ : In 0 (qq - 1) φ) (band : I32) (hb : 0 ≤ band.val ∧ band.val ≤ 256) (r) :
    expand.fan.round φ band r ⦃ a r' => poly a = coef (· / 2 ^ 25) (poly φ) ∧ In 0 8388588 a ∧
      (Fine r' ↔ Fine r ∧ ∀ u, Keeps (poly φ u % 2 ^ 25) band.val (2 ^ 25)) ⦄ := by
  unfold expand.fan.round
  have hS : round.SCALE.val = 2 ^ 25 := by simp [round.SCALE]
  have h1 : round_loop0 ⟨0#usize, ring.DEGREE⟩ φ band r ⦃ r' =>
      Fine r' ↔ Fine r ∧ ∀ u < 256, Keeps ((φ.val[u]!).val % 2 ^ 25) band.val (2 ^ 25) ⦄ := by
    unfold round_loop0
    refine index_loop _ (fun k (x : ct.RangeChecks) => Fine x ↔ Fine r ∧ ∀ u < k, Keeps ((φ.val[u]!).val % 2 ^ 25) band.val (2 ^ 25))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro n it it' s hn e hs
      enter_body round_loop0.body e
      rw [deg256] at hn
      step as ⟨x, hx⟩; step as ⟨a, ha⟩
      have ha' : a.val = 2 ^ 25 := by rw [ha, icast_val _ (by rw [hS]; scalar_tac), hS]
      step as ⟨b, hb'⟩; step as ⟨d, hd⟩
      rw [and64_low _ _ (k := 25) (by norm_num) (by rw [hb', ha'])] at hd
      step as ⟨y, hy⟩
      have hy' : y.val = x.val % 2 ^ 25 := by rw [hy, icast_val _ (by rw [hd]; scalar_tac), hd]
      step as ⟨t, ht⟩
      refine ⟨_, rfl, ?_⟩
      rw [ht, hs, forall_lt_succ, hy', hS, hx, getElem!_pos, and_assoc]
    · intro it it' s e hs
      enter_body round_loop0.body e
      exact ⟨_, rfl, by rwa [deg256] at hs⟩
  have h2 : round_loop1 ⟨0#usize, ring.DEGREE⟩ φ (Array.repeat 256#usize 0#i32) ⦃ a => ∀ u < 256, (a.val[u]!).val = (φ.val[u]!).val / 2 ^ 25 ⦄ := by
    unfold round_loop1
    refine spec_mono (fill_loop _ (fun u (x : I32) => x.val = (φ.val[u]!).val / 2 ^ 25) _ _ _ (by simp) (by simp [deg256]) ?_ ?_)
      fun a h u hu => h.1 u (by simp) (by rwa [deg256])
    · intro n it it' s _ hn e _ _
      enter_body round_loop1.body e
      rw [deg256] at hn
      have := hφ n hn
      step as ⟨x, hx⟩
      step with I64.ShiftRight_spec x params.SCALE_BITS (by simp [params.SCALE_BITS]) as ⟨a, ha⟩
      rw [shr_eq, show params.SCALE_BITS.val = 25 by simp [params.SCALE_BITS], hx, ← getElem!_pos] at ha
      step as ⟨y, hy⟩; step as ⟨t, ht⟩
      exact ⟨y, by rw [hy, icast_val _ (by rw [ha]; simp only [qq] at this; scalar_tac), ha], by rw [ht]⟩
    · intro it it' s e
      enter_body round_loop1.body e
      simp
  step with h1 as ⟨r', hr⟩
  step with h2 as ⟨a, ha⟩
  refine ⟨by ext u; exact ha u u.isLt, fun n hn => ?_, hr.trans (and_congr_right' ⟨fun h u => h u u.isLt, fun h u hu => h ⟨u, hu⟩⟩)⟩
  have := hφ n hn
  rw [ha n hn]; simp only [qq] at this; omega
theorem round_all_spec (φ : Slice Res) (hφ : Within 0 (qq - 1) φ.val) (_ : φ.val.length ≤ 72) (band : I32)
    (hb : 0 ≤ band.val ∧ band.val ≤ 256) (r) : round_all φ band r ⦃ v r' => v.val.length = φ.val.length ∧ Within 0 8388588 v.val ∧
      (∀ i < φ.val.length, poly v.val[i]! = coef (· / 2 ^ 25) (poly φ.val[i]!)) ∧
      (Fine r' ↔ Fine r ∧ ∀ i < φ.val.length, ∀ u, Keeps (poly φ.val[i]! u % 2 ^ 25) band.val (2 ^ 25)) ⦄ := by
  unfold round_all round_all_loop
  refine index_loop _ (fun k (x : ct.RangeChecks × alloc.vec.Vec Poly) => x.2.val.length = k ∧
      (∀ i < k, In 0 8388588 x.2.val[i]! ∧ poly x.2.val[i]! = coef (· / 2 ^ 25) (poly φ.val[i]!)) ∧
      (Fine x.1 ↔ Fine r ∧ ∀ i < k, ∀ u, Keeps (poly φ.val[i]! u % 2 ^ 25) band.val (2 ^ 25)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' ⟨s, v⟩ hn e ⟨h1, h2, h3⟩
    enter_body round_all_loop.body e
    dsimp only at h1 h2 h3
    have hn : n.val < φ.val.length := by simpa using hn
    step as ⟨x, hx⟩
    rw [← getElem!_pos] at hx
    step with round_spec x (hx ▸ hφ n hn) band hb s as ⟨a, t, ha, hi, ht⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, h1], fun i hi' => ?_, by rw [ht, h3, forall_lt_succ, hx, and_assoc]⟩
    dsimp only; rw [hw, get_snoc, h1]
    split_ifs with h
    · exact ⟨hi, by rw [ha, hx, h]⟩
    · exact h2 i (by omega)
  · rintro it it' ⟨s, v⟩ e ⟨h1, h2, h3⟩
    enter_body round_all_loop.body e
    have hl : φ.len.val = φ.val.length := by simp
    rw [hl] at h1 h2 h3
    exact ⟨_, rfl, h1, fun i hi => (h2 i (h1 ▸ hi)).1, fun i hi => (h2 i hi).2, h3⟩
end VrfRefine.LatticeVrf

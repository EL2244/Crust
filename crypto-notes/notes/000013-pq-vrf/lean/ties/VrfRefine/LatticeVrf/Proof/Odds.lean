import VrfRefine.LatticeVrf.Proof.Ct
import VrfRefine.LatticeVrf.Proof.U256
import VrfRefine.LatticeVrf.Proof.OddsReal
/-! # The odds of a step -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Odds prove.walk

@[step] theorem fraction_mul (a b : Fraction) :
    Fraction.Insts.CoreOpsArithMulFractionFraction.mul a b ⦃ r => r.val = times a.val b.val ⦄ := by
  unfold Fraction.Insts.CoreOpsArithMulFractionFraction.mul
  step as ⟨u, hu⟩
  have : u.low.val < 2 ^ 128 := u.low.hBounds
  unfold times num at *
  omega
@[step] theorem fraction_add (a b : Fraction) (h : a.val + b.val < 2 ^ 128) :
    Fraction.Insts.CoreOpsArithAddFractionFraction.add a b ⦃ r => r.val = a.val + b.val ⦄ := by
  simp only [Fraction.Insts.CoreOpsArithAddFractionFraction.add, lift, bind_tc_ok, WP.spec_ok, core.num.U128.wrapping_add_val_eq,
    Scalar.size_eq]
  exact Nat.mod_eq_of_lt h
@[step] theorem fraction_sub (a b : Fraction) (h : b.val ≤ a.val) :
    Fraction.Insts.CoreOpsArithSubFractionFraction.sub a b ⦃ r => r.val = a.val - b.val ⦄ := by
  have : a.val < 2 ^ 128 := a.hBounds
  simp only [Fraction.Insts.CoreOpsArithSubFractionFraction.sub, lift, bind_tc_ok, WP.spec_ok, core.num.U128.wrapping_sub_val_eq,
    Scalar.size_eq, show UScalarTy.U128.numBits = 128 from rfl]
  omega
theorem fraction_select {p : Prop} [Decidable p] (c : ct.Choice) (a b : Fraction) (h : Is c p) :
    Fraction.select c a b ⦃ r => r.val = if p then a.val else b.val ⦄ := by
  unfold Fraction.select
  step with select_u128_spec c a b h as ⟨u, hu⟩
  rw [hu]; split_ifs <;> rfl
@[step] theorem is_below_spec (a b : Fraction) : Fraction.is_below a b ⦃ c => Is c (a.val < b.val) ⦄ := by
  unfold Fraction.is_below
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨d, hd⟩
  simp only [lift, bind_tc_ok]
  refine WP.spec_mono (negative_spec _) fun c hc => hc.congr ?_
  have : a.val < 2 ^ 128 := a.hBounds
  have : b.val < 2 ^ 128 := b.hBounds
  have : d.low.val < 2 ^ 128 := d.low.hBounds
  rw [hu, hv, num] at hd
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  by_cases l : a.val < b.val
  · rw [show d.high.val = 2 ^ 128 - 1 by omega]; exact iff_of_true (by decide) l
  · rw [show d.high.val = 0 by omega]; simpa using l
theorem almost_one : Fraction.ALMOST_ONE.val = 2 ^ 128 - 1 := by unfold Fraction.ALMOST_ONE; rfl

@[step] theorem decay_spec (t : I64) : prove.walk.decay t ⦃ r => r.val = decayOf t.val ⦄ := by
  unfold prove.walk.decay decay_loop
  simp only [lift, bind_tc_ok]
  have len : tables.DECAY_FACTORS.to_slice.len.val = 34 := by simp
  refine range_loop _ 34 (fun i p => p.val = Odds.decay (t.val % 2 ^ 64).toNat i) _ _ _ len (by simp) almost_one ?_ ?_
  · intro i it it' p hi e hp
    simp only [decay_loop.body, e, bind_tc_ok, lift]
    step as ⟨w, hw⟩
    step as ⟨c, hc⟩
    step as ⟨f, hf⟩
    step with fraction_select c f _ hc as ⟨s, hs⟩
    step as ⟨q, hq⟩
    refine ⟨_, rfl, ?_⟩
    rw [hq, hs, hp, hw, IScalar.hcast_val_eq, Nat.shiftRight_eq_div_pow, almost_one, hf, Odds.decay, factor]
    simp_lists
    rfl
  · intro it p e hp
    simp only [decay_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hp⟩
@[step] theorem alternating_spec (f z : Fraction) : alternating_sum f z ⦃ r => r.val = (series f.val z.val 24).1 ⦄ := by
  unfold alternating_sum alternating_sum_loop
  step as ⟨zz, hzz⟩
  step as ⟨r, hr⟩
  refine range_loop _ 24 (fun n (x : Fraction × Fraction × Fraction) => (x.1.val, x.2.1.val, x.2.2.val) = series f.val z.val n)
    _ _ _ (by simp [TERMS]) (by simp) (by simp [series, hr]) ?_ ?_
  · rintro n it it' ⟨s, t, r⟩ hi e hp
    have o := (series_order (f := f.val) (z := z.val) f.hBounds z.hBounds n.val).2
    have : f.val < 2 ^ 128 := f.hBounds
    simp only [alternating_sum_loop.body, e, bind_tc_ok, series, ← hp] at o ⊢
    step as ⟨m, hm⟩
    split
    · have c : n.val % 2 = 0 := by scalar_tac
      rw [if_pos c] at o
      step as ⟨s', hs⟩
      step as ⟨t', ht⟩
      step as ⟨r', hr⟩
      exact ⟨_, rfl, by simp only [if_pos c, hs, ht, hr, hzz, and_self]⟩
    · have c : ¬ n.val % 2 = 0 := by scalar_tac
      rw [if_neg c] at o
      step as ⟨s', hs⟩
      step as ⟨t', ht⟩
      step as ⟨r', hr⟩
      exact ⟨_, rfl, by simp only [if_neg c, hs, ht, hr, hzz, and_self]⟩
  · rintro it ⟨s, t, r⟩ e hp
    simp only [alternating_sum_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, congrArg Prod.fst hp⟩

open Classical in
/-- The crate's rule: its 128-bit fractions where the walk can be, and the exact rule elsewhere. -/
def rule : Rule := fun N I u => if Reached N I ∧ u < 2 ^ 128 then
  let u' := times u (totalOf N)
  if u' < awayOf N I then .away else if u' < awayOf N I + backOf N I then .back else .drop
  else exactRule cat1 N I u
theorem rule_precise : Precise cat1 rule := fun N I u => by
  unfold rule
  split_ifs with h
  swap
  · exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  obtain ⟨h, hu⟩ := h
  have r := (E_range (N := N) (by exact_mod_cast h.1)).1
  have d : (0 : ℝ) < 2 ^ 128 * E N := by linarith
  have scale {a x : ℝ} (e : |a - 2 ^ 128 * E N * x| ≤ 7534) : |a / (2 ^ 128 * E N) - x| ≤ 2⁻¹ ^ (8 * cat1.coin - 14) := by
    rw [div_sub' d.ne', abs_div, abs_of_pos d, div_le_iff₀ d, show 8 * cat1.coin - 14 = 114 from rfl, ← mul_assoc,
      show (2⁻¹ : ℝ) ^ 114 * 2 ^ 128 = 16384 by norm_num]
    linarith
  have u1 : (u : ℝ) / 2 ^ 128 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hu.le
  have μ : cat1.μ = 1 + 1 / 128 := by norm_num [Params.μ, cat1]
  obtain ⟨l, t⟩ := (show Under u (u / 2 ^ 128) 0 from by constructor <;> linarith).times (total_near h) (by rw [μ]; linarith)
  refine ⟨times u (totalOf N) / (2 ^ 128 * E N), awayOf N I / (2 ^ 128 * E N), backOf N I / (2 ^ 128 * E N), scale ?_,
    scale ((away_near h).trans (by norm_num)), scale (back_near h), ?_⟩
  · rw [show (256 : ℝ) ^ cat1.coin = 2 ^ 128 by norm_num [cat1], abs_le]
    constructor <;> linarith
  · simp only [Step.of, ← add_div, div_lt_div_iff_of_pos_right d, ← Nat.cast_add, Nat.cast_lt]
theorem odds_spec (I N : I64) (hN : 1948492 ≤ N.val ∧ N.val ≤ 2971980) (hI : |I.val| ≤ 6 * 10 ^ 9) :
    prove.walk.Odds.new I N ⦃ o => o.away.val + o.back.val < 2 ^ 128 ∧ ∀ u < 2 ^ 128, let u' := u * o.total.val / 2 ^ 128
      rule N.val I.val u = if u' < o.away.val then .away else if u' < o.away.val + o.back.val then .back else .drop ⦄ := by
  have h : Reached N.val I.val := ⟨hN, hI⟩
  have hI' := abs_le.1 hI
  unfold prove.walk.Odds.new
  step as ⟨c, hc⟩
  step as ⟨n, hn⟩
  step with select_spec c n I hc as ⟨size, hs⟩
  replace hs : size.val = |I.val| := by rw [hs]; split_ifs <;> [rw [abs_of_neg ‹_›, hn]; rw [abs_of_nonneg (by omega)]]
  have := abs_nonneg I.val
  step as ⟨i1, h1⟩
  step as ⟨c1, hc1⟩
  step as ⟨i2, h2⟩
  step as ⟨c2, hc2⟩
  step with not_spec c2 hc2 as ⟨c3, hc3⟩
  step with and_spec c1 c3 hc1 hc3 as ⟨central, hc4⟩
  replace hc4 : Is central (-N.val ≤ I.val ∧ I.val < N.val) := hc4.congr (by omega)
  step as ⟨z, hz⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨f, hf⟩
  step as ⟨a, ha⟩
  replace ha : a.val = awayOf N.val I.val := by rw [ha, hf, hz, h4, h3, hs]; rfl
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨f', hf'⟩
  step as ⟨b, hb⟩
  step with fraction_sub z a (by rw [ha, hz]; exact away_le h) as ⟨b', hb'⟩
  step with fraction_select central b b' hc4 as ⟨k, hk⟩
  replace hk : k.val = backOf N.val I.val := by rw [hk, hb, hb', ha, hf', hz, h6, h5, hs]; rfl
  simp only [params.MU_BITS]
  step as ⟨i7, h7⟩
  have e : z.val + i7.val = totalOf N.val := by rw [h7, hz, Nat.shiftRight_eq_div_pow]; rfl
  step with fraction_add z i7 (e ▸ total_lt h) as ⟨t, ht⟩
  rw [ha, hk, ht, e]
  exact ⟨room h, fun u hu => if_pos ⟨h, hu⟩⟩
end VrfRefine.LatticeVrf

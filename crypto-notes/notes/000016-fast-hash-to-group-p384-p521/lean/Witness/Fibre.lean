import Witness.Instances
import Witness.Sums

/-! # The inverses at single points and the fourth-root map on small curves -/
namespace HashToGroup.Instances
open Standards Small Pins

/-- One third fails, and the rest is spread evenly; on a smaller set another third is misplaced. -/
theorem biasOn_values : biasOn try₀ {a | a = a} = 1 / 3 ∧ biasOn try₀ {true} = 2 / 3 ∧
    biasOn (fun _ : Unit => some true) {true} = 0 := by
  have h (o) : preimages try₀ o = 1 := by
    rw [preimages, Set.ncard_eq_toFinset_card']; revert o; decide +kernel
  have h' (o) : preimages (fun _ : Unit => some true) o = if o = some true then 1 else 0 := by
    split <;> simp [preimages, *, eq_comm]
  simp only [biasOn, uniform_map, h, h', Fintype.sum_option, Fintype.sum_bool]
  norm_num [Set.ncard_univ, abs_of_neg] <;> decide

theorem success_Q : success (TRY E (1, 6)) = 18 / 23 := by
  rw [success_congr (.refl _) (a := TRY E (1, 6)) (a' := TRY E (1, 6)) fun _ => rfl,
    show Finset.card {c | (TRY E (1, 6) c).isSome} = 36 by decide +kernel]
  norm_num [GF.card]

theorem invert_fibre : biasOn (fun coins => (INVERT E 1 2 (some (1, 6)) coins).map (halves 1)) {h | onPairs E h = Q}
    ≤ 25 / 529 :=
  (Claim.invert_fibre E (by decide) 2 _ Q.2 (by decide +kernel)).trans_eq (by rw [success_Q]; norm_num)

theorem count_v_zero : preimages (fun u => FourthRoot.onPairs E384 (u, 0)) 0 ≤ 352 :=
  have := Claim.admissible.1
  Claim.FourthRoot.count_v_zero E384 (by decide +kernel) 0

theorem fourthRoot_counts : preimages (fun u => FourthRoot.onPairs F (u, 0)) R = 1 ∧ preimages (FourthRoot.onPairs F) R = 26 := by
  simp only [preimages, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, FourthRoot.onPairs, Subtype.ext_iff, point_val]
  decide +kernel

theorem fourthRoot_success : success (FourthRoot.TRY F R.1) = 25 / 62 := by
  rw [success_congr (.refl _) (a := FourthRoot.TRY F R.1) (a' := FourthRoot.TRY F R.1) fun _ => rfl,
    show Finset.card {c | (FourthRoot.TRY F R.1 c).isSome} = 25 by decide +kernel]
  norm_num [GF.card]

theorem fourthRoot_invert_fibre : biasOn (fun coins => (FourthRoot.INVERT F 1 2 R.1 coins).map (halves 1))
    {uv | FourthRoot.onPairs F uv = R} ≤ (1 - 25 / 62) ^ 2 + 352 / 26 := by
  have := Claim.FourthRoot.invert_fibre F rfl (L := 1) (by decide) 2 R
  rwa [fourthRoot_success, fourthRoot_counts.2] at this

/-- The bytes 0xe3 and 0x03 give the same coin. -/
theorem fourthRoot_invertBytes : ∀ s ∈ [0x03, 0xe3, 0x1f], ∀ bit,
    FourthRoot.INVERT_BYTES F 1 1 R.1 (fun _ => (#v[s], bit), .ofNat _ 5, .ofNat _ 2) =
      FourthRoot.INVERT F 1 1 R.1 (fun _ => (if s = 0x1f then 0 else 3, bit), .ofNat _ 5, .ofNat _ 2) := by
  decide +kernel

theorem mean_success : (∑ P : F.Point, success (FourthRoot.TRY F P.1)) / N F = 15 / 41 := by
  rw [Claim.FourthRoot.mean_success F rfl, show N F = 41 by rw [N_eq]; decide +kernel]; norm_num

theorem neg : FourthRoot.onPairs F (-16, CNEG 7 (IS_SQUARE (g F (X0 F + ETA F * 16 ^ 2)))) = -FourthRoot.onPairs F (16, 7) :=
  (Claim.FourthRoot.neg F rfl 16 7 (by decide) (by decide)).1

theorem v_zero : FourthRoot.MAP F (16, 0) = FourthRoot.MAP F (16, 1) := Claim.FourthRoot.v_zero F 16

private theorem sqrt_le {a : ℝ} (b : ℝ) (h : 0 ≤ b ∧ a ≤ b ^ 2 := by norm_num) : √a ≤ b := Real.sqrt_le_iff.2 h

/-- The bound for every p ≡ 3 mod 4 is below 1 at p = 31. -/
theorem anyPrime_31 : bias (FourthRoot.onPairs F) ≤ 13 / 20 := by
  have := Claim.Sums.oddOrder F
  have h := Claim.AnyPrime.bias_onPairs F _
    (Claim.AnyPrime.power (p := 31) rfl _ ⟨by decide, Claim.AnyPrime.exponents.1 rfl⟩)
  rw [Claim.AnyPrime.printed F rfl, show N F = 41 by rw [N_eq]; decide +kernel] at h
  refine h.trans ?_
  norm_num
  have := mul_le_mul (add_le_add_left (sqrt_le (a := 31) 5.57) 2) (sqrt_le (a := 4020) 63.5) (by positivity) (by norm_num)
  have := mul_le_mul (add_le_add_left (sqrt_le (a := 31) 5.57) 1) (sqrt_le (a := 8940) 94.6) (by positivity) (by norm_num)
  linarith

open HashToGroup.Proof.Witness in
/-- And at p = 11 ≡ 3 mod 8. -/
theorem anyPrime_11 : have := oddPrime 11 10 7 (h := ⟨by decide +kernel⟩)
    bias (fun uv => point (equation 11 10).weierstrass
      (FourthRoot.AnyPrime.MAP (equation 11 10).weierstrass (FourthRoot.AnyPrime.POWER 4) uv)) ≤ 9 / 10 := by
  have := oddPrime 11 10 7 (h := ⟨by decide +kernel⟩)
  have := oddOrder_11.1
  have h := Claim.AnyPrime.bias_onPairs (equation 11 10).weierstrass _
    (Claim.AnyPrime.power (p := 11) rfl _ ⟨by decide, Claim.AnyPrime.exponents.2 rfl⟩)
  rw [show N (equation 11 10).weierstrass = 7 from (equation 11 10).card_eq.trans (by decide +kernel)] at h
  refine h.trans ?_
  norm_num
  have := mul_le_mul (add_le_add_left (sqrt_le (a := 11) 3.32) 2) (sqrt_le (a := 180) 13.5) (by positivity) (by norm_num)
  have := mul_le_mul (add_le_add_left (sqrt_le (a := 11) 3.32) 1) (sqrt_le (a := 460) 21.5) (by positivity) (by norm_num)
  linarith

end HashToGroup.Instances

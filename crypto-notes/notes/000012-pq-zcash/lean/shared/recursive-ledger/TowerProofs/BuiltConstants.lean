import TowerProofs.FieldCardinality
import BlakeMatrices.Field
/-! The built constants over Q = GF(2^128): Cantor basis, trace data, symbol basis, bridge from E = GF(2^192). -/
open Finset
namespace TowerProofs
def cbL : List Nat := [0x00000000000000000000000000000001, 0x295ac0b1f4731af9676aac9fa4b20b08, 0xa2134422cd4054c9ff1099c31bbe8f22, 0x7959d70ce1ee694253b85b6402b1e848, 0x08f6b313e935b8e2cabcd8e4694e5644, 0x49c93216352821984d48b16661e860ec, 0x053d8555a9979a1ca13fe8ac5560ce0c, 0x4d52354a3a3d8c865cb10fbabcf00118, 0x2ccae6ed8d6b4cd0e18c55b8e07d3612, 0x210d8fbe72672c66588b6244c5d74470, 0xc211182c85e148b3d047dada84654da4, 0x104d101e47f1f112fed3b473eeb39df8, 0xce955ea0da2a682bbf199eb4f675f2ac, 0xdbacfb2ac336178f19c55b8d6bef4c98, 0x58770bc4e101ab94f5531b28858156d0, 0x497f8adb47e0ae828b97b65b221cc4e4, 0x05aa755df14f64daa10cfc6a1654c578, 0x82db354523f40c7bbae99a4e3fbe0c54, 0xba5ba13dbf25ee6b8e808ec2a80c4662, 0x300b8602354dbc705c2b82c39ef7a93c, 0xc25f5e75edaa4fa9882e2943d5ee4534, 0x39092e35de04cc3295d3204b1d1dd922, 0x8ab363f0b1f0f211cb6e1a7035541fd6, 0xbe1eca746232042ba1318678293664f4, 0xb3b2d35103f1a3ede684ecc9b397a5fe, 0x34b0cc6ccf4ee6206da6f30e41a8edf0, 0xa6af6a59808b2143acd605531d728f16, 0x3555819a552c1192036771e3ca90ca14, 0xeabea114c8ae9a9fc6c1932eeb78b72a, 0x1988519c2a18a57cfc5874dd3b9425ce, 0x60abfabc33f697de70ec558472062c44, 0x0df68fe1cdf73f30a9e47128863ba654]
def rvL : List Nat := [0x053d8555a9979a1ca13fe8ac5560ce0d, 0x0dcb364640a222fe6b8330483c2e9849, 0xafd872648de276379493a98b2790176a, 0xa72ec17764d7ced55e2f716f4ede412f]
def thL : List Nat := [0x01a68209a6823702b0c656708878aff9, 0x39c0d4009b71c73a648a6496826f7119, 0xe28a472eb7dffab1c822a6319b601672, 0xf3b6d1967e5f10707b04384835c5c39b]
def xeL : List Nat := [0xaeb9a0e4f574c30bd8cad3f6d10111f4]
def kcL : List Nat := [0x1, 0x19c9369f278adc02, 0xa181e7d66f5ff794, 0x5db84357ce785d08, 0xb973d466f5c9d0ca, 0x521ac889831a075e]
def duL : List Nat := [0x80025005400000000000000000000001, 0x55433dd5800000000000000000000000, 0xd774014400000000000000000000000, 0x5c1ae7d8000000000000000000000000, 0x95175110800000000000000000000000, 0xd8158610000000000000000000000000, 0xeccb3250000000000000000000000000, 0x44a6af08000000000000000000000000, 0x69bf62dc800000000000000000000000, 0xd82fd48d400000000000000000000000, 0xbc0e7685400000000000000000000000, 0xf055cf88000000000000000000000000, 0x84c91545400000000000000000000000, 0xcc659fc1800000000000000000000000, 0x512f5b41400000000000000000000000, 0xa8d51811c00000000000000000000000, 0x38d5734dc00000000000000000000000, 0xace6fbc1c00000000000000000000000, 0x8067aa55400000000000000000000000, 0x2c8248c00000000000000000000000, 0x8ad9505c00000000000000000000000, 0x4dc77710c00000000000000000000000, 0xd1973258000000000000000000000000, 0x2c762ec0000000000000000000000000, 0xb56c8f9c400000000000000000000000, 0x79d32ec8800000000000000000000000, 0xc99d3188400000000000000000000000, 0x443728d1400000000000000000000000, 0x8e30744400000000000000000000000, 0x71a563c9800000000000000000000000, 0x24fe04c4000000000000000000000000, 0xfc842f4d800000000000000000000000]
def cbQ (i : ℕ) : Q := Q.of (cbL.getD i 0)
def tfQ (i : ℕ) : Q := cbQ (i % 8) * (if i.testBit 3 then cbQ 8 else 1) * if i.testBit 4 then cbQ 16 else 1
def lcQ : LC Q := ⟨om cbQ, fun i => Q.of (rvL.getD i 0), fun i => Q.of (thL.getD i 0)⟩
theorem cantorQ : Cantor cbQ := by unfold Cantor; decide +kernel
theorem mul_k (a b : Q) : a * b = Q.kmul a b := Q.iK_inj ((Q.i_mul a b).trans (Q.iK_mul a b).symm)
def tr8 : ℕ → Q → Q
  | 0, _ => 0
  | n + 1, x => tr8 n (Q.kmul x x) + x
theorem tr8_eq : ∀ n x, tr8 n x = ∑ j ∈ range n, x ^ 2 ^ j
  | 0, _ => rfl
  | n + 1, x => by rw [tr8, ← mul_k, tr8_eq n, sum_range_succ']; simp only [pow_succ' 2, pow_mul, sq, pow_zero, pow_one]
def trc (i k : ℕ) : Prop := ∀ l < 4, tr8 8 (Q.kmul (Q.of (thL.getD i 0)) (Q.kmul (Q.of (rvL.getD k 0)) (Q.of (rvL.getD l 0)))) = if k = i ∧ l = i then 1 else 0
theorem trc0 : trc 0 0 ∧ trc 0 1 ∧ trc 0 2 ∧ trc 0 3 := by unfold trc; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem trc1 : trc 1 0 ∧ trc 1 1 ∧ trc 1 2 ∧ trc 1 3 := by unfold trc; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem trc2 : trc 2 0 ∧ trc 2 1 ∧ trc 2 2 ∧ trc 2 3 := by unfold trc; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem trc3 : trc 3 0 ∧ trc 3 1 ∧ trc 3 2 ∧ trc 3 3 := by unfold trc; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem lcQ_ok : lcQ.OK := lc_ok cantorQ (by decide +kernel) fun i hi k hk => by
  have : trc i k := by
    interval_cases i <;> interval_cases k
    exacts [trc0.1, trc0.2.1, trc0.2.2.1, trc0.2.2.2, trc1.1, trc1.2.1, trc1.2.2.1, trc1.2.2.2, trc2.1, trc2.2.1, trc2.2.2.1, trc2.2.2.2, trc3.1, trc3.2.1, trc3.2.2.1, trc3.2.2.2]
  intro l hl; rw [← tr8_eq, mul_k, mul_k]; exact this l hl
theorem tfQ_indep : Indep tfQ := indep_of_dual (fun i => ⟨⟨fun x => Q.apl (fun b => if (duL.getD i 0).testBit b then 1 else 0) x 128, Q.apl_zero _ _⟩, fun _ _ => Q.apl_add _ _ _ _⟩)
  (by show ∀ i c : Fin 32, Q.apl _ (tfQ c) 128 = _; decide +kernel)
theorem tfQ_fix (c) : tfQ c ^ 2 ^ 32 = tfQ c := by
  have : ∀ i < 32, cbQ i ^ 2 ^ 32 = cbQ i := fun i h => by
    have := om_fix cantorQ (x := 2 ^ i) (Nat.pow_lt_pow_right (by norm_num) h)
    rwa [show om cbQ (2 ^ i) = cbQ i by simp [om, Nat.testBit_two_pow, h]] at this
  unfold tfQ; split_ifs <;> simp only [mul_pow, one_pow, this _ (show c % 8 < 32 by omega), this 8 (by norm_num), this 16 (by norm_num)]
theorem xe_root : Q.of xeL[0] ^ 64 = Q.of xeL[0] ^ 4 + Q.of xeL[0] ^ 3 + Q.of xeL[0] + 1 := by
  have : ∀ x : Q, x ^ 64 = (fun y => y * y)^[6] x ∧ x ^ 4 = x * x * x * x ∧ x ^ 3 = x * x * x := fun x => ⟨by simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id]; ring, by ring, by ring⟩
  simp only [this]; decide +kernel
#print axioms lcQ_ok
#print axioms tfQ_indep
#print axioms xe_root
end TowerProofs

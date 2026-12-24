import SlhCircuit.GatedSteps
namespace SlhRows
open TowerField
def ctlK (a b s : Nat) : K := kmul (BitVec.twoPow 64 (24 - s)) (thN a b) ^^^ BitVec.ofNat 64 s
def ctlB (a b s : Nat) : Bool := (hf (ctlK a b s) 0 &&& 15).toNat == s && (ctlK a b s).getLsbD 24 == decide (a ≤ s) && (ctlK a b s).getLsbD 40 == decide (b ≤ s) && (thN a b &&& capK s != 0#64 || (s ≤ a && s ≤ b))
def ctlR (a : Nat) : Bool := (List.range 16).all fun b => (List.range 15).all fun s => ctlB a b s
theorem ctl0 : ctlR 0 = true := by decide +kernel
theorem ctl1 : ctlR 1 = true := by decide +kernel
theorem ctl2 : ctlR 2 = true := by decide +kernel
theorem ctl3 : ctlR 3 = true := by decide +kernel
theorem ctl4 : ctlR 4 = true := by decide +kernel
theorem ctl5 : ctlR 5 = true := by decide +kernel
theorem ctl6 : ctlR 6 = true := by decide +kernel
theorem ctl7 : ctlR 7 = true := by decide +kernel
theorem ctl8 : ctlR 8 = true := by decide +kernel
theorem ctl9 : ctlR 9 = true := by decide +kernel
theorem ctl10 : ctlR 10 = true := by decide +kernel
theorem ctl11 : ctlR 11 = true := by decide +kernel
theorem ctl12 : ctlR 12 = true := by decide +kernel
theorem ctl13 : ctlR 13 = true := by decide +kernel
theorem ctl14 : ctlR 14 = true := by decide +kernel
theorem ctl15 : ctlR 15 = true := by decide +kernel
theorem ctl_all (a) (h : a < 16) : ctlR a = true := by
  interval_cases a
  exacts [ctl0, ctl1, ctl2, ctl3, ctl4, ctl5, ctl6, ctl7, ctl8, ctl9, ctl10, ctl11, ctl12, ctl13, ctl14, ctl15]
theorem k15 : ∀ k < 8, kmul 32768#64 (BitVec.ofNat 64 k) = BitVec.ofNat 64 (2 ^ 15 * k) := by decide +kernel
end SlhRows

import ShannonKEM.DecryptionFailures.KeyClasses.ProbabilityOfClass
/-! Three nested classes of keys, of which the widest is that of the overlap test, and the
probability that a draw has no position of multiplicity above 5 and yet falls outside each.
`rejection` counts the other draws too. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

def passingKeys : Scheme.OverlapBounds := ⟨424724, 252, 59⟩

theorem passing_class : ClassBound (182272 + 182272) 126 428 passingKeys (1 / 2 ^ 318) := loose (by decide +kernel : Far (182272 + 182272) 126 428 ⟨6252, 0, 252, 59⟩ (2437 / 2048) (4305187980 / 2 ^ 32) (2410 / 2 ^ 330) (3519 / 2 ^ 330)) (by decide +kernel)

def middleKeys : Scheme.OverlapBounds := ⟨423308, 128, 15⟩

theorem middle_class : ClassBound (182272 + 182272) 126 428 middleKeys (2799 / 2 ^ 54) := loose (by decide +kernel : Far (182272 + 182272) 126 428 ⟨4836, 0, 128, 15⟩ (139 / 128) (4299315920 / 2 ^ 32) (3846 / 2 ^ 55) (2799 / 2 ^ 54)) (by decide +kernel)

def innerKeys : Scheme.OverlapBounds := ⟨422872, 94, 7⟩

theorem inner_class : ClassBound (182272 + 182272) 126 428 innerKeys (2516 / 2 ^ 17) := loose (by decide +kernel : Far (182272 + 182272) 126 428 ⟨4400, 0, 94, 7⟩ (2117 / 2048) (4296636645 / 2 ^ 32) (4047 / 2 ^ 18) (2516 / 2 ^ 17)) (by decide +kernel)

theorem rejection : RejectionBound (182272 + 182272) 126 428 passingKeys (1 / 239) := drops passing_class (z := 5 / 4) (y := (17592186094701 / 2 ^ 44)) (x := (4373 / 2 ^ 20)) (by decide +kernel)

end ShannonKEM.Slots.Level5

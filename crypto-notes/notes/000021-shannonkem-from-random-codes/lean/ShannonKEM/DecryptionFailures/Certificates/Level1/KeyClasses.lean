import ShannonKEM.DecryptionFailures.KeyClasses.ProbabilityOfClass
/-! Three nested classes of keys, of which the widest is that of the overlap test, and the
probability that a draw has no position of multiplicity above 5 and yet falls outside each.
`rejection` counts the other draws too. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

def passingKeys : Scheme.OverlapBounds := ⟨151230, 154, 39⟩

theorem passing_class : ClassBound (63744 + 63744) 84 248 passingKeys (1 / 2 ^ 190) := loose (by decide +kernel : Far (63744 + 63744) 84 248 ⟨2910, 0, 154, 39⟩ (2463 / 2048) (4308625197 / 2 ^ 32) (4220 / 2 ^ 203) (6893 / 2 ^ 203)) (by decide +kernel)

def middleKeys : Scheme.OverlapBounds := ⟨150569, 93, 15⟩

theorem middle_class : ClassBound (63744 + 63744) 84 248 middleKeys (3413 / 2 ^ 55) := loose (by decide +kernel : Far (63744 + 63744) 84 248 ⟨2249, 0, 93, 15⟩ (287 / 256) (4302622809 / 2 ^ 32) (5813 / 2 ^ 56) (3413 / 2 ^ 55)) (by decide +kernel)

def innerKeys : Scheme.OverlapBounds := ⟨150282, 65, 7⟩

theorem inner_class : ClassBound (63744 + 63744) 84 248 innerKeys (3562 / 2 ^ 19) := loose (by decide +kernel : Far (63744 + 63744) 84 248 ⟨1962, 0, 65, 7⟩ (2163 / 2048) (4298401511 / 2 ^ 32) (2500 / 2 ^ 19) (3562 / 2 ^ 19)) (by decide +kernel)

theorem rejection : RejectionBound (63744 + 63744) 84 248 passingKeys (1 / 405) := drops passing_class (z := 5 / 4) (y := (17592186129480 / 2 ^ 44)) (x := (5173 / 2 ^ 21)) (by decide +kernel)

end ShannonKEM.Slots.Level1

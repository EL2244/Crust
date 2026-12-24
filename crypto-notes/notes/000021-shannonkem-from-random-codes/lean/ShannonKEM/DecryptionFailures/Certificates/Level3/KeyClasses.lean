import ShannonKEM.DecryptionFailures.KeyClasses.ProbabilityOfClass
/-! Three nested classes of keys, of which the widest is that of the overlap test, and the
probability that a draw has no position of multiplicity above 5 and yet falls outside each.
`rejection` counts the other draws too. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

def passingKeys : Scheme.OverlapBounds := ⟨258866, 211, 49⟩

theorem passing_class : ClassBound (108288 + 108288) 112 332 passingKeys (1 / 2 ^ 253) := loose (by decide +kernel : Far (108288 + 108288) 112 332 ⟨5106, 0, 211, 49⟩ (2413 / 2048) (4308109858 / 2 ^ 32) (4924 / 2 ^ 266) (3380 / 2 ^ 265)) (by decide +kernel)

def middleKeys : Scheme.OverlapBounds := ⟨257745, 116, 15⟩

theorem middle_class : ClassBound (108288 + 108288) 112 332 middleKeys (2548 / 2 ^ 53) := loose (by decide +kernel : Far (108288 + 108288) 112 332 ⟨3985, 0, 116, 15⟩ (279 / 256) (4301186412 / 2 ^ 32) (5249 / 2 ^ 55) (2548 / 2 ^ 53)) (by decide +kernel)

def innerKeys : Scheme.OverlapBounds := ⟨257320, 84, 7⟩

theorem inner_class : ClassBound (108288 + 108288) 112 332 innerKeys (2222 / 2 ^ 16) := loose (by decide +kernel : Far (108288 + 108288) 112 332 ⟨3560, 0, 84, 7⟩ (2117 / 2048) (4297236322 / 2 ^ 32) (7080 / 2 ^ 18) (2222 / 2 ^ 16)) (by decide +kernel)

theorem rejection : RejectionBound (108288 + 108288) 112 332 passingKeys (1 / 170) := drops passing_class (z := 5 / 4) (y := (17592186163218 / 2 ^ 44)) (x := (6139 / 2 ^ 20)) (by decide +kernel)

end ShannonKEM.Slots.Level3

import EKEM.Costs.Sampling
import EKEM.Costs.KeyGeneration
import EKEM.Costs.Encryption

/-! # The parts of the scheme that do not hash, with their costs

A key generation takes at most `220 R³` instructions (`straight_makeKey`) and an encryption `280 R³`
(`straight_makeSpaces`), where `R³` is about 2 ^ 39.6. Sampling and encoding cost much less. -/

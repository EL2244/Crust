import Shared.Algebra.Codes.Defs
import Shared.Algebra.MvPolynomial.Defs

/-! # Reed–Muller codes -/

noncomputable section

/-- The Reed–Muller code of order `d`: the tables of values of the polynomials of total degree at most `d` in the variables `σ`.
Its positions are the points of `F ^ σ`. -/
abbrev LinearCode.reedMuller (σ F : Type*) [Field F] (d : ℕ) : LinearCode F (σ → F) := lowDegree σ F d

import ShallowCiphers.Definitions.BranchingPrograms

/-! # Generators with a public string

The reduction from sums to the hint problem uses pseudorandom formulas only through a generator, and other papers supply
that generator in other ways. -/

namespace ShallowCiphers
open Complexity Cryptography Filter

/-- A strict (l, N, t, B)-structured-seed generator at the level L (Definition 9.10). -/
structure Generator (l N t B L : ℕ) where
  publicLength : ℕ
  /-- A key of l bits and a public string, with any joint distribution. -/
  seed : Law (Str l × Str publicLength)
  output : Fin N → Str l × Str publicLength → F2
  size : ∀ i, HasCirc (output i) t
  /-- Each output depends on at most t public bits. -/
  reads_few : ∀ i, ∃ read : Finset (Fin publicLength), read.card ≤ t ∧ ∀ key, DependsOn (fun χ => output i (key, χ)) read
  program : ∀ i : Fin N, i.val < l ^ 4 → HasProgram (output i) B
  /-- The public string and the outputs look uniform together. -/
  pseudorandom : Pseudorandom (seed.map fun z => (z.2, fun i => output i z)) (2 ^ L) (1 / 2 ^ L)

/-- The hypothesis of Corollary 9.20. For every c there are generators of size 2^(u^o(1)) that give 2^(u^c) bits at the
level u^c. -/
def GeneratorsExist : Prop := ∀ η > (0 : ℝ), ∀ c ≥ 1, ∀ᶠ u : ℕ in atTop, ∃ l t,
  u ^ c ≤ l ∧ l ≤ t ∧ t ≤ expSize η u ∧ Nonempty (Generator l (2 ^ u ^ c) t t (u ^ c))

end ShallowCiphers

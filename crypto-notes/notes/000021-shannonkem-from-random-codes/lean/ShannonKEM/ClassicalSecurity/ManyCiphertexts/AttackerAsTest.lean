import ShannonKEM.ClassicalSecurity.ManyCiphertexts.Sums
import ShannonKEM.Specification.Sampler.FromRanks
/-!
# The attacker as a test

The solver shows the attacker `U` public keys and `S` ciphertexts, and watches for a hit. This file says
what the union bound needs to know about such a test, without any hash function. `ProgrammingTheMatrix`
builds one from an attacker.

Throughout, `Hard W n r t` is the assumption that SD(n, r, t) is hard at the cost `W`.
-/
noncomputable section
namespace ShannonKEM.Basic

/-- `g` is the acceptance probability of a test that a solver can run at the cost `T'`. The solver holds
the bits `x`. It may make the keys `N x` by copying them, and each bit of the ciphertexts `ct x` with
`P.tb + 1` gates. Decoding stays hard for solvers that call the resulting test. -/
def SolverCanRun (Hard : ℕ → ℕ → ℕ → ℕ → Prop) (P : Shape) (U S T' : ℕ)
    (g : (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ) : Prop :=
  ∀ ⦃B : Type⦄ ⦃t W n r : ℕ⦄ (_ : B), Hard W n r t →
    ∀ (N : (B → Bit) → Fin U → KeyMatrix P) (ct : (B → Bit) → Fin S → CiphertextMatrix P),
      (∀ u, HasM (vec id) fun x => N x u) → (∀ s j i, C1 (P.tb + 1) (vec id) fun x => ct x s j i) →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (test : Ω → (B → Bit) → Prop),
        DecodingIsHardGiven test T' W n r t ∧ ∀ x, (Pr fun ω => test ω x) = g (N x) (ct x)

/-- An attacker whose hits a solver can watch, at the cost `T'` for each run. -/
structure HitTest (Hard : ℕ → ℕ → ℕ → ℕ → Prop) (P : Shape) (U S T' : ℕ) where
  /-- The probability that, on the keys `N` and the ciphertexts `ct`, she hits the message `m s` of one of
  the `watched` challenges. -/
  hitChance (m : Fin S → Msg P) (watched : Fin S → Prop) (N : Fin U → KeyMatrix P) (ct : Fin S → CiphertextMatrix P) : ℚ
  nonneg : ∀ m watched N ct, 0 ≤ hitChance m watched N ct
  /-- The union bound, if the parts that are `used` cover the watched challenges. -/
  le_sum : ∀ {I : Type} [Fintype I] m watched (part : I → Fin S → Prop) (used : I → Prop),
    (∀ s, watched s → ∃ i, used i ∧ part i s) →
    ∀ N ct, hitChance m watched N ct ≤ ∑ i, ind (used i) * hitChance m (part i) N ct
  canRun : ∀ m watched, SolverCanRun Hard P U S T' (hitChance m watched)

end ShannonKEM.Basic

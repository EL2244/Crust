import Proof.Program.Prims
/-! # The addition chains of powers.inc and the powers of powers.h have their exponents -/
namespace HashToGroup.Program
open Standards Sp800186

/-- Collects the powers of one element and compares exponents. -/
macro "exponents" : tactic => `(tactic| (
  simp only [*, ← pow_mul, ← pow_add, ← pow_succ]
  repeat' apply And.intro
  all_goals exact congrArg _ (by decide +kernel)))

section
variable {p : ℕ} [NeZero p] [GF.OddPrime p] {L : ℕ} {w : Which} {D : Key → Rel (GF p)} {κ : Cst → GF p}
  (P : Prims L D) (C : Unfolds D κ (Gen.common w))
include P C

theorem chain_mul {a b r} (h : D .fe_chain_mul [a, b] [r]) : r.f = a.f * b.f := by
  prog C h [P]
  exact h2

theorem step2 {a n b r} (h : D .chain2_step [a, n, b] [r]) : r.f = a.f ^ 2 ^ n.n * b.f ∧ r.g = a.g ^ 2 ^ n.n * b.g := by
  prog C h [P]
  simp only [*, and_self]
end

namespace N384
variable {L : ℕ} {w : Which} {D : Key → Rel (GF P384.p)} {κ : Cst → GF P384.p}
  (P : Prims L D) (C : Unfolds D κ (Gen.common w)) (U : Unfolds D κ Gen.own384)

section
include P C U

theorem chain2_top {a r s} (h : D .chain2_top [a] [r, s]) :
    r.f = a.f ^ ((2 ^ 255 - 1) * 2 ^ 33 + 2 ^ 32 - 1) ∧ s.f = a.f ^ (2 ^ 30 - 1) ∧
    r.g = a.g ^ ((2 ^ 255 - 1) * 2 ^ 33 + 2 ^ 32 - 1) ∧ s.g = a.g ^ (2 ^ 30 - 1) := by
  prog U h [step2 P C]
  exponents

theorem chain2_top12 {a r s} (h : D .chain2_top12 [a] [r, s]) :
    r.f = a.f ^ ((P384.p + 1) / 12 / 2 ^ 31) ∧ s.f = a.f ^ ((4 ^ 15 - 1) / 3) ∧
    r.g = a.g ^ ((P384.p + 1) / 12 / 2 ^ 31) ∧ s.g = a.g ^ ((4 ^ 15 - 1) / 3) := by
  prog U h [step2 P C]
  exponents

theorem chain2_p1d4 {a r} (h : D .chain2_p1d4 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 4) ∧ r.g = a.g ^ ((P384.p + 1) / 4) := by
  prog U h [P, step2 P C, chain2_top P C U, chain2_top12 P C U]
  exponents

theorem chain2_m3d4 {a r} (h : D .chain2_m3d4 [a] [r]) : r.f = a.f ^ ((P384.p - 3) / 4) ∧ r.g = a.g ^ ((P384.p - 3) / 4) := by
  prog U h [P, step2 P C, chain2_top P C U, chain2_top12 P C U]
  exponents

theorem chain2_p1d8 {a r} (h : D .chain2_p1d8 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 8) ∧ r.g = a.g ^ ((P384.p + 1) / 8) := by
  prog U h [P, step2 P C, chain2_top P C U, chain2_top12 P C U]
  exponents

theorem chain2_m7d8 {a r} (h : D .chain2_m7d8 [a] [r]) : r.f = a.f ^ ((P384.p - 7) / 8) ∧ r.g = a.g ^ ((P384.p - 7) / 8) := by
  prog U h [P, step2 P C, chain2_top P C U, chain2_top12 P C U]
  exponents

theorem chain2_p1d12 {a r} (h : D .chain2_p1d12 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 12) ∧ r.g = a.g ^ ((P384.p + 1) / 12) := by
  prog U h [P, step2 P C, chain2_top P C U, chain2_top12 P C U]
  exponents

theorem chain2_m11d12 {a r} (h : D .chain2_m11d12 [a] [r]) : r.f = a.f ^ ((P384.p - 11) / 12) ∧ r.g = a.g ^ ((P384.p - 11) / 12) := by
  prog U h [P, step2 P C, chain2_top P C U, chain2_top12 P C U]
  exponents

theorem pow2_p1d4 {a b r s} (h : D .pow2_p1d4 [a, b] [r, s]) : r.f = a.f ^ ((P384.p + 1) / 4) ∧ s.f = b.f ^ ((P384.p + 1) / 4) := by
  prog C h [P, chain2_p1d4 P C U]
  simp only [*, and_self]

theorem pow2_m3d4 {a b r s} (h : D .pow2_m3d4 [a, b] [r, s]) : r.f = a.f ^ ((P384.p - 3) / 4) ∧ s.f = b.f ^ ((P384.p - 3) / 4) := by
  prog C h [P, chain2_m3d4 P C U]
  simp only [*, and_self]

theorem pow2_p1d8 {a b r s} (h : D .pow2_p1d8 [a, b] [r, s]) : r.f = a.f ^ ((P384.p + 1) / 8) ∧ s.f = b.f ^ ((P384.p + 1) / 8) := by
  prog C h [P, chain2_p1d8 P C U]
  simp only [*, and_self]

theorem pow2_m7d8 {a b r s} (h : D .pow2_m7d8 [a, b] [r, s]) : r.f = a.f ^ ((P384.p - 7) / 8) ∧ s.f = b.f ^ ((P384.p - 7) / 8) := by
  prog C h [P, chain2_m7d8 P C U]
  simp only [*, and_self]

theorem pow2_p1d12 {a b r s} (h : D .pow2_p1d12 [a, b] [r, s]) : r.f = a.f ^ ((P384.p + 1) / 12) ∧ s.f = b.f ^ ((P384.p + 1) / 12) := by
  prog U h [P, chain2_p1d12 P C U]
  simp only [*, and_self]

theorem pow2_m11d12 {a b r s} (h : D .pow2_m11d12 [a, b] [r, s]) : r.f = a.f ^ ((P384.p - 11) / 12) ∧ s.f = b.f ^ ((P384.p - 11) / 12) := by
  prog U h [P, chain2_m11d12 P C U]
  simp only [*, and_self]

end

section
variable (V : Unfolds D κ Gen.only384)
include P C V

theorem step {a n b r} (h : D .chain_step [a, n, b] [r]) : r.f = a.f ^ 2 ^ n.n * b.f := by
  prog V h [P, chain_mul P C]
  rw [h4, h3]

theorem chain_top {a r s} (h : D .chain_top [a] [r, s]) :
    r.f = a.f ^ ((2 ^ 255 - 1) * 2 ^ 33 + 2 ^ 32 - 1) ∧ s.f = a.f ^ (2 ^ 30 - 1) := by
  prog V h [step P C V]
  exponents

theorem chain_top12 {a r s} (h : D .chain_top12 [a] [r, s]) :
    r.f = a.f ^ ((P384.p + 1) / 12 / 2 ^ 31) ∧ s.f = a.f ^ ((4 ^ 15 - 1) / 3) := by
  prog V h [step P C V]
  exponents

theorem chain_p1d4 {a r} (h : D .chain_p1d4 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 4) := by
  prog V h [P, step P C V, chain_top P C V, chain_top12 P C V]
  exponents

theorem chain_m3d4 {a r} (h : D .chain_m3d4 [a] [r]) : r.f = a.f ^ ((P384.p - 3) / 4) := by
  prog V h [P, step P C V, chain_top P C V, chain_top12 P C V]
  exponents

theorem chain_p1d8 {a r} (h : D .chain_p1d8 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 8) := by
  prog V h [P, step P C V, chain_top P C V, chain_top12 P C V]
  exponents

theorem chain_m7d8 {a r} (h : D .chain_m7d8 [a] [r]) : r.f = a.f ^ ((P384.p - 7) / 8) := by
  prog V h [P, step P C V, chain_top P C V, chain_top12 P C V]
  exponents

theorem chain_p1d12 {a r} (h : D .chain_p1d12 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 12) := by
  prog V h [P, step P C V, chain_top P C V, chain_top12 P C V]
  exponents

theorem chain_m11d12 {a r} (h : D .chain_m11d12 [a] [r]) : r.f = a.f ^ ((P384.p - 11) / 12) := by
  prog V h [P, step P C V, chain_top P C V, chain_top12 P C V]
  exponents

theorem pow_p1d4 {a r} (h : D .pow_p1d4 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 4) := by
  prog V h [P, chain_p1d4 P C V]
  simp only [*]

theorem pow_m3d4 {a r} (h : D .pow_m3d4 [a] [r]) : r.f = a.f ^ ((P384.p - 3) / 4) := by
  prog V h [P, chain_m3d4 P C V]
  simp only [*]

theorem pow_p1d8 {a r} (h : D .pow_p1d8 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 8) := by
  prog V h [P, chain_p1d8 P C V]
  simp only [*]

theorem pow_m7d8 {a r} (h : D .pow_m7d8 [a] [r]) : r.f = a.f ^ ((P384.p - 7) / 8) := by
  prog V h [P, chain_m7d8 P C V]
  simp only [*]

theorem pow_p1d12 {a r} (h : D .pow_p1d12 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 12) := by
  prog V h [P, chain_p1d12 P C V]
  simp only [*]

theorem pow_m11d12 {a r} (h : D .pow_m11d12 [a] [r]) : r.f = a.f ^ ((P384.p - 11) / 12) := by
  prog V h [P, chain_m11d12 P C V]
  simp only [*]

end

section
variable (V : Unfolds D κ Gen.only384Lanes)
include P C U V

theorem lanes_p1d4 {a r} (h : D .pow_p1d4 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 4) := by
  prog V h [pow2_p1d4 P C U]
  exact h1.1

theorem lanes_m3d4 {a r} (h : D .pow_m3d4 [a] [r]) : r.f = a.f ^ ((P384.p - 3) / 4) := by
  prog V h [pow2_m3d4 P C U]
  exact h1.1

theorem lanes_p1d8 {a r} (h : D .pow_p1d8 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 8) := by
  prog V h [pow2_p1d8 P C U]
  exact h1.1

theorem lanes_m7d8 {a r} (h : D .pow_m7d8 [a] [r]) : r.f = a.f ^ ((P384.p - 7) / 8) := by
  prog V h [pow2_m7d8 P C U]
  exact h1.1

theorem lanes_p1d12 {a r} (h : D .pow_p1d12 [a] [r]) : r.f = a.f ^ ((P384.p + 1) / 12) := by
  prog V h [pow2_p1d12 P C U]
  exact h1.1

theorem lanes_m11d12 {a r} (h : D .pow_m11d12 [a] [r]) : r.f = a.f ^ ((P384.p - 11) / 12) := by
  prog V h [pow2_m11d12 P C U]
  exact h1.1

end

include P C U
theorem chains (V : Unfolds D κ Gen.only384) : Chains D :=
  ⟨pow_p1d4 P C V, pow_m3d4 P C V, pow_p1d8 P C V, pow_m7d8 P C V,
    chain2_p1d4 P C U, chain2_m3d4 P C U, chain2_p1d8 P C U, chain2_m7d8 P C U⟩
theorem chainsLanes (V : Unfolds D κ Gen.only384Lanes) : Chains D :=
  ⟨lanes_p1d4 P C U V, lanes_m3d4 P C U V, lanes_p1d8 P C U V, lanes_m7d8 P C U V,
    chain2_p1d4 P C U, chain2_m3d4 P C U, chain2_p1d8 P C U, chain2_m7d8 P C U⟩
end N384

namespace N521
variable {L : ℕ} {w : Which} {D : Key → Rel (GF P521.p)} {κ : Cst → GF P521.p}
  (P : Prims L D) (C : Unfolds D κ (Gen.common w)) (U : Unfolds D κ Gen.own521)

section
include P C U

theorem chain2_ones512 {a r} (h : D .chain2_ones512 [a] [r]) : r.f = a.f ^ ((2 ^ 512 - 1) / 255) ∧ r.g = a.g ^ ((2 ^ 512 - 1) / 255) := by
  prog U h [P, step2 P C]
  exponents

theorem chain2_p1d4 {a r} (h : D .chain2_p1d4 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 4) ∧ r.g = a.g ^ ((P521.p + 1) / 4) := by
  prog U h [P, step2 P C, chain2_ones512 P C U]
  exponents

theorem chain2_m3d4 {a r} (h : D .chain2_m3d4 [a] [r]) : r.f = a.f ^ ((P521.p - 3) / 4) ∧ r.g = a.g ^ ((P521.p - 3) / 4) := by
  prog U h [P, step2 P C, chain2_ones512 P C U]
  exponents

theorem chain2_p1d8 {a r} (h : D .chain2_p1d8 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 8) ∧ r.g = a.g ^ ((P521.p + 1) / 8) := by
  prog U h [P, step2 P C, chain2_ones512 P C U]
  exponents

theorem chain2_m7d8 {a r} (h : D .chain2_m7d8 [a] [r]) : r.f = a.f ^ ((P521.p - 7) / 8) ∧ r.g = a.g ^ ((P521.p - 7) / 8) := by
  prog U h [P, step2 P C, chain2_ones512 P C U]
  exponents

theorem pow2_p1d4 {a b r s} (h : D .pow2_p1d4 [a, b] [r, s]) : r.f = a.f ^ ((P521.p + 1) / 4) ∧ s.f = b.f ^ ((P521.p + 1) / 4) := by
  prog C h [P, chain2_p1d4 P C U]
  simp only [*, and_self]

theorem pow2_m3d4 {a b r s} (h : D .pow2_m3d4 [a, b] [r, s]) : r.f = a.f ^ ((P521.p - 3) / 4) ∧ s.f = b.f ^ ((P521.p - 3) / 4) := by
  prog C h [P, chain2_m3d4 P C U]
  simp only [*, and_self]

theorem pow2_p1d8 {a b r s} (h : D .pow2_p1d8 [a, b] [r, s]) : r.f = a.f ^ ((P521.p + 1) / 8) ∧ s.f = b.f ^ ((P521.p + 1) / 8) := by
  prog C h [P, chain2_p1d8 P C U]
  simp only [*, and_self]

theorem pow2_m7d8 {a b r s} (h : D .pow2_m7d8 [a, b] [r, s]) : r.f = a.f ^ ((P521.p - 7) / 8) ∧ s.f = b.f ^ ((P521.p - 7) / 8) := by
  prog C h [P, chain2_m7d8 P C U]
  simp only [*, and_self]

end

section
variable (V : Unfolds D κ Gen.only521)
include P C V

theorem step {a n b r} (h : D .chain_step [a, n, b] [r]) : r.f = a.f ^ 2 ^ n.n * b.f := by
  prog V h [P, chain_mul P C]
  rw [h4, h3]

theorem chain_ones512 {a r} (h : D .chain_ones512 [a] [r]) : r.f = a.f ^ ((2 ^ 512 - 1) / 255) := by
  prog V h [P, step P C V]
  exponents

theorem chain_p1d4 {a r} (h : D .chain_p1d4 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 4) := by
  prog V h [P, step P C V, chain_ones512 P C V]
  exponents

theorem chain_m3d4 {a r} (h : D .chain_m3d4 [a] [r]) : r.f = a.f ^ ((P521.p - 3) / 4) := by
  prog V h [P, step P C V, chain_ones512 P C V]
  exponents

theorem chain_p1d8 {a r} (h : D .chain_p1d8 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 8) := by
  prog V h [P, step P C V, chain_ones512 P C V]
  exponents

theorem chain_m7d8 {a r} (h : D .chain_m7d8 [a] [r]) : r.f = a.f ^ ((P521.p - 7) / 8) := by
  prog V h [P, step P C V, chain_ones512 P C V]
  exponents

theorem pow_p1d4 {a r} (h : D .pow_p1d4 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 4) := by
  prog V h [P, chain_p1d4 P C V]
  simp only [*]

theorem pow_m3d4 {a r} (h : D .pow_m3d4 [a] [r]) : r.f = a.f ^ ((P521.p - 3) / 4) := by
  prog V h [P, chain_m3d4 P C V]
  simp only [*]

theorem pow_p1d8 {a r} (h : D .pow_p1d8 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 8) := by
  prog V h [P, chain_p1d8 P C V]
  simp only [*]

theorem pow_m7d8 {a r} (h : D .pow_m7d8 [a] [r]) : r.f = a.f ^ ((P521.p - 7) / 8) := by
  prog V h [P, chain_m7d8 P C V]
  simp only [*]

end

section
variable (V : Unfolds D κ Gen.only521Lanes)
include P C U V

theorem lanes_p1d4 {a r} (h : D .pow_p1d4 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 4) := by
  prog V h [pow2_p1d4 P C U]
  exact h1.1

theorem lanes_m3d4 {a r} (h : D .pow_m3d4 [a] [r]) : r.f = a.f ^ ((P521.p - 3) / 4) := by
  prog V h [pow2_m3d4 P C U]
  exact h1.1

theorem lanes_p1d8 {a r} (h : D .pow_p1d8 [a] [r]) : r.f = a.f ^ ((P521.p + 1) / 8) := by
  prog V h [pow2_p1d8 P C U]
  exact h1.1

theorem lanes_m7d8 {a r} (h : D .pow_m7d8 [a] [r]) : r.f = a.f ^ ((P521.p - 7) / 8) := by
  prog V h [pow2_m7d8 P C U]
  exact h1.1

end

include P C U
theorem chains (V : Unfolds D κ Gen.only521) : Chains D :=
  ⟨pow_p1d4 P C V, pow_m3d4 P C V, pow_p1d8 P C V, pow_m7d8 P C V,
    chain2_p1d4 P C U, chain2_m3d4 P C U, chain2_p1d8 P C U, chain2_m7d8 P C U⟩
theorem chainsLanes (V : Unfolds D κ Gen.only521Lanes) : Chains D :=
  ⟨lanes_p1d4 P C U V, lanes_m3d4 P C U V, lanes_p1d8 P C U V, lanes_m7d8 P C U V,
    chain2_p1d4 P C U, chain2_m3d4 P C U, chain2_p1d8 P C U, chain2_m7d8 P C U⟩
end N521

end HashToGroup.Program

import Vrf.Lattice.Statement.Streams
/-! # The laws of the draws of SPEC.md section 2, step by step -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset
variable {L : ℕ}

/-- The stream with zeros at the positions `p`: all that lies elsewhere. -/
def blank (p : ℕ → Prop) (s : Stream L) : Stream L := fun k => if p k then 0 else s k
/-- Disjoint words are independent and uniform, and independent of all other bytes. -/
def Words : Prop := ∀ (L n : ℕ) (start size : Fin n → ℕ), (∀ i, start i + size i ≤ L) →
  (Pairwise fun i j => start i + size i ≤ start j ∨ start j + size j ≤ start i) →
  let rest : Stream L → Stream L := blank fun k => ∃ i, start i ≤ k ∧ k < start i + size i
  ((unif (Stream L)).map fun s => (fun i => word s (start i) (size i), rest s)) =
    both (each n fun i => anyWord (size i)) ((unif (Stream L)).map rest)
/-- The chance of running out. It is zero for a power of two. -/
def Rare : Prop := (∀ L start M n t, Room L start M n t → runOut L start M n ≤ 2⁻¹ ^ t) ∧
  ∀ L start b n, n ≤ room L start (2 ^ b) → ∀ s : Stream L, ¬ RunsOut s start (2 ^ b) n
/-- Fixed weight always gives a ternary vector of weight `w`. Its law is within n·2^-191 of uniform. -/
def Weight : Prop := ∀ L n w start : ℕ, w ≤ n →
  (∀ s : Stream L, let v := fixedWeight s n w start; v.length = n ∧ v.countP (· ≠ 0) = w ∧ ∀ a ∈ v, a = -1 ∨ a = 0 ∨ a = 1) ∧
  (start + 24 * n ≤ L → Near (L := L) (fun s (i : Fin n) => (fixedWeight s n w start).getD i 0)
    (blank fun k => start ≤ k ∧ k < start + 24 * n) (weighted n w) (n / 2 ^ 191))
/-- Overwriting a prefix by uniform bytes or bits leaves the stream uniform. -/
def Prefix : Prop := ∀ L k : ℕ, filled (fun s (u : Fin k → Fin 256) => overBytes (L := L) s u) = unif _ ∧
  filled (fun s (c : Fin k → Bool) => overBits (L := L) s c) = unif _ ∧
  ∀ P : Params, (32 ≤ P.stream → ∀ (s : P.Stream) (u : Output), output (overBytes s u) = u) ∧
    (P.T ≤ 8 * P.stream → ∀ (s : P.Stream) (c : Fin P.T → Bool) j, challenge (overBits s c) j = (c j).toNat)
end Vrf.Lattice.Streams

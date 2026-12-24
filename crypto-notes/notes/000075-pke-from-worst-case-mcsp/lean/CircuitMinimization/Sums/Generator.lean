import CircuitMinimization.Basic
import Foundations.Program.Nodes

/-! # Generators with a public seed -/

noncomputable section
namespace CircuitMinimization
open Pke

/-- **Definition 11.2.** A key of lam bits and a public seed, with any joint distribution, give 2^L bits that look random given
the seed. Each of these bits reads t bits of the seed and has a circuit of size t. The first lam^4 of them also have branching
programs of that size. -/
structure Generator (lam t L : ℕ) : Type 1 where
  Ω : Coins
  key : Ω → V lam
  /-- For each output, the bits of the seed that it reads. -/
  seed : Ω → Fin (2 ^ L) → V t
  output : Fin (2 ^ L) → V lam × V t → F2
  circuit : ∀ r, HasCirc (output r) t
  program : ∀ r, r.val < lam ^ 4 → HasProg (output r) t
  random : PseudorandomGiven L seed fun ω r => output r (key ω, seed ω r)

end CircuitMinimization

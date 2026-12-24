import NodeHiding.ByteGames
import NodeHiding.OperationsBranch
/-! The terms of the byte-game bound. -/
open Classical
noncomputable section
namespace NodeHiding.World
open Reproofs Law MaskedHiding
open PrunedLedger (Params Scheme Hash)
variable {U Q cap : ℕ} (P : Params) (S : Scheme ℕ) {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (N : ℕ) [NeZero N] (H : Hash ℕ) {ν : Type} [Finite ν]
  (atom : ℕ → ν) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key]
  [Nonempty Key] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]

/-- the chance that 𝒢 (uniform τ, seeded last steps) ends with v -/
def pr0 (hl : Halt U) (s : Bool) (v : Option Bool) : ℝ :=
  ((w.side P S N H atom cap (unif Tau) hl s v).real R w.att).w true

/-- Bounds on the terms, for the worse side.  h₀, h₁: where the premise halts 𝒢 and 𝒢₁.  The distinguishers
run the halted game once and output whether it ends with b. -/
structure Terms (h₀ h₁ : Halt U) (prf col prg stop star : ℝ) : Prop where
  prf : ∀ s b, (w.side P S N H atom cap (unif Tau) (invalid.or h₀) s (some b)).prfs R w.att ≤ prf
  col : ∀ s b, (w.side P S N H atom cap (unif Tau) (invalid.or h₀) s (some b)).col R w.att ≤ col
  prg : ∀ s b, NodeHiding.prg w.Fn (fun τ => (w.side P S N H atom cap (ret τ) (invalid.or h₀) s (some b)).fresh R w.att) ≤ prg
  stop : ∀ s, w.pr0 P S N H atom R invalid s none + ((unif Td).bind w.base).w none ≤ stop
  star : ∀ s, w.pr0 P S N H atom R h₀ s none + w.pr1 P S N H atom cap h₁ s none ≤ star

/-- the hiding premises under the planted string -/
structure Hides (δ₁ δ₂ : ℝ) : Prop where
  two : ∀ td, ∃ L₁ L₂, (w.T (w.Fn td)).Ok L₁ L₂ δ₁ δ₂
  base : ∀ td i, (w.base td).w (some i) ≠ 0 → ∀ st, (w.T (w.Fn td)).Valid st (i st)
end NodeHiding.World

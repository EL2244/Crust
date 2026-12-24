import NodeHiding.ByteGameTerms
/-! The order of premises. -/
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

/-- prf + col + prg of the distinguishers that run the game halted by hl and test for the end v -/
def hops (hl : Halt U) (s : Bool) (v : Option Bool) : ℝ :=
  (w.side P S N H atom cap (unif Tau) hl s v).prfs R w.att + (w.side P S N H atom cap (unif Tau) hl s v).col R w.att
    + NodeHiding.prg w.Fn fun τ => (w.side P S N H atom cap (ret τ) hl s v).fresh R w.att
end NodeHiding.World

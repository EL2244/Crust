import AdviceCollisions.Definitions

/-!
# One run, and `k` runs in a row (Sections 3.3 and 5.2)

Quantum advice cannot be copied, so each run has to give it back. We run the adversary and keep the branch in which it has found
a collision. Then we run it backward and keep the branch in which its workspace is blank again. This file defines the operator
that this applies to the advice, and the amplitude with which `k` such runs return the advice to where it started.
-/

noncomputable section
namespace AdviceCollisions
open Matrix Shared.Quantum
variable {V Block Short : Type} {S T L k : ℕ}

/-! ## Tables with blanks -/

/-- The end of the walk from `v` along a message, unless it meets a blank entry of the table. -/
def walk (table : V × Block → Option V) (v : V) (message : List Block) : Option V := message.foldlM (fun v m => table (v, m)) v

/-- The table shows that two messages of at most `T` blocks collide, and the tags of their blocks show that they are different. -/
structure Shows (T : ℕ) (table : V × Block → Option V) (tag : Block → Bool) (salt : V) (messages : List Block × List Block) :
    Prop where
  first_length : messages.1.length ≤ T
  second_length : messages.2.length ≤ T
  different : messages.1.map tag ≠ messages.2.map tag
  same_end : ∃ v, walk table salt messages.1 = some v ∧ walk table salt messages.2 = some v

/-- The compression function that agrees with the table, and with `filler` where the table is blank. -/
def fill (table : V × Block → Option V) (filler : V × Block → V) (x : V × Block) : V := (table x).getD (filler x)

/-! ## The input -/

/-- The input has `L` positions for each chaining value and short block, and one position for each of `k` salts. -/
abbrev Position (V Short : Type) (L k : ℕ) := ((V × Short) × Fin L) ⊕ Fin k

/-- The table that is written in the input `f`. An entry is the first of its `L` positions that is not blank, and the block `m` uses
the positions of the short block `shorten m`. -/
def tableOf (shorten : Block → Short) (f : Position V Short L k → Option V) (x : V × Block) : Option V :=
  Fin.findSome? fun i => f (.inl ((x.1, shorten x.2), i))

/-! ## Runs -/

namespace Adversary
variable [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] (A : Adversary V Block S T)

open Classical in
/-- Run the adversary, keep the branch in which its messages are accepted, and run it backward. -/
def effect (H : V × Block → V) (salt : V) (accept : List Block × List Block → Prop) : Op (Fin S → Bool) :=
  ((A.algorithm salt).isometry (standardOracle H))ᴴ *
    proj (fun z : A.Output × (A.algorithm salt).Discarded => accept (A.messages z.1)) *
      (A.algorithm salt).isometry (standardOracle H)

/-- The operator `E_a^{H,I}` of the paper. A collision counts only if the table shows it. -/
def run (table : V × Block → Option V) (filler : V × Block → V) (tag : Block → Bool) (salt : V) : Op (Fin S → Bool) :=
  A.effect (fill table filler) salt (Shows T table tag salt)

/-- The product of `k` runs, on the table and the salts that are written in `f`. A run whose salt is blank fails. -/
def runs (shorten : Block → Short) (filler : V × Block → V) (tag : Short → Bool) (f : Position V Short L k → Option V) :
    Op (Fin S → Bool) :=
  (List.ofFn fun i => (f (.inr i)).elim 0 (A.run (tableOf shorten f) filler (tag ∘ shorten))).prod

end Adversary
end AdviceCollisions

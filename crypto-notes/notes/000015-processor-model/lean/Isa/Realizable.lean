import Isa.Abi
import Isa.WellFormed
/-!
# Tests that the premises of a signature or a contract can be met

Nothing here is trusted: `RealizableSound.lean` proves that what passes a test has an environment, addresses
and, for all inputs, a state that meet its premises.
-/
namespace Isa.Witness
open Isa Isa.Core Isa.X86

/-- The program and the signature are of moderate size. -/
def moderate (p : Program) (g : Sig) : Bool :=
  p.code.length < 2^32 && p.data.length < 2^16 && p.data.all (fun d => 2^32 % d.align == 0 && d.size ≤ 2^32) &&
  g.args.length ≤ 6 && g.args.all (·.size ≤ 2^32) && g.stack ≤ 2^32 && (g.mx.getD 0).toNat < 2^16

/-- The residue of base `b`: that of its alignment with the largest modulus; data blocks have none. -/
def residue (nD : Nat) (aligns : List (Nat × Nat × Nat)) (b : Nat) : Nat :=
  if b < nD then 0 else
    (aligns.foldl (fun best a => if a.1 = b ∧ best.1 < a.2.1 then a.2 else best) (0, 0)).2 % 2 ^ 32

def realizableParts (p : Program) (regions : List Region) (aligns : List (Nat × Nat × Nat)) (places : List Place) : Bool :=
  p.code.length < 2 ^ 32 && p.data.length < 2 ^ 30 && p.data.all (fun d => 2 ^ 33 % d.align == 0 && d.size ≤ 2 ^ 32) &&
  regions.all (fun r => r.base < 2 ^ 30 && r.hi ≤ 2 ^ 32) &&
  aligns.all (fun a => a.1 < 2 ^ 30 && 2 ^ 33 % a.2.1 == 0 && residue p.data.length aligns a.1 % a.2.1 == a.2.2) &&
  places.all (fun | .cell b _ => p.data.length ≤ b | .reg _ => true) && distinct (places.map (·.key)) .empty

/-- The program, the regions and their bases are of moderate size, one residue meets all alignments of a base, and the
precondition names no place twice and no cell of a data block. -/
def realizable (p : Program) (c : Contract) : Bool := realizableParts p c.regions c.aligns (c.pre.map (·.1))

end Isa.Witness

import LinkTest.Plans
import LinkTest.PortTest
import LinkTest.BlockTest
import LinkTest.SignerRows
import LinkTest.LinkSteps
/-! The test: passAll, a line a task, and the test closed, which no proof uses. -/
namespace PrimeDesign.CircuitLink
def Line.shape (x : Line) : List Nat := (List.range (10 + 4 * x.w 7)).map x.w
/-- Ids are distinct; id 1 alone has no slot; a slot lists lines of reg, all of the shape of the one that names its start. -/
def closed (reg : List Line) : Bool := let s := fun i => (reg.find? (·.id = i)).map (·.shape)
  (reg.map (·.id)).Nodup ∧ (reg.filter (·.ps.isEmpty)).map (·.id) = [1] ∧
    reg.all (·.ps.all fun p => p.ids.Nodup ∧ .ofNat 64 p.st ∈ p.ids ∧ p.ids.all fun i => (s i).isSome ∧ s i = s (.ofNat 64 p.st))
def thePass (h : File → Hint) (P : Arx) (cv : Nat → W) (S : HashSigner.Par) (M : Bool → Mats) (reg : List Line) : Bool :=
  let t := reg.map fun x => Task.spawn fun _ => passAll (fun _ _ _ => true) (theLoad h) Entry.port (HashSigner.test h) P cv S M [x]
  closed reg && BlockMatrix.test P false (M false) && BlockMatrix.test P true (M true) && t.all (·.get)
end PrimeDesign.CircuitLink

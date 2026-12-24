import LinkStatement.CallFraming
import LinkStatement.BlockMatrices
import LedgerSpec.Statement
import LedgerSpec.TickHistory
/-! Nodes and messages. -/
namespace PrimeDesign.CircuitLink
variable (z : Cf)
/-- Framed calls are distinct messages of one chunk. -/
def Apart : Prop := ∀ u l, frame u = some l → u.1 ∈ tags.tail ∧ l ≠ [] ∧ l.length ≤ 30 ∧ ∀ m, frame (u.1, m) = some l → m = u.2
/-- A table of a file; a word at four listed columns; the signatures that it names. -/
structure Node where (f : File) (y : Tab)
def Node.at (n : Node) (l : List Nat) (i : Nat) : W := w4 (n.y l[4 * i]!) (n.y l[4 * i + 1]!) (n.y l[4 * i + 2]!) (n.y l[4 * i + 3]!)
def Node.sigs (n : Node) : List (Str × W) := n.f.sig.map fun p => (bytes (wAt n.y p.1), swap (wAt n.y p.2))
variable (E : Env) (ns : List Node)
/-- The messages met: framed calls of the log L, or spelled by one table's blocks. -/
def Met (L : List Ev) (t : Nat) (l : List W) : Prop := (∃ u, .call u ∈ L ∧ frame u = some l ∧ t = tags.idxOf u.1) ∨
  ∃ n ∈ ns, 0 < t ∧ t < tags.length ∧ l ≠ [] ∧ l.length ≤ 30 ∧ Spelled z n.y n.f.nb t l
def Clash (L : List Ev) : Prop := ∃ t l, Met z ns L t l ∧ ((md z (z.cv t) l).2 = 0 ∨
  ∃ t' l', Met z ns L t' l' ∧ (t, l) ≠ (t', l') ∧ (md z (z.cv t) l).2 = (md z (z.cv t') l').2)
/-- L' adds only met calls to L. Cross: a call of L that no row frames hits a met one. -/
def Over (L L' : List Ev) : Prop := ∀ e ∈ L', e ∈ L ∨ ∃ u l, e = .call u ∧ frame u = some l ∧ Met z ns L (tags.idxOf u.1) l
def Cross (L : List Ev) : Prop := ∃ u v l, .call u ∈ L ∧ frame u = none ∧ frame v = some l ∧ Met z ns L (tags.idxOf v.1) l ∧ E.H u = E.H v
end PrimeDesign.CircuitLink

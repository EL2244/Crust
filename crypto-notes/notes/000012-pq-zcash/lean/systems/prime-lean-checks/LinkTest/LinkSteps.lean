import LinkStatement.RowsToSafe
import LinkTest.BlockSemantics
/-! Steps of the link. -/
namespace PrimeDesign.CircuitLink
section
variable (z : Cf)
def Node.root (n : Node) : W := n.at n.f.out 0
def Node.kids (n : Node) : List W := (List.range (n.f.kid.length / 4 - 1)).map (n.at n.f.kid)
variable (test : Arx → Bool → Mats → Bool) (load : Cf → File → Option Form) (E : Env) (ns : List Node)
/-- Blocks are taken by their meaning, for any cmp, or by matrices that pass test, for a cmp that some P spells. -/
def Node.Holds (n : Node) : Prop := (Sat z n.y n.f ∨ ∃ P M, z.cmp = P.cmp ∧ test P n.f.add (M n.f.add) ∧ RowsMats M n.y n.f) ∧
  (∃ g ∈ load z n.f, ev n.y g = 1) ∧ ∀ p ∈ n.sigs, ∃ s, E.vf 1 p.1 p.2 s
/-- THE HYPOTHESIS: each node holds, each child's root is 0 or the root of a node further down the list. -/
def Tabled : List Node → Prop | [] => True | n :: l => n.Holds z test load E ∧ (∀ k ∈ n.kids, k = 0 ∨ k ∈ l.map (·.root)) ∧ Tabled l
/-- L: all that validator, devices, names, constants log; the signatures named; the stamps' headers. -/
def Given (P : Cf → Env → List Node → (W → W → Str → Bool) → List Str → Named → Res → List Ev → Prop) : Prop :=
  ∀ z E ns acc bs N r, Frames z E → (world cf (histFile cf) acc bs [] N).run E = some r → Tabled z test load E ns →
  (∀ s ∈ r.owed, ∀ t ∈ mined bs, ∀ q ∈ t.2.stamp, acc s.1 s.2 q.proof → swap (E.H (.hd, [15, s.1, s.2])) ∈ ns.map (·.root)) →
  let L := (world cf (histFile cf) acc bs [] N).log E ++ fixed.log E ++ (ns.flatMap (·.sigs)).map (fun p => .sig 1 p.1 p.2) ++
    r.owed.map fun s => .call (.hd, [15, s.1, s.2])
  Clash z ns L ∨ P z E ns acc bs N r L
/-- Then claims on world's own log apply to D with no pair left (not Unblocked, Keys, Coined, One, which read other logs); r' is r but for got. -/
def Linked : Prop := Apart ∧ Given test load fun z E ns acc bs N r L => Cross z E ns L ∨ Pair E L ∨ ∃ D g, let w := world cf (histFile cf) acc bs D N
  w.run E = some { r with got := g } ∧ Extracted { r with got := g } acc bs ∧ Over z ns L (w.log E) ∧ ¬ Pair E (w.log E)
/-- Every escape is on L or on met messages, none on D; there is no Slip. -/
def Tied : Prop := Given test load fun z E ns _ _ N r L => Cross z E ns L ∨ Pair E L ∨
  ∃ L' B, Over z ns L L' ∧ Funds cf E L' r B ∧ Kept cf E r B ∧ (Forge L r N.safe ∨ Auth cf E L' r N.safe B)
end
variable (z : Cf)
variable (test : Arx → Bool → Mats → Bool) (load : Cf → File → Option Form) (port : Cf → File → K → List Port → Bool) (E : Env)
def Chained : List Entry → Prop
  | [] => True | n :: l => n.Holds z test load E ∧ port z n.f n.id n.ps ∧ (∀ p ∈ n.ps, n.Hands z p → n.hand p ∈ l.map (·.pub)) ∧ Chained l
/-- Two headers clash; or Tabled, a header under a table's public digest names its id, key and root, and a child has its parent's key and a listed id. -/
def Ported : Prop := ∀ z E ns hs, Chained z test load port E ns → (∃ l l', Seen z ns hs l ∧ Seen z ns hs l' ∧ l ≠ l' ∧ (hdr z l).2 = (hdr z l').2) ∨
  Tabled z test load E (ns.map (·.toNode)) ∧ ∀ m ∈ ns, (∀ l, Seen z ns hs l → (hdr z l).2 = wd m.pub 1 → l.getD 0 0 = m.id ∧ wd l 2 = m.key ∧ wd l 6 = m.root) ∧
    ∀ n ∈ ns, ∀ p ∈ n.ps, n.hand p = m.pub → m.key = n.key ∧ m.id ∈ p.ids
def Signs (sg : HashSigner.Par → Cf → File → Bool) : Prop := ∀ P cv M S (n : Node), test P n.f.add (M n.f.add) → sg S ⟨P.cmp, cv⟩ n.f → RowsMats M n.y n.f → HashSigner.Signed P.full S n
def passAll (sg : HashSigner.Par → Cf → File → Bool) (P : Arx) (cv : Nat → W) (S : HashSigner.Par) (M : Bool → Mats) (reg : List Line) : Bool := test P false (M false) && test P true (M true) &&
  reg.all fun x => load ⟨P.cmp, cv⟩ x.f == some [(x.f.one, 1)] && port ⟨P.cmp, cv⟩ x.f x.id x.ps && sg S ⟨P.cmp, cv⟩ x.f
end PrimeDesign.CircuitLink

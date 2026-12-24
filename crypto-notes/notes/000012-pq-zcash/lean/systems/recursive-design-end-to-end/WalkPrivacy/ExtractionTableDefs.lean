import WalkPrivacy.MachineDefs
/-! The extraction condition as a list of tables, Rw table by table, and the fixed program dec. -/
open Classical
noncomputable section
namespace WalkPrivacy
open PrunedLedger (Params Scheme Pair Form WForm Hash Inst Wit SWit)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) (H : Hash ℕ)

/-- the statements V_j (anchor apart) and S_j, and their witnesses -/
abbrev Item := Inst ⊕ ℕ × ℕ × ℕ
abbrev Wt := Wit ⊕ SWit ℕ
def itemV (Y : Form) (j : ℕ) : Item := .inl (Y.inst P 0 j)
def itemS (Y : Form) (j : ℕ) : Item := .inr (Y.eff.a j, j, Y.eff.tx H)
def itemsOf (Y : Form) : List Item := (List.range Y.eff.c).flatMap fun j => [itemV P Y j, itemS H Y j]
def Meets : Item → Wt → Prop
  | .inl x, .inl w => VCell P H x w | .inr x, .inr w => PrunedLedger.Sj P H S x.1 x.2.1 x.2.2 w | _, _ => False

/-- Pb: public words (id, rank, header).  Op: what a header hashes (key, output, claims).  Ev: what places an item
under an output, such as a path.  out, slots, step are read off a table.  Check computes stamp (public words and
opening for the stamp that holds a form) and place. -/
structure TableRule (U : ℕ) (Tau Td Bk Pb Tbl Op Ev Brk : Type) where
  Sat : Tau → Pb → Tbl → Prop
  out : Tbl → Op
  slots : Tbl → List (Pb × Op)
  Opens : Tau → Pb → Op → Prop
  Has : Op → Item → Ev → Prop
  step : Tbl → Item → Ev → ((Pb × Op) × Ev) ⊕ Wt ⊕ Brk ⊕ Td
  clash : Pb → Op → Op → Brk
  IsBreak : Brk → Prop
  stamp : Tau → Pair U → Bk → Form → Pb × Op
  place : Tau → Pair U → Bk → Form → Item → Ev

variable {Tau Td Bk Pb Tbl Op Ev Brk C : Type} (c : TableRule U Tau Td Bk Pb Tbl Op Ev Brk)
namespace TableRule
/-- for each slot of a member a later member that satisfies what is named there -/
def Later (τ : Tau) : List Tbl → Prop
  | [] => True | t :: l => (∀ k ∈ c.slots t, ∃ t' ∈ l, c.Sat τ k.1 t') ∧ Later τ l
/-- the extraction condition succeeds for the stamp of Y -/
def Good (τ : Tau) (m : Pair U) (o : Bk) (Y : Form) (l : List Tbl) : Prop :=
  (∃ t ∈ l, c.Sat τ (c.stamp τ m o Y).1 t) ∧ c.Later τ l
def Ends (Fn : Td → Tau) (τ : Tau) (i : Item) : Wt ⊕ Brk ⊕ Td → Prop
  | .inl w => Meets P S H i w | .inr (.inl b) => c.IsBreak b | .inr (.inr td) => Fn td = τ
/-- Rw, for one table at a time; the last clause ties Check to stamp and place -/
structure Rw (Fn : Td → Tau) (chk : Tau → Pair U → Bk → Prop) : Prop where
  own : ∀ τ p t, c.Sat τ p t → c.Opens τ p (c.out t)
  kids : ∀ τ p t, c.Sat τ p t → ∀ k ∈ c.slots t, c.Opens τ k.1 k.2
  bind : ∀ τ p o o', c.Opens τ p o → c.Opens τ p o' → o = o' ∨ c.IsBreak (c.clash p o o')
  app : ∀ τ p t i e, c.Sat τ p t → c.Has (c.out t) i e →
    (c.step t i e).elim (fun k => k.1 ∈ c.slots t ∧ c.Has k.1.2 i k.2) (c.Ends P S H Fn τ i)
  check : ∀ τ m o Y, chk τ m o → Y ∈ m.chains.flatten.flatten → Y.pairs ≠ [] → let k := c.stamp τ m o Y
    c.Opens τ k.1 k.2 ∧ ∀ i ∈ itemsOf P H Y, c.Has k.2 i (c.place τ m o Y i)
/-- follow an item down the list -/
def down (τ : Tau) (i : Item) : List Tbl → (Pb × Op) × Ev → Wt ⊕ Brk ⊕ Td
  | [], _ => .inl (.inl default)
  | t :: l, k => if ¬ c.Sat τ k.1.1 t then down τ i l k else if c.out t = k.1.2 then (c.step t i k.2).elim (down τ i l) id
      else .inr (.inl (c.clash k.1.1 (c.out t) k.1.2))
/-- the fixed program: the first break or preimage met, else the form with its witnesses -/
def dec (τ : Tau) (m : Pair U) (o : Bk) (l : List Tbl) (Y : Form) : WForm ⊕ Brk ⊕ Td :=
  let r := fun i => c.down τ i l (c.stamp τ m o Y, c.place τ m o Y i)
  ((itemsOf P H Y).findSome? fun i => (r i).getRight?).elim
    (.inl ⟨Y, (List.range Y.eff.c).map fun j => ((r (itemV P Y j)).getLeft?.bind Sum.getLeft?).getD default,
      (List.range Y.eff.c).map fun j => ((r (itemS H Y j)).getLeft?.bind Sum.getRight?).getD default⟩) .inr
/-- an extractor e with this reading of the extraction condition -/
def ext (e : C → (Fin U → ℕ × ℕ) → List (Option ℕ) → List Tbl) : Ext U C Tau Td Bk (List Tbl) Brk :=
  ⟨e, c.Good, c.dec P H, c.IsBreak⟩
end TableRule

/-- A toy cycle.  Id false proves one item or shows td; id true joins two children of either id. -/
inductive Tt (Td : Type) | leaf (i : Item) (w : Wt) | free (td : Td) (o : List Item)
  | join (a : Bool) (o : List Item) (a' : Bool) (o' : List Item)
def Tt.out : Tt Td → List Item | .leaf i _ => [i] | .free _ o => o | .join _ o _ o' => o ++ o'
def allItems (m : Pair U) : List Item := m.chains.flatten.flatten.flatMap (itemsOf P H)
/-- headers are G of the list of items; one stamp a move -/
def toyTableRule {Hd : Type} (G : List Item → Hd) (Fn : Td → Tau) :
    TableRule U Tau Td Bk (Bool × Hd) (Tt Td) (List Item) Unit (List Item × List Item) where
  Sat τ p t := p.2 = G t.out ∧ match t with
    | .leaf i w => p.1 = false ∧ Meets P S H i w | .free td _ => p.1 = false ∧ Fn td = τ | .join .. => p.1 = true
  out := Tt.out
  slots | .join a o a' o' => [((a, G o), o), ((a', G o'), o')] | _ => []
  Opens _ p o := p.2 = G o
  Has o i _ := i ∈ o
  step | .leaf _ w, _, _ => .inr (.inl w) | .free td _, _, _ => .inr (.inr (.inr td))
       | .join a o a' o', i, _ => .inl (if i ∈ o then ((a, G o), o) else ((a', G o'), o'), ())
  clash _ o o' := (o, o')
  IsBreak b := b.1 ≠ b.2 ∧ G b.1 = G b.2
  stamp _ m _ _ := ((true, G (allItems P H m)), allItems P H m)
  place _ _ _ _ _ := ()
end WalkPrivacy

import Validator.ValidatorParts.Sig
namespace ByteValidator
/-- A node's moves: undo k blocks and add l, all or nothing; put branches b, with files f and a stop, for those not announced; start anew. -/
inductive Act | go (k : Nat) (l : List Str) | load (b : List Br) (f : List ByteArray) (stop : Nat) | boot (c : Cfg) (f : List ByteArray)
/-- What the moves mean: net, files (six a branch, last), blocks as V reads them, the most blocks ever held. -/
structure Ghost where
  (c : Cfg) (fl : List ByteArray) (bs : List Str) (top : Nat)
namespace Ghost
variable (y : Ghost) (δ : Nat)
def len : Nat := y.bs.length
/-- The block before the stop is sent without bytes 132-163, read as zeros. -/
def next : Act → Ghost
  | .go k l => let a := y.bs.take (y.bs.length - k)
    let bs := a ++ (l.zipIdx a.length).map fun (b, t) => if t + 1 = y.c.stop then b.take 132 ++ zero 32 ++ b.drop 132 else b
    {y with bs := bs, top := max y.top bs.length}
  | .load b f s => let (u, v) := y.c.brs.partition (·.t0 < y.len + y.c.notice)
    {y with c := {y.c with brs := u ++ b, stop := s}, fl := y.fl.take (y.fl.length - 6 * v.length) ++ f}
  | .boot c f => ⟨c, f, [], 0⟩
def May : Act → Prop
  | .go k _ => k ≤ y.bs.length ∧ y.top + k ≤ y.bs.length + δ
  | .load b _ s => (∀ z ∈ b, y.len + y.c.notice ≤ z.t0) ∧ (s = y.c.stop ∨ y.len + max 1 y.c.notice ≤ min s y.c.stop)
  | _ => True
end Ghost
abbrev Moves := List (Act × Coin)
def ghost (m : Moves) : Ghost := m.foldl (·.next ·.1) ⟨default, [], [], 0⟩
/-- Compiled code. Beside net and files a node holds only these strings. after: its state, if it took all moves. -/
abbrev Node := Nat → Cfg → List ByteArray → Log → List Str → Act × Coin → Option (List Str)
def Node.after (n : Node) (δ : Nat) (g : Log) (m : Moves) : Option (List Str) :=
  m.zipIdx.foldlM (fun s (o, i) => let y := ghost (m.take i); n δ y.c y.fl g s o) []
/-- L times: name a move, hear its coins, keep or drop it, then move blocks. S holds at the end. over: the program on coins ρ. -/
def Life (U : Nat) (S : Moves → Prop) : Nat → Moves → Type
  | 0, m => PLift (S m) × Claims
  | L + 1, m => Σ o : Act, ∀ r : Coin, Pg U (Σ (b : Nat) (l : List (Nat × List Str)), Life U S L (m ++ [(o, r)].take b ++ l.map fun z => (.go z.1 z.2, r)))
def Life.over {U S} : ∀ {L m}, (Fin L → Coin) → Life U S L m → Pg U ({m // S m} × Claims)
  | 0, m, _, x => .out (⟨m, x.1.1⟩, x.2)
  | _ + 1, _, ρ, x => (x.2 (ρ 0)).then fun y => over (ρ ·.succ) y.2.2
end ByteValidator

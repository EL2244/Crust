import Common.Oracle
/-! # The hash calls of ref.py and of the crate, and their texts

H(n, …) is the first n bits of SHAKE256 on the text that Python prints for the tuple of arguments, read as a little-endian
number. The rows of a list are hashed with SHAKE128 as bytes. -/
namespace Vrf.Transparency.Bytes
open Common

def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- A number in decimal. -/
def decimal (n : ℕ) : Bytes := if n = 0 then [48] else (Nat.digits 10 n).reverse.map fun d => .ofNat 256 (48 + d)
def hex (d : ℕ) : Fin 256 := .ofNat 256 (if d < 10 then 48 + d else 87 + d)
/-- A byte inside a bytes object with the quote q. 92 is the backslash. -/
def escape (q b : Fin 256) : Bytes :=
  if b = q ∨ b = 92 then [92, b] else if b = 9 then [92, 116] else if b = 10 then [92, 110] else if b = 13 then [92, 114]
  else if b < 32 ∨ 127 ≤ b then [92, 120, hex (b / 16), hex (b % 16)] else [b]
/-- Double quotes (34) if the bytes hold a single quote (39) and no double one. -/
def quote (x : Bytes) : Fin 256 := if 39 ∈ x ∧ 34 ∉ x then 34 else 39
inductive Name | alpha | beta | directory | K | tree | leaf | label | R | inner | chi
def Name.text : Name → String
  | alpha => "alpha" | beta => "beta" | directory => "directory" | K => "K" | tree => "tree" | leaf => "leaf"
  | label => "label" | R => "R" | inner => "inner" | chi => "chi"
/-- Python values: numbers, names, bytes, tuples and lists. -/
inductive Py | int (n : ℕ) | str (s : Name) | bytes (x : Bytes) | tup (l : List Py) | lst (l : List Py)
mutual
def Py.repr : Py → Bytes
  | .int n => decimal n
  | .str s => 39 :: ascii s.text ++ [39]
  | .bytes x => 98 :: quote x :: x.flatMap (escape (quote x)) ++ [quote x]
  | .tup l => 40 :: Py.commas l ++ (if l.length = 1 then [44, 41] else [41])
  | .lst l => 91 :: Py.commas l ++ [93]
def Py.commas : List Py → Bytes
  | [] => []
  | [a] => a.repr
  | a :: l => a.repr ++ 44 :: 32 :: Py.commas l
end
def ints (l : List ℕ) : List Py := l.map .int
def pair (x : ℕ × ℕ) : Py := .tup [.int x.1, .int x.2]
/-- A field element with one bit in each byte. -/
def spread (x : ℕ) : ℕ := Nat.ofDigits 256 (Nat.digits 2 x)

/-- What the first hash covers before the first message. A public key is a seed and an image. -/
inductive Stmt
  | key (p : ℕ × ℕ) | lookup (p : ℕ × ℕ) (pairs : List (ℕ × ℕ)) | shard (odd even : ℕ × ℕ) (circuit : ℕ) (rows : Bytes)
def Stmt.py : Stmt → Py
  | key p => pair p
  | lookup p l => .tup [pair p, .lst (l.map pair)]
  | shard o e c r => .tup [.lst [pair o, pair e], .int c, .bytes r]
/-- A gate or an input of a circuit. The kinds are 0 for a row bit, 1 for a key bit, 2 for XOR and 3 for AND. -/
structure Node where (kind left right depth : ℕ)
deriving DecidableEq, Inhabited
/-- One point for each use of the hash and each list of arguments. -/
inductive Pt
  | alpha (p : ℕ × ℕ) | beta (p : ℕ × ℕ) | input (x : Bytes) | seed (s : ℕ)
  | tree (σ p s : ℕ) | leaf (σ p s : ℕ) | label (σ e l : ℕ)
  | first (st : Stmt) (σ : ℕ) (layout : List (ℕ × ℕ)) (coms fix garbled : List ℕ)
  | line (h r i : ℕ) | second (h : ℕ) (α β : List ℕ) | inner (h : ℕ) (m : List ℕ) | weight (h i : ℕ)
  | third (h : ℕ) (a : List ℕ) | last (h c : ℕ)
  | circuit (nodes : List Node) (outs : List ℕ) | rows (x : Bytes)
/-- The bytes for SHAKE128, or the tuple for SHAKE256. -/
def Pt.args : Pt → Bytes ⊕ List Py
  | alpha p => .inr [.str .alpha, pair p]
  | beta p => .inr [.str .beta, pair p]
  | input x => .inr [.str .directory, .bytes x]
  | seed s => .inr [.str .K, .int s]
  | tree σ p s => .inr (.str .tree :: ints [σ, p, s])
  | leaf σ p s => .inr (.str .leaf :: ints [σ, p, s])
  | label σ e l => .inr (.str .label :: ints [σ, e, l])
  | first st σ layout coms fix garbled =>
      .inr [.int 1, st.py, .int σ, .lst (layout.map pair), .lst (ints coms), .lst (ints fix), .lst (ints garbled)]
  | line h r i => .inr (.str .R :: ints [h, r, i])
  | second h α β => .inr [.int 2, .int h, .lst (ints (α.map spread)), .lst (ints (β.map spread))]
  | inner h m => .inr [.str .inner, .int h, .tup (ints m)]
  | weight h i => .inr (.str .chi :: ints [h, i])
  | third h a => .inr [.int 3, .int h, .lst (ints (a.map spread))]
  | last h c => .inr (ints [4, h, c])
  | circuit nodes outs => .inr [.lst (nodes.map fun n => .tup (ints [n.kind, n.left, n.right, n.depth])), .lst (ints outs)]
  | rows x => .inl x
/-- The string that reaches SHAKE128 (left) or SHAKE256 (right). -/
def Pt.text (z : Pt) : Bytes ⊕ Bytes := z.args.map id fun l => (Py.tup l).repr
/-- **Distinct uses and arguments give distinct strings.** -/
def Separates : Prop := Function.Injective Pt.text

/-- Programs on these points. An answer is the first cap bits of the stream, as a number. -/
abbrev Ans (cap : ℕ) : Pt → Type := fun _ => Fin (2 ^ cap)
abbrev Run (cap : ℕ) := Prog Pt (Ans cap)
/-- The first n bits. -/
def H {cap : ℕ} (n : ℕ) (z : Pt) : Run cap ℕ := (fun a : Fin (2 ^ cap) => a.val % 2 ^ n) <$> call z
/-- The n bits of x from place a on. -/
def field (x a n : ℕ) : ℕ := x / 2 ^ a % 2 ^ n
/-- Little-endian numbers and their bytes. -/
def number (x : Bytes) : ℕ := Nat.ofDigits 256 (x.map Fin.val)
def le (n k : ℕ) : Bytes := (List.range n).map fun i => .ofNat 256 (k / 256 ^ i)
end Vrf.Transparency.Bytes

import Verifier.BlakeHashPrimitives
import Verifier.BinaryFieldArithmetic
/-! The oracle as a parameter: points, programs, the chain, columns and paths. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4 b3c iv3)
/-- a point (t; cv, 64 bytes) and an answer (64 bytes) -/
structure In where (t : UInt64) (cv l r : D4) deriving DecidableEq
structure Out where (d e : D4) deriving DecidableEq, Inhabited
def tg (lane kind j i u : Nat) : UInt64 :=
  (i % 2 ^ 32 + 2 ^ 32 * (j % 4096 + 4096 * (kind % 16 + 16 * (lane % 16 + 16 * (u % 4 + 16))))).toUInt64
/-- output block t of keyed BLAKE3 on 64 bytes -/
def real (z : In) : Out := let o := b3c z.cv.bytes (z.l.bytes ++ z.r.bytes) z.t 64 27; ⟨.rd o 0, .rd o 32⟩
def iv : D4 := .rd iv3 0
/-- the block of squeezes: word i = IV_(i mod 8) <<< i -/
@[irreducible] def fil (o : Nat) : D4 := .rd ((List.range 8).foldl (fun b i => let x := TerminalVerifier.u32 iv3 (4 * i) <<< (o + i).toUInt64; TerminalVerifier.p32 b (x ||| x >>> 32)) .empty) 0
inductive OP (α : Type) : Type | ret (a : α) | ask (z : In) (k : Out → OP α)
def OP.run {α : Type} (h : In → Out) : OP α → α
  | ret a => a | ask z k => (k (h z)).run h
def OP.bind {α β : Type} (f : α → OP β) : OP α → OP β
  | .ret a => f a | .ask z k => .ask z fun c => (k c).bind f
abbrev Ln := Array UInt64
def d4 (m : Ln) (i : Nat) : D4 := ⟨m[i]!, m[i + 1]!, m[i + 2]!, m[i + 3]!⟩
def pad (m : Ln) (n : Nat) : Ln := .ofFn (n := n) fun i => m.getD i 0
def Out.f (o : Out) (k : Nat) : F := if k = 0 then ⟨o.d.a, o.d.b⟩ else if k = 1 then ⟨o.d.c, o.d.d⟩ else if k = 2 then ⟨o.e.a, o.e.b⟩ else ⟨o.e.c, o.e.d⟩
/-- a round: w lanes, lag, ground bits, squeeze of n elements under kind sk -/
structure Rs where (w : Nat) (g : Nat := 0) (lag : Nat := 0) (sk : Nat := 4) (n : Nat := 0) deriving Inhabited
def Rs.k (r : Rs) : Nat := max 1 ((r.w + 15) / 16) + r.lag
/-- the tags squeezed after a round that ends with step s - 1 -/
def Rs.tag (r : Rs) (lane s j : Nat) : UInt64 := if j < 2 then tg lane 1 (s - 1) 0 (j + 2) else tg lane r.sk ((j - 2) / 3) s ((j - 2) % 3)
def Rs.tags (r : Rs) (lane s : Nat) : List UInt64 := (List.range (2 + 3 * ((r.n + 9) / 10))).map (r.tag lane s)
def low (g : Nat) (x : UInt64) : Bool := x.toNat % 2 ^ g = 0
/-- coin i: (o4, o5), seven more, then the squeeze, ten elements of twelve -/
def cix (i : Nat) : Nat := if i < 8 then i - 1 else 8 + (i - 8) / 10 * 12 + (i - 8) % 10
def coins (r : Rs) (o : Out) (q : List Out) : Array F := let a := q.toArray
  .ofFn (n := 8 + r.n) fun i => if i.1 = 0 then o.f 2 else a[cix i / 4]!.f (cix i % 4)
variable {β : Type} (lane : Nat)
/-- a walk: each call takes the digest of the last as cv; o = the last answer -/
def walk (k : Out → OP β) : List (UInt64 × D4 × D4) → Out → OP β
  | [], o => k o
  | b :: l, o => .ask ⟨b.1, o.d, b.2.1, b.2.2⟩ (walk k l)
def sqz (st : D4) (k : List Out → OP β) : List UInt64 → List Out → OP β
  | [], a => k a.reverse
  | t :: l, a => .ask ⟨t, st, fil 0, fil 8⟩ fun o => sqz st k l (o :: a)
def Rs.blks (r : Rs) (s : Nat) (m : Ln) (nn : Nat) : List (UInt64 × D4 × D4) := let m := pad m (16 * r.k)
  (List.range (2 * r.k)).map fun h => (tg lane 1 (s + h / 2) (if h + 1 = 2 * r.k then nn else 0) (h % 2), d4 m (8 * h), d4 m (8 * h + 4))
/-- rounds (spec, message, nonce) from state st at step s; gives states and coins, none if a nonce fails -/
def chain (k : Option (List (D4 × Array F)) → OP β) : List (Rs × Ln × Nat) → Nat → D4 → List (D4 × Array F) → OP β
  | [], _, _, a => k (some a.reverse)
  | x :: l, s, st, a => walk (fun o => if low x.1.g o.e.c then
      sqz o.d (fun q => chain k l (s + x.1.k) o.d ((o.d, coins x.1 o q) :: a)) (x.1.tags lane (s + x.1.k)) [] else k none) (x.1.blks lane s x.2.1 x.2.2) ⟨st, {}⟩
/-- blocks of a column of w lanes (w = 0 mod 4) after its first four -/
def colB (id x w : Nat) (m : Ln) : List (UInt64 × D4 × D4) := let n := max 1 ((w + 3) / 8); let m := pad m (8 * n + 4)
  (List.range n).map fun h => (tg lane (if h % 2 = 0 ∧ h + 1 = n then 13 else 2) (id + h / 2) x (h % 2), d4 m (8 * h + 4), d4 m (8 * h + 8))
def leaf (k : D4 → OP β) (id x w : Nat) (m : Ln) : OP β := walk (k ·.d) (colB lane id x w m) ⟨d4 (pad m 4) 0, {}⟩
def node (id x h : Nat) (a b : D4) : In := ⟨tg lane 3 (id + h + 1) (x >>> (h + 1)) 0, iv, if x.testBit h then b else a, if x.testBit h then a else b⟩
def climb (k : D4 → OP β) (id x : Nat) : List D4 → Nat → D4 → OP β
  | [], _, a => k a
  | b :: l, h, a => .ask (node lane id x h a b) fun o => climb k id x l (h + 1) o.d
/-- an opening: tree tag, position, lanes, column, path, top -/
structure Opn where (id x w : Nat) (col : Ln) (path : List D4) (top : D4)
def opens (k : Bool → OP β) : List Opn → OP β
  | [] => k true
  | o :: l => leaf lane (climb lane (fun a => if a = o.top then opens k l else k false) o.id o.x o.path 0) o.id o.x o.w o.col
/-- cid's chains (kinds 7, 8, 10, 0) -/
def cch (h : In → Out) (kind n : Nat) (w : Nat → UInt64) (st : D4) : D4 := let d := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : D4)
  ((n + 15) / 16 * 2).fold (fun j _ st => (h ⟨tg lane kind 0 (j / 2) (j % 2), st, d (8 * j), d (8 * j + 4)⟩).d) st
end CommitFirst.ByteVerifier

import NodeStrings.Code.NodeStrings
import Authority.ApprovalTables.Plain
import Validator.ValidatorParts.NodeMoves
/-! The node: it writes strings as V steps, cuts them to undo, drops what no verdict can read, and rebuilds V's state from them. -/
namespace ByteValidator.NodeStrings
variable {X : Type} (M : Mods X) (c : Cfg) (nf : Nets X) (g : Log)
def nums (v : CS) : List Nat := [v.s.pool.toNat, v.n.1, v.n.2.1, v.n.2.2]
def rest (n : Nat) (v : CS) : List Str := let a := v.s.anc.head!
  [ev 6 n (((nums v).map (le 32)).flatten ++ (v.s.fr.flatten ++ v.m.hh)), ev 4 n (a.2 ++ a.1)]
def ripe (t : Nat) (m : Nat × Move) : Nat := if m.2.calls.length = 1 then t + (nf.kit (c.no (c.br t).bd)).rules.r[4]! else 0
/-- The strings of a block that parses as x and takes v to u. -/
def evs (v u : CS) (x : Chain) : List Str := let n := u.s.len
  rest n u ++ ((u.s.files[v.s.files.size]?.toList.map fun F => ev 5 n (F.fw ++ (le 8 F.N ++ F.recs.getLast!))) ++ ((x.moves.flatMap fun m => mvE n (ripe c nf v.s.len m) m).reverse ++
    ((x.mints.map fun m => ev 1 n (le 2 m.i ++ (le 7 m.v ++ m.ow))).reverse ++ ((x.forms.flatMap (·.filed c)).map (ev 0 n)).reverse)))
def step (z : CS × List Str) (b : Str) : Option (CS × List Str) :=
  (z.1.step M c nf g b).map fun u => (u, (Chain.add c ⟨z.1.s.len, [], [], [], []⟩ b).elim [] (evs c nf z.1 u) ++ z.2)
def boot : Option (CS × List Str) := (CS.init c g).map fun v => (v, rest 0 v)
def mintD (e : Str) : Mint := let d := dat e; ⟨born e, val (d.take 2), d.drop 9, val (sub d 2 7)⟩
def fileD (e : Str) (a : Array FS) : Option (Array FS) := let d := dat e; push a (·.add g (d.drop 48) (d.take 40) (val (sub d 40 8)))
/-- V's state after n blocks, from the strings kept and the coins held. -/
def view (n : Nat) (K C : List Str) : Option CS := let d := dat (sel 6 K).head!; let u := (chunks 32 4 d).map val; let N := sel 0 K
  ((files0 c g).bind fun a => (sel 5 K).foldrM (fileD g) a).map fun fs =>
  ⟨⟨n, (sel 1 K).reverse.map mintD, N.foldr (fun e S => S.insert (c.era (born e), some (dat e))) ∅, (N.filter fun e => c.era (born e) = c.era n).map ([dat ·]),
    chunks 64 25 (d.drop 128), (sel 4 K).map fun e => ((dat e).drop 40, (dat e).take 40), fs, pur C, u[0]!⟩,
    ⟨d.drop 1728, u[0]!, mapOf coinD C⟩, u[1]!, u[2]!, u[3]!⟩
def save (δ top n : Nat) (L : List Str) : List Str := le 4 n :: le 4 top :: trim c (top - δ) L
def go (δ k : Nat) (l : List Str) : List Str → Option (List Str)
  | len :: top :: S => do
    test (k ≤ val len ∧ val top + k ≤ val len + δ)
    let n := val len - k; let L := upto n S
    let z ← ((l.zipIdx n).map fun (b, t) => if t + 1 = c.stop then b.take 132 ++ zero 32 ++ b.drop 132 else b).foldlM (step M c nf g) (← view c g n (L.filter (keep c n)) (held L), L)
    return save c δ (max (val top) (n + l.length)) (n + l.length) z.2
  | _ => none
def loads (f : List ByteArray) (r : Coin) : Bool := let f := Raws.of f; (f.check c g).isSome && f.load.ok theM c r
end NodeStrings
open NodeStrings in
def theNode : Node := fun δ c fl g s o => match o.1 with
  | .go k l => go theM c (Raws.of fl).load g δ k l s
  | .load b f p => let t := val (s.headD []); let u := c.brs.partition (·.t0 < t + c.notice)
    if ((∀ z ∈ b, t + c.notice ≤ z.t0) ∧ (p = c.stop ∨ t + max 1 c.notice ≤ min p c.stop)) ∧ loads {c with brs := u.1 ++ b, stop := p} g (fl.take (fl.length - 6 * u.2.length) ++ f) o.2 then some s else none
  | .boot c f => if loads c g f o.2 then (boot c g).map (save c δ 0 0 ·.2) else none
end ByteValidator

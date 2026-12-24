import RecursiveGate.RootCheck
import RecursiveGate.FastCompression
/-! One program read inside another. A source is a list of terms that vanish, such as the text of the verifier that Check runs.
The check finds each of its registers in a program Q, in which the hashes of whole messages are chains of compression calls. Definitions. -/
namespace StepInputs
open CompiledCircuits TowerField Leaf RecursiveGate
def push (R : Array Tm) : Op → Array Tm
  | .app o a => R.push (ap o (a.map (R[·]!)))
  | .out j r => R.push (.out j R[r]!)
/-- the terms of the registers -/
def terms (Q : Array Op) : Array Tm := Q.foldl push #[]
def args : Op → List ℕ | .app _ a => a | .out _ r => [r]
def ordered (Q : Array Op) : Bool := (List.range Q.size).all fun r => (args Q[r]!).all (· < r)
/-- ops that read only their arguments and the compression function -/
def closed : Opc → Bool | .var _ | .bit _ | .ext _ | .dig _ | .bit1 _ => false | _ => true
def hashes : Opc → Bool | .call .. | .node _ | .tri _ => true | _ => false
abbrev Cv := Array (Option (List K))
def known (A : Cv) (r : ℕ) : Option K := (A.getD r none).map (·.getD 0 0)
/-- the registers that are constant once the variables kv are -/
def cpush (kv : ℕ → Option K) (A : Cv) : Op → Cv
  | .app o a => let x := match o with
      | .var i => (kv i).map ([·])
      | _ => if closed o then (a.mapM (known A)).map (sem ⟨0, cF, fun _ _ => []⟩ o) else none
    A.push x
  | .out j r => let x := (A.getD r none).map fun l => [l.getD j 0]; A.push x
/-- a call: counter, length, flags, and the registers of chaining value and block -/
structure Cn where
  t : K
  (n f : ℕ)
  (k p q : D ℕ)
/-- Untrusted. X: more ops, after those of Q; μ: the register of a register of the source; dz: the zero that defines a variable;
hit: the zero of the source behind a zero of Q; find, out: the register of a call, of an output; z: a register that is 0. -/
structure Sim where
  X : Array Op
  (μ dz hit : ℕ → ℕ)
  find : Cn → ℕ
  out : ℕ → ℕ → ℕ
  z : ℕ

variable (Q : Array Op) (A : Cv) (a : Sim)
def eqv (x y : ℕ) : Bool := x = y || ((known A x).isSome && known A x = known A y)
def eqs : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, y :: m => eqv A x y && eqs l m
  | _, _ => false
/-- r is y if b is 1, and else x -/
def chooses (b x y r : ℕ) : Bool := match Q[r]? with
  | some (.app .xor [u, g]) => eqv A u x && match Q[g]? with
    | some (.app .gate [h, c]) => eqv A c b && match Q[h]? with
      | some (.app .xor l) => eqs A l [x, y]
      | _ => false
    | _ => false
  | _ => false
def isCall (c : ℕ) (u : Cn) : Bool := match Q[c]? with
  | some (.app (.call n f _) (t :: l)) => n = u.n && f = u.f && known A t = some u.t && eqs A l (u.k.l ++ u.p.l ++ u.q.l)
  | some (.app (.node f) [t, k0, k1, k2, k3, b, x0, x1, x2, x3, y0, y1, y2, y3]) => u.n = 64 && f = u.f && known A t = some u.t &&
      eqs A [k0, k1, k2, k3] u.k.l && (chooses Q A b x0 y0 u.p.a && chooses Q A b x1 y1 u.p.b && chooses Q A b x2 y2 u.p.c && chooses Q A b x3 y3 u.p.d) &&
      (chooses Q A b y0 x0 u.q.a && chooses Q A b y1 x1 u.q.b && chooses Q A b y2 x2 u.q.c && chooses Q A b y3 x3 u.q.d)
  | _ => false
def isOut (j c r : ℕ) : Bool := match Q[r]? with | some (.out i x) => i = j && x = c | _ => false
def low (u : Cn) : Option (D ℕ) := let c := a.find u; let o := a.out c
  if isCall Q A c u && isOut Q 0 c (o 0) && isOut Q 1 c (o 1) && isOut Q 2 c (o 2) && isOut Q 3 c (o 3) then some ⟨o 0, o 1, o 2, o 3⟩ else none
/-! RecursiveGate.top on registers, for any way lo to name the output of a call -/
section
variable (lo : Cn → Option (D ℕ)) (z : ℕ) (k : D ℕ) (m : List ℕ)
def four (o : ℕ) : D ℕ := ⟨m.getD o z, m.getD (o + 1) z, m.getD (o + 2) z, m.getD (o + 3) z⟩
def bkN (b : ℕ) (v : D ℕ) : Cn := ⟨n64 (b / 16), (lfk b m.length).1, (lfk b m.length).2, v, four z m (8 * b), four z m (8 * b + 4)⟩
def chnN (b : ℕ) : ℕ → Option Cn
  | 0 => some (bkN z m b k)
  | j + 1 => ((chnN b j).bind lo).map (bkN z m (b + (j + 1)))
def trN : ℕ → ℕ → ℕ → Bool → Option Cn
  | 0, b, _, _ => chnN lo z k m (16 * b) (min 15 ((m.length - 1) / 8 - 16 * b))
  | h + 1, b, n, f => if n ≤ 2 ^ h then trN h b n f else
    ((trN h b (2 ^ h) false).bind lo).bind fun p => ((trN h (b + 2 ^ h) (n - 2 ^ h) false).bind lo).map fun q => ⟨0, 64, 20 + 8 * f.toNat, k, p, q⟩
end
/-- c is the last call of the hash that the arguments l name: output block, key, message -/
def isXof (c : ℕ) (l : List ℕ) : Bool := let m := (l.drop 5).take 2048
  match known A (l.getD 0 a.z), trN (low Q A a) a.z (four a.z l 1) m 4 0 ((m.length + 127) / 128) true with
  | some t, some u => isCall Q A c { u with t := t }
  | _, _ => false
/-- outputs that the two programs share -/
def width (c : ℕ) : ℕ := match Q[c]? with | some (.app (.call _ _ false) _) | some (.app (.node _) _) => 4 | _ => 8
def many : Op → Bool
  | .app (.var _) _ | .app (.bit _) _ | .app (.cst _) _ | .out .. => false
  | _ => true

/-- A source: its variable v is the register pre v of Q, or else the variable off + v; real: it calls the compression function of Q. -/
structure Source where
  s : Stm
  off : ℕ
  pre : ℕ → Option ℕ
  real : Bool
variable (c : Source) (p : Prog)
def reads (zs : Array ℕ) (r : ℕ) : Bool := let x := a.μ r; match p.ops[r]! with
  | .app (.var v) _ => (match c.pre v, Q[x]? with
      | some y, _ => x = y
      | none, some (.app (.var u) _) => u = c.off + v && v < 2 ^ 24
      | _, _ => false) || match zs[a.dz r]?.bind (p.ops[·]?) with
        | some (.app .xor [u, t]) => u = r && t < r && x = a.μ t
        | _ => false
  | .app (.bit v) _ => (match Q[x]? with | some (.app (.bit u) _) => u = c.off + v && v < 2 ^ 24 && c.pre v = none | _ => false)
  | .app (.cst k) _ => known A x = some k
  | .app (.ext n) l => n = 20 && isXof Q A a x (l.map a.μ)
  | .app o l => closed o && (c.real || !hashes o) && match Q[x]? with | some (.app o' l') => o' = o && eqs A l' (l.map a.μ) | _ => false
  | .out j u => many p.ops[u]! && j < width Q (a.μ u) && isOut Q j (a.μ u) x
/-- The check. p is the op list of the source, Z are registers of Q that vanish with the source's terms, and ex hold its public terms. -/
def simulates (kv : ℕ → Option K) (Z ex : List ℕ) : Bool := let Q' := Q ++ a.X; let A := Q'.foldl (cpush kv) #[]; let R := terms p.ops; let zs := p.zs.toArray
  same c.s.tm (Stm.tm ⟨p.zs.map (R[·]!), p.pub.map (R[·]!), []⟩) && ordered p.ops && ordered Q' && known A a.z = some 0 &&
  (p.zs ++ p.pub).all (· < p.ops.size) && (List.range p.ops.size).all (reads Q' A a c p zs) && p.pub.map a.μ = ex && (Z ++ ex).all (· < Q.size) &&
  Z.all fun z => known A z = some 0 || (zs[a.hit z]?).map a.μ = some z
end StepInputs

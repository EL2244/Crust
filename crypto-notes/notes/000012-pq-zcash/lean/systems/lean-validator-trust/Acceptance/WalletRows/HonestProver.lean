import Authority.ApprovalTables.Validator
/-! The honest prover of a group: plain formulas, masks and salts zero, nonces in order. Rounds count from 0. -/
namespace ByteValidator
def rtS (pc : Str) (lf : Nat → Str) (d : Nat) : Str := frame 31 (5 * 2 ^ 40) (pc ++ (List.range 64).flatMap (tn 29 lf d))
def msS (i : Nat) (k m : Str) : Str := frame 31 (6 * 2 ^ 40 + (i + 1)) (k ++ m)
def shw (i h : Nat) : Nat := 7 * 2 ^ 40 + (i + 1) * 2 ^ 34 + (h + 1) * 2 ^ 32
/-- Key, ports (1,696 B), pc; columns (salt, symbols); messages 1..6; siblings in the sheaf; nonces. -/
structure GS where
  (key po pc : Str)
  (col m : Nat → Str)
  sib : Nat → Nat → Str
  no : Nat → Nat
namespace GS
variable (b : GS) (x : Stmt)
def cs (p : Nat) : Str := frame 28 0 (b.col p)
def rt : Str := rtS b.pc (H ∘ b.cs) 10
def ms (i : Nat) : Str := msS i x.nx (b.m i)
def c : Nat → Str
  | 0 => frame 30 (2 ^ 32) (b.key ++ (x.nx ++ (b.po ++ H b.rt)))
  | i + 1 => two 30 ((i + 2) * 2 ^ 32) (H (c i)) (H (b.ms x (i + 1)))
/-- The string of height h above c i. -/
def sh (i : Nat) : Nat → Str
  | 0 => b.c x i
  | h + 1 => two 31 (shw i h + if h = 2 then b.no i else 0) (if x.g.testBit h then b.sib i h else H (sh i h)) (if x.g.testBit h then H (sh i h) else b.sib i h)
end GS
/-- The approval: key, messages 1, 2, columns (salt, 177 symbols). -/
structure AS where
  key : Str
  (m col : Nat → Str)
namespace AS
variable (a : AS) (pc : Str) (x : Stmt)
def cs (p : Nat) : Str := frame 28 0 (a.col p)
def rt : Str := rtS pc (H ∘ a.cs) 4
def ms (i : Nat) : Str := msS i x.m (a.m i)
def c : Nat → Str
  | 0 => two 30 (x.g * 2 ^ 36 + 2 ^ 32) (a.key ++ x.m) (H (a.rt pc))
  | i + 1 => two 30 ((i + 2) * 2 ^ 32) (H (c i)) (H (a.ms x (i + 1)))
/-- What a press shows, if it opens the places o. -/
def reply (o : List Nat) : List Str := a.key :: a.m 1 :: a.m 2 :: (List.range 1024).map (H ∘ a.cs) ++ ((List.range 1024).filter (· ∈ o)).map a.col
end AS
/-- The approval's stub, from a reply. -/
def asOf (pc : Str) (x : Stmt) (y : List Str) : Str := let h1 := H (two 30 (x.g * 2 ^ 36 + 2 ^ 32) (y[0]! ++ x.m) (H (rtS pc (fun p => y[3 + p]!) 4)))
  let h2 := H (two 30 (2 * 2 ^ 32) h1 (H (msS 1 x.m y[1]!))); h1.take 60 ++ (h2.take 60 ++ (H (two 30 (3 * 2 ^ 32) h2 (H (msS 2 x.m y[2]!)))).take 60)
namespace SealProver
open ApprovalWords
/-! Polynomials as lists; the remainder by M, monic of degree 640; coordinates on X_g from the values at w(e), e < 2^n. -/
def padd : List F → List F → List F
  | a :: p, b :: q => (a + b) :: padd p q
  | [], q => q
  | p, [] => p
def pmul (p q : List F) : List F := p.foldr (fun a r => padd (q.map (a * ·)) (0 :: r)) []
def psum (f : Nat → List F) : Nat → List F
  | 0 => []
  | n + 1 => padd (psum f n) (f n)
def sL : Nat → List F
  | 0 => [0, 1]
  | n + 1 => let s := sL n; padd (pmul s s) s
def XL (j : Nat) : Nat → List F
  | 0 => [1]
  | n + 1 => if j.testBit n then pmul (XL j n) (sL n) else XL j n
def nvL (n : Nat) (a : Nat → F) : List F := psum (fun i => (XL i 13).map (a i * ·)) n
def red (M : List F) : List F → List F
  | [] => []
  | a :: l => let t := a :: red M l; (padd t (M.map (t.getD 640 0 * ·))).take 640
def pev (p : List F) (y : F) : F := p.foldr (fun a r => a + y * r) 0
def fit (n : Nat) (f : Nat → F) : V := ico (icm n 0) (tab (2 ^ n) f)
/-! bit j b i: coordinate i of component b of row j. -/
variable (T : Tables) (x : Stmt) (bit : Nat → Nat → Nat → Bool) (po : Nat)
def cf16 (j I : Nat) : F := sum 16 fun t => if bit j (16 * (I % 4) + t) (I / 4) then ZE[t]! else 0
def col (p : Nat) : Str := let X := Xt (wt p) 1 13; zero 32 ++ ubs T.ns fun j => sum 6496 fun I => cf16 bit j I * X[I]!
def m1 (M a : V) : Str := let e := red (padd (XL 640 13) (nvL 640 (M[·]!))) (psum (fun j =>
    pmul ((if j < 8 then [1] else nvL 640 fun i => a[i]!.pow (j / 8 + 2)).map (KA[j % 8]! * ·)) (nvL 6496 (cf16 bit j))) T.nw)
  let w := fit 10 fun p => pev e (wt p); wbs 640 (w[·]!)
def vv (a b d : F) : V := let La := lag a 64; let Lb := lag b 32; let Lc := lag d T.m3
  tab 1624 fun i => sum T.nw fun j => let g := T.g[j - 56]!; sum 64 fun c => if bit j c i then La[c]! * (Lb[g % 32]! * Lc[g / 32]!) else 0
def Phi (c : V) (a b d : F) : F := let A := T.aw T.pre ⟨#[], #[], c, #[], #[], a, b, d, 0, 0⟩ x; let v := vv T bit a b d
  let e := tab 1664 fun n => (entIx n).elim 0 (v[·]!)
  sum 1664 (fun n => e[n]! * T.awAt A (T.PAL + (n + 64) % 1664)) + gatesV e (tab 192 fun n => T.awAt A (T.PRC + n)) (tab 112 fun i => T.awAt A (T.PW + i))
/-- The value of the last message at place p: what makes V's test of the column pass. -/
def zv (n : Cn) (y : V) (p : Nat) : F := let X := Xt (wt p) 1 10; let c := T.colW n (T.cx ⟨#[], lagDen 64, lagDen 32, lagDen T.m3, []⟩ n) X
  sy (phiInv (dotAt (symsGo T.ns ((col T bit p).drop 32) #[]) 0 c.W 8 T.ns + c.mb * dot y X 640)).toNat
def msg (n : Cn) : Nat → Str
  | 1 => m1 T bit n.M n.a
  | 2 => let w := fit 9 fun a => sum 32 fun b => sum T.m3 fun d => Phi T x bit n.c (wt a) (wt b) (wt d); wbs 316 (w[·]!)
  | 3 => let w := fit 8 fun b => sum T.m3 fun d => Phi T x bit n.c n.r0 (wt b) (wt d); wbs 156 (w[·]!)
  | 4 => let w := fit 10 fun d => Phi T x bit n.c n.r0 n.r1 (wt d); wbs T.NP3 (w[·]!)
  | 5 => let v := vv T bit n.r0 n.r1 n.r2; wbs (1624 + T.DL) (v.getD · 0)
  | _ => let y := kws (m1 T bit n.M n.a) 640; let w := fit 13 (zv T bit n y); ubs 7008 (w[·]!)
/-- The length of the first i coins; the strings after the coins co. -/
def upto (i : Nat) : Nat := ([20480, 16 * T.nv, 16, 16, 16, 32 + 2 * T.nO + 10240, 160].take i).sum
def gs (co : Str) (no : Nat → Nat) : GS :=
  ⟨zero 32, le 1696 po, le 112 (po / 2 ^ 13568), col T bit, fun i => msg T x bit (T.cn (co.take (upto T i))) i, fun _ _ => zero 64, no⟩
/-- Ground bits, coins that parse, and no root of M at any place. -/
def good (i : Nat) (a : Ans) : Bool := zbits i a && (T.coin i a).isSome &&
  (i != 0 || let n := T.cn (a.out 20480 1); (List.range 65536).all fun p => n.Mx (Xt (wt p) 1 10) != 0)
def top (i : Nat) (y : Str) (n : Nat) : Str := two 31 (shw i 2 + n) (if x.g.testBit 2 then zero 64 else y) (if x.g.testBit 2 then y else zero 64)
def tryQ (i : Nat) (y pre : Str) : Nat → Nat → Q (Option (Nat × Str × Ans))
  | 0, _ => .done none
  | f + 1, n => let s := top x i y n; let d := (H s).take 60
    callQ 4 "q" (pre ++ (d ++ (le 3 0 ++ le 1 (i + 1)))) (some ⟨0, [], s, [], [], none⟩) fun a => if good T i a then .done (some (n, d, a)) else tryQ i y pre f (n + 1)
/-- Coins, stub, link, nonces. -/
def rounds : Nat → Q (Str × Str × Str × (Nat → Nat))
  | 0 => .done ([], [], zero 32, fun _ => 0)
  | i + 1 => (rounds i).bind fun s => (tryQ T x i (H ((gs T x bit po s.1 fun _ => 0).sh x i 2)) (x.ty ++ (x.nx ++ x.nr) ++ (s.2.2.1 ++ qs s.2.1 0 i)) (2 ^ 24) 0).bind
    fun u => .done (u.elim s fun z => (s.1 ++ (T.coin i z.2.2).getD [], s.2.1 ++ z.2.1, lnk z.2.2, fun j => if j = i then z.1 else s.2.2.2 j))
end SealProver
/-- Stub, coins and strings of the group. -/
def grpQ (T : Tables) (x : Stmt) (bit : Nat → Nat → Nat → Bool) (po : Nat) : Q (Str × Str × GS) :=
  (SealProver.rounds T x bit po 7).bind fun s => .done (s.2.1, s.1, SealProver.gs T x bit po s.1 s.2.2.2)
end ByteValidator

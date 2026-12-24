import TowerProofs.ProofCore
import TowerProofs.BatchRelationRows
import CircuitAlgebra.InstructionSet
/-! Verifier programs: one term, three readings (native over an oracle, symbolic against a program given as data, and as an oracle proof). Definitions only. -/
namespace TowerProofs.Rows
open TowerField RowChecker
/-- values a verifier computes with: field elements (native) or linear forms in atoms (symbolic) -/
class Lin (V : Type) where linc : List (T × V) → T → V
export Lin (linc)
def lincT : List (T × T) → T → T
  | [], c => c
  | t :: ts, c => fadd (fmul t.1 t.2) (lincT ts c)
def lincL : List (T × Lc) → T → Lc
  | [], c => [(0, c)]
  | t :: ts, c => scale t.1 t.2 ++ lincL ts c
instance : Lin T := ⟨lincT⟩
instance : Lin Lc := ⟨fun ts c => RowChecker.norm (lincL ts c)⟩
inductive Ins (V : Type)
  | dot (ps : List (V × V)) (c : V)
  | enf (ps : List (V × V)) (c : V)
  | div (a b : V)
  /-- coordinates of u v in the basis 1, z, z2 = z z -/
  | coord (u v z z2 : V)
  /-- bits lo..63 of a word whose lower bits vanish -/
  | bits (a : V) (lo : Nat)
  | hint
  | pub (i : Nat)
  /-- one compression; none = a word read from the proof; gives the block, then the 8 output words -/
  | call (cv : List V) (ctr lf : K) (ins : List (Option V))
  /-- a tree node: the sibling is read from the proof, b places cur -/
  | node (cv : List V) (ctr lf : K) (cur : List V) (b : V)
def Ins.map {V W} (f : V → W) : Ins V → Ins W
  | .dot ps c => .dot (ps.map (Prod.map f f)) (f c)
  | .enf ps c => .enf (ps.map (Prod.map f f)) (f c)
  | .div a b => .div (f a) (f b)
  | .coord u v z z2 => .coord (f u) (f v) (f z) (f z2)
  | .bits a lo => .bits (f a) lo
  | .hint => .hint
  | .pub i => .pub i
  | .call cv t lf ins => .call (cv.map f) t lf (ins.map (Option.map f))
  | .node cv t lf cur b => .node (cv.map f) t lf (cur.map f) (f b)
inductive PG (V : Type)
  | ret (a : List V)
  | op (i : Ins V) (k : List V → PG V)

/-! ### native reading -/
def fillT : List (Option T) → List K → List T
  | [], _ => []
  | some v :: l, p => v :: fillT l p
  | none :: l, p => kT (p.headD 0) :: fillT l p.tail
def mkIn (cv : List K) (t lf : K) (m : List K) : In := ⟨.of (cv.getD · 0) 0, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩, .of (m.getD · 0) 0, .of (m.getD · 0) 4⟩
def D.xor (x y : D) : D := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
/-- feed-forward: the 64-byte output block -/
def out8 (z : In) (y : Out) : List K := (y.lo.xor y.hi).l ++ (y.hi.xor z.cv).l
def c0s (l : List T) : List K := l.map (·.c0)
def coordT (y a b : T) : List T :=
  let d := finv (fadd (fmul (kT a.c1) (kT b.c2)) (fmul (kT a.c2) (kT b.c1)))
  let e1 := fmul (fadd (fmul (kT b.c2) (kT y.c1)) (fmul (kT b.c1) (kT y.c2))) d
  let e2 := fmul (fadd (fmul (kT a.c2) (kT y.c1)) (fmul (kT a.c1) (kT y.c2))) d
  [fadd (kT y.c0) (fadd (fmul e1 (kT a.c0)) (fmul e2 (kT b.c0))), e1, e2]
/-- arithmetic steps: outputs and the rest of the hint tape; none = reject -/
def arith (x : Nat → K) (h : List K) : Ins T → Option (List T × List K)
  | .dot ps c => some ([lincT ps c], h)
  | .enf ps c => if lincT ps c = T.zero then some ([], h) else none
  | .div a b => if b = T.zero then none else some ([fmul a (finv b)], h)
  | .coord u v z z2 => if z.c2 ≠ 0#64 ∧ fmul z z = z2 then some (coordT (fmul u v) z z2, h) else none
  | .bits a lo => if (List.range lo).all fun j => !a.c0.getLsbD j then some ((List.range' lo (64 - lo)).map fun j => kT (bitK (a.c0.getLsbD j)), h) else none
  | .hint => match h with | [] => none | a :: h => some ([kT a], h)
  | .pub i => some ([kT (x i)], h)
  | _ => none
/-- x public words, p the proof, h the deferred values; some = accept, with the exports -/
def nat (x : Nat → K) : PG T → List K → List K → OP In Out (Option (List T))
  | .ret a, p, h => .ret (if p = [] ∧ h = [] then some a else none)
  | .op (.call cv t lf ins) k, p, h => let n := ins.countP (·.isNone); if p.length < n then .ret none else
      let m := fillT ins p; let z := mkIn (c0s cv) t lf (c0s m); .ask z fun y => nat x (k (m ++ (out8 z y).map kT)) (p.drop n) h
  | .op (.node cv t lf cur b) k, p, h => if p.length < 4 then .ret none else
      let z := mkIn (c0s cv) t lf (if b = one then p.take 4 ++ c0s cur else c0s cur ++ p.take 4); .ask z fun y => nat x (k ((out8 z y).map kT)) (p.drop 4) h
  | .op i k, p, h => match arith x h i with | some (o, h) => nat x (k o) p h | none => .ret none

/-! ### symbolic reading. Atoms: 0 = the constant 1; 2 v + 1 = variable v of the program; 2 n + 2 = place number n -/
def Loc.enc (q : Loc) : Nat := 2 * (((q.a * 16 + q.b) * 128 + q.bit) * 8 + q.ty) + 2
def dec (n : Nat) : Loc := let m := n / 2 - 1; ⟨m % 8, m / 8 % 128, m / 16384, m / 1024 % 16⟩
def atom (val : Nat → K) (f : Nat → Nat → Nat → K) (n : Nat) : K := if n = 0 then 1#64 else if n % 2 = 1 then val (n / 2) else rd f (dec n)
def pl (ty a b : Nat) : Lc := var (Loc.enc ⟨ty, 0, a, b⟩)
def isK (l : Lc) : Bool := l.all fun e => e.2.c1 = 0#64 ∧ e.2.c2 = 0#64
def key (l : Lc) : Nat := l.foldl (fun s e => (s * 1000003 + e.1 + e.2.c0.toNat % 999983 + 7 * (e.2.c1.toNat % 999979)) % 2305843009213693951) 0
/-- normal form of a row: operands normalised and ordered, products with a constant moved to the linear part -/
def nrm : List (Lc × Lc) → Lc → Row
  | [], c => ⟨[], RowChecker.norm c⟩
  | p :: ps, c => match RowChecker.norm p.1, RowChecker.norm p.2 with
    | [], _ => nrm ps c
    | _, [] => nrm ps c
    | [(0, k)], b => nrm ps (scale k b ++ c)
    | a, [(0, k)] => nrm ps (scale k a ++ c)
    | a, b => let r := nrm ps c; ⟨(if key a ≤ key b then (a, b) else (b, a)) :: r.ps, r.c⟩
def wire (c : Nat) : List (Option Lc) → Nat → List Row
  | [], _ => []
  | some v :: l, i => eqR v (pl 0 c i) :: wire c l (i + 1)
  | none :: l, i => wire c l (i + 1)
def fillL (c : Nat) : List (Option Lc) → Nat → List Lc
  | [], _ => []
  | some v :: l, i => v :: fillL c l (i + 1)
  | none :: l, i => pl 0 c i :: fillL c l (i + 1)
def outL (c : Nat) : List Lc := [pl 1 c 0, pl 1 c 1, pl 1 c 2, pl 1 c 3, pl 2 c 0, pl 2 c 1, pl 2 c 2, pl 2 c 3]
def hd (l : Lc) : Nat := (l.headD (0, one)).1
/-- l is one place; its bit field is zero or not -/
def isPl (l : Lc) (word : Bool) : Bool := l = var (hd l) && hd l % 2 = 0 && hd l ≠ 0 && ((dec (hd l)).bit = 0) = word
def bitL (a : Lc) (j : Nat) : Lc := var (hd a + 16 * (j + 1))
def ctOk (ct : Array D) (c : Nat) (t lf : K) : Bool := ct[c]? = some ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩
/-- outputs, rows relied on, side condition; e, c = advice -/
def symI (ct : Array D) (e : Nat → Lc) (c : Nat) : Ins Lc → List Lc × List Row × Bool
  | .dot ps k => ([e 0], [⟨ps, e 0 ++ k⟩], true)
  | .enf ps k => ([], [⟨ps, k⟩], true)
  | .div a b => ([e 0], [mulR (e 0) b a], RowChecker.norm a = var 0 || RowChecker.norm (a ++ b) = var 0)
  | .coord u v z z2 => ([e 0, e 1, e 2], [⟨[(u, v), (e 1, z), (e 2, z2)], e 0⟩, mulR z z z2, mulR (z.map fun t => (t.1, kT t.2.c2)) (e 3) (var 0)], isK (e 0) && isK (e 1) && isK (e 2))
  | .bits a lo => ((List.range' lo (64 - lo)).map (bitL a), (List.range lo).map fun j => ⟨[], bitL a j⟩, isPl a true && lo ≤ 64)
  | .hint => ([e 0], [], isK (e 0))
  | .pub i => ([pl 4 i 0], [], true)
  | .call cv t lf ins => (fillL c ins 8 ++ outL c, wire c (cv.map some) 0 ++ wire c ins 8, ctOk ct c t lf && cv.length = 4 && ins.length = 8)
  | .node cv t lf cur b => (outL c, wire c (cv.map some) 0 ++ [0, 1, 2, 3].map fun i => mulR b (pl 0 c (8 + i) ++ pl 0 c (12 + i)) (pl 0 c (8 + i) ++ cur.getD i []),
      ctOk ct c t lf && cv.length = 4 && cur.length = 4 && isPl b false)
/-- the untrusted part of the validator -/
structure Adv (σ : Type) where
  next : σ → Ins Lc → σ × List Lc × Nat
  find : Row → Nat
  /-- bookkeeping only -/
  note : σ → List Nat → σ
section
variable {σ : Type} (ct : Array D) (R : Array Row) (A : Adv σ)
def stepS (s : σ) (i : Ins Lc) : Option (σ × List Lc) :=
  let a := A.next s i; let r := symI ct (a.2.1.getD · []) a.2.2 i; let q := r.2.1.map fun r => let r := nrm r.ps r.c; (r, A.find r)
  if r.2.2 && q.all fun r => R[r.2]? = some r.1 then some (A.note a.1 (q.map (·.2)), r.1) else none
def sym : PG Lc → σ → Option (List Lc × σ)
  | .ret a, s => some (a, s)
  | .op i k, s => match stepS ct R A s i with | some (s, o) => sym (k o) s | none => none
def freeW (f : Nat → K) : List (Option Lc) → Nat → List K
  | [], _ => []
  | some _ :: l, i => freeW f l (i + 1)
  | none :: l, i => f i :: freeW f l (i + 1)
/-- proof and hint words of one step, read off the atoms -/
def rdW (w : Nat → K) (e : Nat → Lc) (c : Nat) : Ins Lc → List K × List K
  | .hint => ([], [(lcv w (e 0)).c0])
  | .call _ _ _ ins => (freeW (fun i => w (Loc.enc ⟨0, 0, c, i⟩)) ins 8, [])
  | .node _ _ _ _ b => ((if lcv w b = one then [8, 9, 10, 11] else [12, 13, 14, 15]).map fun i => w (Loc.enc ⟨0, 0, c, i⟩), [])
  | _ => ([], [])
def tapes (w : Nat → K) : PG Lc → σ → List K × List K
  | .ret _, _ => ([], [])
  | .op i k, s => match stepS ct R A s i with
    | some (s', o) => let a := A.next s i; let r := rdW w (a.2.1.getD · []) a.2.2 i; let t := tapes w (k o) s'; (r.1 ++ t.1, r.2 ++ t.2)
    | none => ([], [])
end
/-! ### the rows of a program, over atoms -/
def gx (X : Array Lc) (v : Nat) : Lc := X.getD v (var (2 * v + 1))
def expand (P : Prog) : Array Lc :=
  P.ops.foldl (fun X op => match op with
    | .lin x c ts => X.setIfInBounds x (linc (ts.map fun t => (kT t.2, gx X t.1)) (kT c))
    | _ => X) (P.loc.foldl (fun X e => X.setIfInBounds e.1 (var e.2.enc)) ((Array.ofFn (n := P.nv) fun v => var (2 * v + 1)).setIfInBounds 0 []))
def e3 (X : Array Lc) (a : V3) : Lc := gx X a.x ++ (scale yT (gx X a.y) ++ scale y2T (gx X a.z))
def linkR (X : Array Lc) (c mask : Nat) : List Nat → Nat → List Row
  | [], _ => []
  | x :: l, i => if mask.testBit i ∧ i / 4 ≠ 1 ∧ i < 16 then eqR (gx X x) (pl 0 c i) :: linkR X c mask l (i + 1) else linkR X c mask l (i + 1)
def V3.k (a : V3) : Bool := a.y = 0 ∧ a.z = 0
def rowsL (X : Array Lc) : Op → List Row
  | .gate k n _ _ o c ts => if n = 3 ∨ n = 1 ∧ o.k ∧ c.k ∧ ts.all fun t => t.2.1.k ∧ t.2.2.k then
      [⟨ts.map fun t => (e3 X t.2.1, e3 X (if t.1 then t.2.1 else t.2.2)), (if k < 2 then e3 X o else []) ++ e3 X c⟩] else []
  | .call c _ _ _ mask ins => linkR X c mask ins 0
  | _ => []
def table (P : Prog) (X : Array Lc) : Array Row := ((P.ops.flatMap (rowsL X)).map fun r => nrm r.ps r.c).toArray
def incr : List Nat → Nat → Bool
  | [], _ => true
  | x :: l, m => m < x && incr l x
/-- com is untrusted -/
def wf (P : Prog) (com : Nat → Bool) : Bool := ssa P.nv com P.ops 0 && incr (P.loc.map (·.1)) 0 && P.loc.all fun e => com e.1 && e.1 < P.nv && dec e.2.enc = e.2
/-- the validator: every step of the verifier is backed by rows, and its exports are the program's -/
def check {σ} (P : Prog) (com : Nat → Bool) (A : Adv σ) (s : σ) (v : PG Lc) : Bool :=
  let X := expand P
  wf P com && match sym P.ct.toArray (table P X) A v s with
    | some (a, _) => a.map RowChecker.norm = P.xi.map fun x => RowChecker.norm (e3 X x)
    | none => false

/-! ### hashing modes (keyed BLAKE3), written once for both readings -/
def n64 (n : Nat) : K := BitVec.ofNat 64 n
def lfk (i n : Nat) : K := let last := (n - 1) / 8
  n64 ((if i = last then 8 * (n - 8 * last) else 64) + 2 ^ 32 * (16 + (if i % 16 = 0 then 1 else 0) + (if i = last ∨ i % 16 = 15 then 2 else 0) + if i = last ∧ last < 16 then 8 else 0))
section modes
variable {V : Type} [Lin V] (cls : Nat → List K)
def cst (a : K) : V := linc [] (kT a)
def kx (k : List V) (i : Nat) : List V := List.zipWith (fun v c => linc [(one, v)] (kT c)) k (cls i)
def pad (l : List (Option V)) : List (Option V) := (l ++ List.replicate 8 (some (cst 0))).take 8
/-- blocks i, i + 1, .. of one chunk of an n-word string; k gets the words, the last call (cv, block) and its output block -/
def chain (n : Nat) (t : K) : Nat → Nat → List (Option V) → List V → List V → List V → (List V → List V → List V → PG V) → PG V
  | 0, _, _, acc, last, cv, k => k acc last cv
  | b + 1, i, l, acc, _, cv, k => .op (.call (cv.take 4) t (lfk i n) (pad l)) fun o => chain n t b (i + 1) (l.drop 8) (acc ++ o.take 8) (cv.take 4 ++ o.take 8) (o.drop 8) k
/-- hiCoin selects one of two transcript formats. When it is set, interp keeps the first four output words as the next state and draws challenges from the rest, and a last block of one or two words is padded to three. -/
def slen (hiCoin : Bool) (m : Nat) : Nat := if hiCoin ∧ (m % 8 = 1 ∨ m % 8 = 2) then m / 8 * 8 + 3 else m
/-- further output blocks of the last call -/
def squeeze (last : List V) (lf : K) : Nat → Nat → List V → (List V → PG V) → PG V
  | 0, _, acc, k => k acc
  | b + 1, j, acc, k => .op (.call (last.take 4) (n64 j) lf ((last.drop 4).map some)) fun o => squeeze last lf b (j + 1) (acc ++ o.drop 8) k
def climb (mk : List V) : List V → Nat → List V → (List V → PG V) → PG V
  | [], _, cur, k => k cur
  | b :: bs, h, cur, k => .op (.node (kx cls mk h) 0 (n64 (64 + 27 * 2 ^ 32)) cur b) fun o => climb mk bs (h + 1) (o.take 4) k
def parents (key : List V) : Nat → List (List V) → Bool → (List V → PG V) → PG V
  | 0, cv, _, k => k (cv.headD [])
  | f + 1, cv, root, k => if cv.length ≤ 2 ^ f then parents key f cv root k else
      parents key f (cv.take (2 ^ f)) false fun a => parents key f (cv.drop (2 ^ f)) false fun b =>
        .op (.call key 0 (n64 (64 + 2 ^ 32 * (20 + 8 * root.toNat))) ((a ++ b).map some)) fun o => k ((o.drop 8).take 4)
structure Lvl where (l w d t : Nat)
def idx (v : Lvl) (j : Nat) (b : List V) : V := linc (b.zipIdx.map fun x => (kT (n64 (2 ^ x.2)), x.1)) (kT (n64 (v.l * 2 ^ 40 + j * 2 ^ v.d)))
/-- openings j, j + 1, ..: leaf, d - 1 nodes, block j of the root string; k gets the data and the chunk values -/
def opens (mk : List V) (v : Lvl) : Nat → Nat → List V → List V → List V → List (List V) → (List V → List (List V) → PG V) → PG V
  | 0, _, _, _, acc, cvs, k => k acc cvs
  | r + 1, j, bits, ch, acc, cvs, k =>
    chain (v.w + 1) 0 (v.w / 8 + 1) 0 (List.replicate v.w none ++ [some (idx v j (bits.take v.d))]) [] [] (kx cls mk 0) fun w _ cur =>
      climb cls mk (bits.take (v.d - 1)) 1 (cur.take 4) fun cur =>
        .op (.node ch (n64 (j / 16)) (lfk j (8 * v.t)) cur (bits.getD (v.d - 1) (cst 0))) fun o =>
          if j % 16 = 15 ∨ r = 0 then opens mk v r (j + 1) (bits.drop v.d) (kx cls mk 31) (acc ++ w.take v.w) (cvs ++ [o.take 4]) k
          else opens mk v r (j + 1) (bits.drop v.d) (o.take 4) (acc ++ w.take v.w) cvs k
def eqs : List V → List V → PG V → PG V
  | a :: l, b :: m, k => .op (.enf [] (linc [(one, a), (one, b)] T.zero)) fun _ => eqs l m k
  | _, _, k => k
/-- BLAKE3 keyed hash of a string of at most 32 chunks of 128 words -/
def kh (key : List V) (n : Nat) : Nat → Nat → List (Option V) → List V → List (List V) → (List V → List V → PG V) → PG V
  | 0, _, _, acc, cvs, k => parents key 5 cvs true (k acc)
  | c + 1, i, l, acc, cvs, k => chain n (n64 i) ((min l.length 128 + 7) / 8) (16 * i) (l.take 128) [] [] key fun w _ cv => kh key n c (i + 1) (l.drop 128) (acc ++ w) (cvs ++ [cv.take 4]) k
end modes
/-- register programs -/
inductive HI
  | ar (i : Ins Nat)
  | lin (ts : List (T × Nat)) (c : T)
  /-- deferred word j, a function of the registers args; it becomes register r -/
  | hnt (j : Nat) (args : List Nat) (r : Nat)
  /-- derive the keys from (ctx, tag, st) -/
  | init (ctx : List K) (tag : Nat) (st : List Nat)
  /-- one transcript step, st := the keyed BLAKE3 hash, under key + class, of st | xs | n words (root: the first four words are a root and give no register);
  then 4 + 8 nb coin words -/
  | step (xs : List Nat) (n : Nat) (root : Bool) (nb : Nat)
  | opn (v : Lvl) (bits : List Nat)
  | kh (key : List K) (ins : List (Option Nat))
structure Tr (V : Type) where
  (tk key st : List V)
  n : Nat
  roots : List (List V)
def interp {V : Type} [Lin V] (cls : Nat → List K) (hiCoin : Bool) (out : List Nat) : List HI → Array V → Tr V → PG V
  | [], e, _ => .ret (out.map (e.getD · (cst 0)))
  | .ar i :: p, e, s => .op (i.map (e.getD · (cst 0))) fun o => interp cls hiCoin out p (e ++ o) s
  | .lin ts c :: p, e, s => interp cls hiCoin out p (e.push (linc (ts.map fun t => (t.1, e.getD t.2 (cst 0))) c)) s
  | .hnt _ args r :: p, e, s => .op (if e.size = r ∧ args.all (· < r) then .hint else .enf [] (cst 1)) fun o => interp cls hiCoin out p (e ++ o) s
  | .init ctx tag st :: p, e, _ => .op (.call (ctx.map cst) 0 (n64 (40 + 75 * 2 ^ 32)) (pad ((tag :: st).map fun r => some (e.getD r (cst 0))))) fun o =>
      interp cls hiCoin out p e ⟨(o.drop 8).take 4, o.drop 12, st.map (e.getD · (cst 0)), 0, []⟩
  | .step xs n root nb :: p, e, s => let m := slen hiCoin (4 + xs.length + n)
      chain m 0 ((m + 7) / 8) 0 ((s.st ++ xs.map (e.getD · (cst 0))).map some ++ List.replicate n none) [] [] (kx cls s.key (s.n + 1)) fun w last o => let w := (w.drop (4 + xs.length)).take n
        squeeze last (lfk ((m - 1) / 8) m) nb 1 (if hiCoin then o.drop 4 else o.take 4) fun c =>
          interp cls hiCoin out p (e ++ (if root then w.drop 4 else w) ++ c) ⟨s.tk, s.key, o.take 4, s.n + 1, if root then s.roots ++ [w.take 4] else s.roots⟩
  | .opn v bits :: p, e, s => opens cls s.tk v v.t 0 (bits.map (e.getD · (cst 0))) (kx cls s.tk 31) [] [] fun w cvs =>
      parents (kx cls s.tk 31) 5 cvs true fun r => eqs r (s.roots.getD v.l [cst 0, cst 0, cst 0, cst 0]) (interp cls hiCoin out p (e ++ w) s)
  | .kh key ins :: p, e, s => kh (key.map cst) ins.length ((ins.length + 127) / 128) 0 (ins.map (Option.map (e.getD · (cst 0)))) [] [] fun w d => interp cls hiCoin out p (e ++ w.take ins.length ++ d) s
def start {V : Type} [Lin V] (cls : Nat → List K) (p : Bool × List HI × List Nat) : PG V := interp cls p.1 p.2.2 p.2.1 #[] ⟨[], [], [], 0, []⟩
end TowerProofs.Rows

import LedgerSpec.HistoryDemands
import LedgerSpec.KeysNotes
/-! The steps, and derivations. -/
namespace PrimeDesign
variable (c : Cfg) (Hi : Hist)
/-- Typed headers; names are header words (s: chain of tested values, or state of an approval; A: roots of one bundle; Y: bundle words;
o, last: account word of an approval, of the last one joined). loose lives inside one proof: a header whose set is the sum of parts not yet tested. -/
inductive Obj
  | hist (o : Hi.Ob) | seg (lo : W) (es en : Nat) (hi s : W) | secret (cm pk : W) (v : Nat) (mk : W)
  | clearHd (cm lo : W) (es en : Nat) (hi : W) | liveHd (cm : W) (e : Nat) (a : W)
  | sph (cm nf0 nf1 a pk : W) (v : Nat) | ouh (rcm pk : W) (v : Nat)
  | act (a : W) (net : BitVec 72) (A : W) | bun (a last A : W) | stamp (a Y : W) | auths (s o A : W) | range (r : W)
  | loose (o : Obj) (ps : List Part)
/-- Witness of a set test: ctx, the children's lists, the new list and its name. -/
structure Sets where (ctx : W) (l r o : List W) (A : W)
def Sets.sum (x : Sets) (a b : W) : Pg Unit := same c x.ctx [lst .act a x.l, lst .act b x.r] [lst .act x.A x.o]
def Sets.add (x : Sets) (a : W) (ws : List W) : Pg Unit := same c x.ctx (lst .act a x.l :: ws.map .word) [lst .act x.A x.o]
/-- The witness of AuthSign: the policy; m and the list's head; first free place and signatures left; the key, its place, path, signature.
test gives avk; run the state before, the state after and the account word. -/
structure Sign where (alg t : Nat) (kr hv m cl : W) (next left : Nat) (key : Str × W) (place : Nat) (sibs : List W) (sig : Str)
def Sign.test (x : Sign) : Pg W := do
  let avk ← h .pol [num x.alg, num x.t, x.kr, x.hv]
  need (x.alg < 256 ∧ x.t ≤ 16 ∧ 1 ≤ x.left ∧ x.left < 2 ^ 64 ∧ x.next ≤ x.place ∧ x.place < 16 ∧ x.sibs.length = 4)
  need (x.kr = (← path .kn (← leaf x.key) x.place x.sibs))
  Pg.sig x.alg x.key.1 (← h .msg [x.m, x.cl, avk]) x.sig (pure ())
  pure avk
def Sign.run (x : Sign) : Pg (W × W × W) := do
  let avk ← x.test
  pure (← h .sg [avk, x.m, x.cl, num x.next, num x.left], ← h .sg [avk, x.m, x.cl, num (x.place + 1), num (x.left - 1)], ← h .on [avk, x.m])
/-- The roots that SpendRoot, OutputRoot and FeeJoin add; those of AuthWalk, with its new state; t (in dFee o.psi) is free.
Only name tests roots against 0; no row tests leaves or s: the break Pair holds a zero. -/
def dIn (theta ak nk t : W) (sw : Bool) (cm n0 n1 pk : W) : Pg W := do
  need (pk = (← h .pk [ak, nk]) ∧ n0 ≠ 0 ∧ n1 ≠ 0); dRoot (← rkIn theta cm ak) t (turn sw (n0, n1))
def dOut (theta au t : W) (sw : Bool) (rcm pk : W) (v : Nat) : Pg W := do
  let w ← rkOut theta rcm pk v au; let cm ← Note.cm ⟨pk, v, t, rcm⟩; let pad ← h .pad [rcm, pk, num v, w]
  need (cm ≠ 0 ∧ pad ≠ 0); dRoot w t (turn sw (cm, pad))
def dFee (o : Note) (au : W) (fee : Nat) (vb : Int) (e em fm : Nat) (n : BitVec 72) : Pg W := do
  let chg ← (← o.change fee e).cm
  need (fee ≤ fm ∧ o.v ≤ MAX ∧ vb.natAbs ≤ MAX ∧ n = .ofInt 72 (vb + o.v) ∧ chg ≠ 0 ∧ e ≤ c.emax ∧ e ≤ em); fRoot (← o.fcw au em fm) fee chg vb e o.psi
def opens (avk : W) (l : List (Bool × W × W)) : Pg (List Link) := l.mapM fun y => do pure (y.1, ← h (if y.1 then .fcw else .rk) [y.2.1, ← h .ak [avk, y.2.2]])
def walk (avk m : W) (first : Option W) (rest : W) (l : List (Bool × W × W)) (s : W) : Pg (List W × W) := do
  let ws ← opens avk l
  let cur ← links rest ws
  need (l ≠ [] ∧ first.getD 0 >>> 64 = 0 ∧ s = (← match first with | some p => h .sg [avk, m, cur, p, 0] | none => h .wk [avk, m, cur]))
  pure (← ws.mapM (aRoot m), ← if rest = (← h .c0 []) then pure 0 else h .wk [avk, m, rest])
inductive Wit
  | hist (w : Hi.Wt) | clearOpen (w : Hi.Wt) (x : W) | clearExtend (w : Hi.Wt) (x : W) | clearJoin (l : List W)
  | noteStart (v : Nat) (psi rcm ak nk : W) | bind | liveOpen (w : Hi.Wt) (e0 : Nat) | oldOpen (w : Hi.Wt) | liveExtend | cross
  | spendAttach | spendRoot (theta ak nk t : W) (sw : Bool) | outputAttach (rcm pk : W) (v : Nat) | outputRoot (theta au t a : W) (sw : Bool)
  | merge (x : Sets) | lift (w : Hi.Wt) | feeJoin (o : Note) (au : W) (fee : Nat) (vb : Int) (e em fm : Nat) (x : Sets)
  | feeStart (pk psi rcm au a : W) (e em : Nat) | exact (x : Sets) (ds : List (W × List W)) | keep (q : Pth) (x : W)
  | authSign (x : Sign) | authWalk (avk m : W) (first : Option W) (rest : W) (l : List (Bool × W × W)) (x : Sets)
  | close | gather (x : Sets) (D : W) (d : List W) | id
  | rangeStart | rangeJoin | rangeEmpty | rangeSub (l r : W) (b : Bool) | rangeOpen (o : Obj Hi) (j : Nat) (up : List W)
  | soft (w : Wit) | loosen (l : List W) | spill (l : List W) | pack (x : Sub) | graft (x y : Sub) (i : Nat) (sibs : List W)
  | own (w : Hi.Wt) (e : Nat) | last (x : Sign) (l : List (Bool × W × W))
variable {Hi}
/-- A child that is a builder's object, or absent. -/
def kid : Option (Obj Hi) → Pg (Option Hi.Ob) | none => pure none | some (.hist o) => pure (some o) | _ => .fail
/-- Kind, name, and the header under another name. A header as a leaf of a range. -/
def Obj.named : Obj Hi → Pg (Kind × W × (W → Obj Hi))
  | act a n A => pure (.act, A, act a n) | bun a l A => pure (.act, A, bun a l) | auths s o A => pure (.act, A, auths s o)
  | stamp a Y => pure (.wd, Y, stamp a) | _ => .fail
def Obj.leaf (o : Obj Hi) : Pg W := do
  let y ← match o with | hist o => Hi.head o | seg a e f b s => pure ([8, e, f], [a, b, s]) | _ => .fail
  need (∀ n ∈ y.1, n < 2 ^ 72); h .rl (y.1.map num ++ y.2)
/-- The last signature and the whole walk, with no state between. -/
def finish (x : Sign) (avk : W) (l : List (Bool × W × W)) : Pg (Obj Hi) := do
  let ws ← opens avk l; need (x.left = 1 ∧ l ≠ [] ∧ x.cl = (← links (← h .c0 []) ws))
  pure (.loose (.auths 0 (← h .on [avk, x.m]) 0) ((← ws.mapM (aRoot x.m)).map .word))
/-- Witness, left child, right child. merge is ActSum or AuthJoin, by the children's types; lift takes the headers Act, Bun, Stamp and Live.
Rows from soft on serve fused steps; here any derivation may use them. -/
def step : Wit Hi → Option (Obj Hi) → Option (Obj Hi) → Pg (Obj Hi)
  | .hist w, l, r => do pure (.hist (← Hi.step w (← kid l) (← kid r)))
  | .clearOpen w x, l, none => do
    let b ← Hi.absent (← kid l) w x; need (x ≠ 0 ∧ b.e < c.emax); pure (.seg b.lo b.e (b.e + 1) b.hi (← seq b.e [x]))
  | .clearExtend w x, some (.seg lo es en hi s), r => do
    let b ← Hi.absent (← kid r) w x; need (x ≠ 0 ∧ b.e < c.emax ∧ hi = b.lo ∧ en = b.e); pure (.seg lo es (en + 1) b.hi (← chain s [x]))
  | .clearJoin l, some (.seg lo es en hi s), some (.seg lo' es' en' hi' s') => do
    need (hi = lo' ∧ en = es' ∧ es' + l.length = en' ∧ s' = (← seq es' l)); pure (.seg lo es en' hi' (← chain s l))
  | .noteStart v psi rcm ak nk, none, none => do
    need (v ≤ MAX); let pk ← h .pk [ak, nk]; let cm ← Note.cm ⟨pk, v, psi, rcm⟩; pure (.secret cm pk v (← mkey ⟨pk, v, psi, rcm⟩ nk cm))
  | .bind, some (.seg lo es en hi s), some (.secret cm _ _ mk) => do
    need (s = (← seq es (← (List.range' es (en - es)).mapM (nf mk)))); pure (.clearHd cm lo es en hi)
  | .liveOpen w e0, some (.secret cm _ _ _), none => do let x ← Hi.born w cm e0; pure (.liveHd cm x.1 x.2)
  | .oldOpen w, some (.clearHd cm lo es en hi), r => do
    let b ← Hi.member (← kid r) w cm; need (b = ⟨es, lo, hi⟩ ∧ en = es + 1 ∧ es < c.emax); pure (.liveHd cm en hi)
  | .liveExtend, some (.liveHd cm e a), some (.clearHd cm' lo es en hi) => do need (cm = cm' ∧ e = es ∧ a = lo); pure (.liveHd cm en hi)
  | .cross, some (.liveHd cm e a), some (.clearHd cm' _ es en hi) => do
    need (cm = cm' ∧ e = es ∧ en = es + 1 ∧ en ≤ c.emax ∧ hi = (← Hi.cross a en)); pure (.liveHd cm en hi)
  | .lift w, some (.liveHd cm e a), r => do pure (.liveHd cm e (← Hi.lift (← kid r) w a))
  | .spendAttach, some (.liveHd cm e a), some (.secret cm' pk v mk) => do
    need (cm = cm' ∧ v ≤ MAX ∧ e < c.emax); pure (.sph cm (← nf mk e) (← nf mk (e + 1)) a pk v)
  | .spendRoot u ak nk t sw, some (.sph cm n0 n1 a pk v), none => do pure (.act a (.ofNat 72 v) (← name c .act [← dIn u ak nk t sw cm n0 n1 pk]))
  | .outputAttach rcm pk v, none, none => do need (v ≤ MAX); pure (.ouh rcm pk v)
  | .outputRoot u au t a sw, some (.ouh rcm pk v), none => do pure (.act a (-.ofNat 72 v) (← name c .act [← dOut u au t sw rcm pk v]))
  | .merge x, some (.act a n A), some (.act a' n' A') => do need (a = a'); x.sum c A A'; pure (.act a (n + n') x.A)
  | .merge x, some (.bun a last A), some (.auths s o A') => do need (s = 0 ∧ swap last < swap o); x.sum c A A'; pure (.bun a o x.A)
  | .close, some (.bun a _ A), none => do pure (.stamp a (← name c .wd [← h .wd [A]]))
  | .gather x D d, some (.stamp a Y), none => do same c x.ctx [lst .wd Y x.l] [lst .wd x.A x.o, lst .wd D d]; pure (.stamp a x.A)
  | .gather x D d, some (.stamp a Y), some (.stamp a' Y') => do
    need (a = a'); same c x.ctx [lst .wd Y x.l, lst .wd Y' x.r] [lst .wd x.A x.o, lst .wd D d]; pure (.stamp a x.A)
  | .lift w, some (.act a n A), r => do pure (.act (← Hi.lift (← kid r) w a) n A)
  | .lift w, some (.bun a last A), r => do pure (.bun (← Hi.lift (← kid r) w a) last A)
  | .lift w, some (.stamp a Y), r => do pure (.stamp (← Hi.lift (← kid r) w a) Y)
  | .feeJoin o au fee vb e em fm x, some (.act a n A), none => do x.add c A [← dFee c o au fee vb e em fm n]; pure (.bun a 0 x.A)
  | .feeStart pk psi rcm au a e em, none, none => do pure (.bun a 0 (← name c .act [← dFee c ⟨pk, 0, psi, rcm⟩ au 0 0 e em 0 0]))
  | .authSign x, none, none => do let y ← x.run; need (x.next = 0 ∧ x.left = x.t); pure (.auths y.2.1 y.2.2 (← name c .act []))
  | .authSign x, some (.auths s o A), none => do let y ← x.run; need (s = y.1); pure (.auths y.2.1 o A)
  | .authWalk avk m f rest l x, some (.auths s o A), none => do let y ← walk avk m f rest l s; x.add c A y.1; pure (.auths y.2 o x.A)
  | .rangeStart, some o, none => do pure (.range (← o.leaf))
  | .rangeJoin, some (.range l), some (.range r) => do pure (.range (← h .rn [l, r]))
  | .rangeEmpty, none, none => pure (.range 0)
  | .rangeSub l r b, some (.range t), none => do need (t = (← h .rn [l, r])); pure (.range (if b then r else l))
  | .rangeOpen o j up, some (.range t), none => do need (up.length ≤ 40 ∧ t = (← path .rn (← o.leaf) j up)); pure o
  | .id, some o, none => match o with | .act .. | .bun .. | .stamp .. | .auths .. | .range .. => pure o | _ => .fail
  | .soft (.spendRoot u ak nk t sw), some (.sph cm n0 n1 a pk v), none => do pure (.loose (.act a (.ofNat 72 v) 0) [.word (← dIn u ak nk t sw cm n0 n1 pk)])
  | .soft (.outputRoot u au t a sw), some (.ouh rcm pk v), none => do pure (.loose (.act a (-.ofNat 72 v) 0) [.word (← dOut u au t sw rcm pk v)])
  | .soft .close, some (.bun a _ A), none => do pure (.loose (.stamp a 0) [.word (← h .wd [A])])
  | .soft (.feeStart pk psi rcm au a e em), none, none => do pure (.loose (.bun a 0 0) [.word (← dFee c ⟨pk, 0, psi, rcm⟩ au 0 0 e em 0 0)])
  | .merge _, some (.loose (.act a n _) p), some (.loose (.act a' n' _) q) => do need (a = a'); pure (.loose (.act a (n + n') 0) (← cat p q))
  | .merge _, some (.loose (.bun a l _) p), some (.loose (.auths s o _) q) => do need (s = 0 ∧ swap l < swap o); pure (.loose (.bun a o 0) (← cat p q))
  | .merge _, some (.loose (.stamp a _) p), some (.loose (.stamp a' _) q) => do need (a = a'); pure (.loose (.stamp a 0) (← cat p q))
  | .lift w, some (.loose (.stamp a Y) p), r => do pure (.loose (.stamp (← Hi.lift (← kid r) w a) Y) p)
  | .feeJoin o au fee vb e em fm _, some (.loose (.act a n _) p), none => do pure (.loose (.bun a 0 0) (p ++ [.word (← dFee c o au fee vb e em fm n)]))
  | .authWalk v m f r l _, some (.loose (.auths s o _) p), none => do
    let y ← walk v m f r l s; pure (.loose (.auths y.2 o 0) (← cat p (y.1.map .word)))
  | .loosen l, some o, none => do let y ← o.named; pure (.loose o [lst y.1 y.2.1 l])
  | .spill l, some o, none => do let y ← o.named; need (y.2.1 = (← (Op.list y.1 l).name c)); pure (.loose o ((nz l).map .word))
  | .exact x ds, some (.loose o p), none => do
    let y ← o.named; let R := lst y.1 x.A x.o :: ds.map fun d => lst y.1 d.1 d.2; let _ ← (p ++ R).mapM (·.key c)
    need ((y.1 = .wd ∨ ∀ d ∈ ds, nz d.2 = []) ∧ (p.flatMap (·.mem)).Perm (R.flatMap (·.mem))); pure (y.2.2 x.A)
  | .keep q x, some (.stamp a Y), none => do need (q.up = [] ∧ Y = (← q.name c .wd x)); pure (.loose (.stamp a 0) [.word x])
  | .pack x, some (.loose o p), none => do let y ← o.named; pure (y.2.2 (← top c y.1 x.e (← x.root c y.1 p)))
  | .graft x z i sibs, some (.loose o (u :: p)), none => do
    let y ← o.named; need (x.e = z.e + sibs.length ∧ (← x.root c y.1 [u]) = (← path .nd (← void c z.e) i sibs))
    pure (y.2.2 (← top c y.1 x.e (← path .nd (← z.root c y.1 p) i sibs)))
  | .own w e, some (.secret cm _ _ mk), r => do
    let b ← Hi.absent (← kid r) w (← nf mk e); need (b.e = e ∧ e < c.emax); pure (.clearHd cm b.lo e (e + 1) b.hi)
  | .last x l, none, none => do let avk ← x.test; need (x.t = 1); finish x avk l
  | .last x l, some (.auths s _ _), none => do let avk ← x.test; need (s = (← h .sg [avk, x.m, x.cl, num x.next, 1])); finish x avk l
  | _, _, _ => .fail
/-- A derivation: each node names its children by their places among the nodes before it; any node may serve many parents. -/
abbrev Dag (Hi : Hist) := List (Wit Hi × Option Nat × Option Nat)
def child (obs : List (Obj Hi)) : Option Nat → Pg (Option (Obj Hi)) | none => pure none | some i => do pure (some (← get obs[i]?))
def eval (D : Dag Hi) : Pg (List (Obj Hi)) := D.foldlM (fun obs n => do pure (obs ++ [← step c n.1 (← child obs n.2.1) (← child obs n.2.2)])) []
end PrimeDesign

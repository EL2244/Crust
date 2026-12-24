import LedgerRules.Facts
/-! The recursive design: trees, bodies, the relation R, consensus on the pruned state, undo; instances hGap, box. -/
namespace LedgerRules.ChainCircuits
variable {W X : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
abbrev U := UInt64
def zero : W := (val o).z

/-- Tree of depth d on the first 2^d leaves; an empty subtree is 0. -/
def root (t : Nat) : Nat → List W → W
  | _, [] => zero o
  | 0, x :: _ => x
  | d + 1, xs => o.H t [root t d (xs.take (2 ^ d)), root t d (xs.drop (2 ^ d))]
def pathOf (t : Nat) : Nat → List W → Nat → Path W Bool
  | 0, _, _ => []
  | d + 1, xs, i => if i < 2 ^ d then pathOf t d (xs.take (2 ^ d)) i ++ [(false, root o t d (xs.drop (2 ^ d)))]
      else pathOf t d (xs.drop (2 ^ d)) (i - 2 ^ d) ++ [(true, root o t d (xs.take (2 ^ d)))]
/-- Frontier: one slot a level, lowest first; never full. -/
abbrev Fr (W : Type) := List (Option W)
def Fr.push (t : Nat) : Fr W → W → Fr W
  | [], _ => []
  | none :: r, x => some x :: r
  | some l :: r, x => none :: Fr.push t r (o.H t [l, x])
def Fr.up (t : Nat) : Option W → Option W → Option W
  | none, none => none
  | some a, none => some (o.H t [a, zero o])
  | a, some l => some (o.H t [l, a.getD (zero o)])
def Fr.doc (f : Fr W) : Doc W := .list (f.map fun x => .ws x.toList)
def Fr.root (t : Nat) (f : Fr W) : W := (f.foldl (Fr.up o t) none).getD (zero o)

/-- Signed part: n, cells, value balance, context (coin: 256-bit id of a single-use lane input, 0 none;
    lane: digest of the lane section), memo. -/
structure Hd (W : Type) where
  n : U
  As : List W
  (vbal branch till : U)
  coin : Nat
  lane : W
  memo : List W
  deriving DecidableEq
structure Body (W : Type) extends Hd W where
  x : U
  pairs : List (W × W)
  fee : U
  cmF : W
  deriving DecidableEq
/-- Bodies under one stamp, each with its anchor (chain length, word). -/
abbrev Pack (W : Type) := List (Body W × Nat × W)
def Pack.one (k : Pack W) : Bool := k.all fun y => k.head?.any (·.2 == y.2)
abbrev Blk (W : Type) := List (Pack W)

def chunks (C : Nat) : Nat → List α → List (List α)
  | 0, _ => [] | c + 1, l => l.take C :: chunks C c (l.drop C)
/-- tree of the least depth -/
def tree (t : Nat) (l : List W) : W := root o t (2 * l.length - 1).log2 l
def memoRoot (l : List W) : W := tree o DomainTagNumber.tm ((chunks 8 ((l.length + 7) / 8) l).map (o.H DomainTagNumber.mm))
/-- signed message = txid -/
def Hd.m (b : Hd W) : W := let A := val o
  o.H DomainTagNumber.m [A.pk (uN A P .i_m_n b.n) (uN A P .i_m_vbal b.vbal) (uN A P .i_m_ctx b.branch) (uN A P .i_m_ctx b.till),
    A.n2 (.ofNat b.As.length) (.ofNat b.memo.length), u A P .i_m_ctx (o.num b.coin), u A P .i_m_lane b.lane,
    u A P .i_m_memo (memoRoot o b.memo), tree o DomainTagNumber.ta b.As]
def Hd.short (b : Hd W) : Bool := b.As.length < 65536 && b.memo.length < 65536 && b.coin < 2 ^ 256
def Hd.u (b : Hd W) : W := if b.coin = 0 then zero o else o.H DomainTagNumber.u [o.num b.coin]
def Par.cells (n : Nat) : Nat := max 1 ((n + P.C - 1) / P.C)
def toInt (x : U) : Int := if x.toNat < 2 ^ 63 then x.toNat else x.toNat - 2 ^ 64
/-- no lane input and no outflow, so the form may have no input -/
def Hd.bare (b : Hd W) (fee : U) : Bool := b.coin == 0 && decide (toInt b.vbal + fee.toNat ≤ 0)
def Body.ex (b : Body W) : Nat := if P.off (.slot 152) then min 1 (b.pairs.length - b.n.toNat) else (b.bare b.fee).toNat
omit [DecidableEq W] in
theorem Body.ex_le (b : Body W) : b.ex P ≤ 1 := by unfold Body.ex; split; omega; cases b.bare b.fee <;> decide
def Body.dp (b : Body W) : W × W := b.pairs.getD b.n.toNat (zero o, zero o)
def Hd.prev (b : Hd W) (k : Nat) : W := b.As.getD ((if k = 0 then b.As.length else k) - 1) (zero o)
def Body.vpub (b : Body W) (anc : W) (k : Nat) : VPub W U Bool :=
  let last := k + 1 == b.As.length
  { anc, last, first := k == 0, hasU := b.coin != 0, u := b.u o, A := b.As.getD k (zero o)
    Ap := b.prev o k
    g := (List.range P.C).map fun i => match (b.pairs.take b.n.toNat)[k * P.C + i]? with
      | some g => (true, g) | none => (false, zero o, zero o)
    vbal := if k = 0 then b.vbal else 0, fee := if last then b.fee else 0, cmF := if last then b.cmF else zero o, x := b.x
    don := last && decide (b.n.toNat < b.pairs.length), d0 := if last then (b.dp o).1 else zero o, d1 := if last then (b.dp o).2 else zero o }
def Hd.spub (b : Hd W) (k : Nat) : SPub W U := ⟨b.As.getD k (zero o), .ofNat k, b.m o P, b.prev o k⟩

/-- d: an item of public data (advice; no block asks for it) -/
inductive Fact (W : Type) | v (x : VPub W U Bool) | s (x : SPub W U) | d (i : Nat) (ws : List W) deriving DecidableEq
inductive Wit (W : Type) | v (ls : List (LWit W U Bool)) (w : VWit W U Bool) | s (w : SWit W U Bool) | d
def Body.facts (b : Body W) (anc : W) : List (Fact W) := (List.range b.As.length).flatMap fun k =>
  (if P.off .coverV then [] else [.v (b.vpub o P anc k)]) ++ if P.off .coverS then [] else [.s (b.spub o P k)]
def Pack.facts (p : Pack W) : List (Fact W) := p.flatMap fun x => x.1.facts o P x.2.2

/-- down the lifts to the anchor of the leaf -/
def unlift (anc : W) : List (LWit W U Bool) → Option W
  | [] => some anc
  | l :: r => if l.path.length == P.lgE + 2 && P.ok (Lift (val o) P anc l) then unlift l.low r else none
def R : Fact W → Wit W → Option (List (W × W))
  | .v x, .v ls w => (unlift o P x.anc ls).bind fun a =>
      if x.g.length == P.C && w.shape P Hs && P.ok (V (val o) P Hs { x with anc := a } w) then some [] else none
  | .s x, .s w => if w.blinds.length == P.C && w.auth.map Row.shape == Au.shape && P.ok (S (val o) P Au x w) then
      some (if P.off .sSig then [] else Au.ports (val o) w.au (w.msg (val o) P x) w.auth) else none
  | .d .., .d => some []
  | _, _ => none

/-- Pruned state after n blocks. -/
structure St (W S : Type) where
  n : Nat
  (fr spf : Fr W)
  ancs : List (Nat × W)
  hs : S
  last : List W          -- at the last turn: frontier, hr, root on top of sp (paths and lifts from pruned data)
def need (c : Ck) (b : Bool) : Except Ck Unit := if P.off c || b then .ok () else .error c
def Fr.new (d : Nat) : Fr W := .replicate d none
def genesis : St W (Hs.S W) :=
  let a := ancOf (val o) P 0 (zero o) (Hs.root o Hs.init) (zero o)
  ⟨0, Fr.new P.dH, Fr.push o DomainTagNumber.sp (Fr.new (P.lgE + 1) ++ [some (zero o)]) a, [(0, a)], Hs.init, []⟩
def St.cks (exp : Nat → Nat) (s : St W X) (y : Body W × Nat × W) : List (Ck × Bool) := let b := y.1
  [(.count, 0 ≤ b.n.toNat && b.n.toNat ≤ P.maxN && b.pairs.length == b.n.toNat + b.ex P && b.As.length == P.cells b.n.toNat && b.short),
   (.nodup, (b.cmF :: b.pairs.flatMap fun g => [g.1, g.2]).Nodup),
   (.vbal, b.vbal ≤ P.MAX || 0 - b.vbal ≤ P.MAX), (.branch, b.branch == P.branch),
   (.expiry, b.till == 0 || s.n ≤ b.till.toNat), (.age, s.n ≤ exp b.x.toNat),
   (.idx, b.x.toNat ≤ P.x y.2.1), (.known, s.ancs.contains y.2)]
def Body.leaves (b : Body W) : List W := b.pairs.map (·.1) ++ [b.cmF]
def Blk.leaves (b : Blk W) : List W := b.flatten.flatMap (·.1.leaves)
/-- ms: leaves of mints -/
def Blk.view (b : Blk W) (ms : List W := []) : View W :=
  ⟨b.flatten.flatMap fun y => y.1.pairs.map fun g => (y.1.x.toNat, g), root o DomainTagNumber.nd P.dI (b.leaves ++ ms)⟩
/-- frontier under the next anchor: earlier anchors of its index, and on top the root of the last index's -/
def St.sp (s : St W X) : Fr W :=
  if P.turn s.n then Fr.new (P.lgE + 1) ++ [some (Fr.root o DomainTagNumber.sp (s.spf.take (P.lgE + 1)))] else s.spf
def apply (s : St W (Hs.S W)) (b : Blk W) (ms : List W := []) : Except Ck (St W (Hs.S W)) := do
  need P .room (s.n + 1 < 2 ^ P.dH && (b.leaves ++ ms).length ≤ P.room)
  need P .one (!P.one || b.all Pack.one)
  (b.flatten.flatMap (s.cks P Hs.exp)).forM fun c => need P c.1 c.2
  let hs ← Hs.step o s.hs s.n (b.view o P ms)
  let fr := s.fr.push o DomainTagNumber.nd (b.view o P ms).root
  let a := ancOf (val o) P (.ofNat (P.x (s.n + 1))) (fr.root o DomainTagNumber.nd) (Hs.root o hs) ((s.sp o P).root o DomainTagNumber.sp)
  pure ⟨s.n + 1, fr, (s.sp o P).push o DomainTagNumber.sp a,
    (s.n + 1, a) :: s.ancs.filter (fun y => s.n + 1 ≤ Hs.exp (P.x y.1)), hs,
    if P.turn s.n then s.fr.filterMap id ++ Hs.root o s.hs :: s.spf.getLast?.join.toList else s.last⟩
/-- Undo record of the next block: old frontiers, the anchors that die, the slot's record. -/
def mark (s : St W (Hs.S W)) : St W (Hs.Un W) :=
  { s with ancs := s.ancs.filter (fun y => !(s.n + 1 ≤ Hs.exp (P.x y.1))), hs := Hs.mark s.n s.hs }
def undo (s : St W (Hs.S W)) (r : St W (Hs.Un W)) : St W (Hs.S W) :=
  { r with ancs := s.ancs.tail ++ r.ancs, hs := Hs.undo r.n s.hs r.hs }

/-- a node starts only on such dials -/
def start : Bool := 0 < P.C && P.C ≤ 60 && P.L < P.E && P.lgE ≤ P.dH && P.dH ≤ 62 && (P.maxN + 2) * P.MAX.toNat < 2 ^ 64 &&
  P.maxN < 2 ^ 16 && 2 * P.maxN + 1 ≤ P.room && P.room ≤ 2 ^ P.dI && 0 < P.lgE && P.lag + 1 < P.E &&
  P.branch.toNat < 2 ^ 32 && P.dH ≤ P.lgE + 24 && P.lgE + P.dI ≤ 38 && Hs.start   -- this line: widths on the wire
theorem start_ok (h : start P Hs) (on : ∀ c, P.off c = false) : P.Ok ∧ Hs.start := by
  simp only [start, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨on, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, h.2⟩

/-- Lane port: what the node checks beside the note tree. It owes: the id behind u and the id of a mint never recur,
    vbal < 0 and mints are funded, the pool's counter stays at 0 or above. Games use their coin box in its place. -/
structure Lane (W : Type) where
  S : Type
  init : S
  step : S → (coin : Nat) → (vbal : Int) → (fee : Nat) → (lane m : W) → Except Ck S   -- sections reach S by the lane's own path
  mint : S → (id : Nat) → (v : U) → Except Ck S
/-- a mint (id, k, v), in clear -/
def mintPsi (id : Nat) : W := o.H DomainTagNumber.mt [o.num id]
def mintCm (m : Nat × W × U) : W := cmOf (val o) m.2.1 (mintPsi o m.1) m.2.2
def applyL (Ln : Lane W) (s : St W (Hs.S W) × Ln.S) (b : Blk W) (ms : List (Nat × W × U)) : Except Ck (St W (Hs.S W) × Ln.S) := do
  need P .mint (ms.all fun m => m.2.2 ≤ P.MAX && m.1 < 2 ^ 256)
  let l ← b.flatten.foldlM (fun l y => Ln.step l y.1.coin (toInt y.1.vbal) y.1.fee.toNat y.1.lane (y.1.m o P)) s.2
  pure (← apply o P Hs s.1 b (ms.map (mintCm o)), ← ms.foldlM (fun l m => Ln.mint l m.1 m.2.2) l)
/-- simple lane: ids used, pool counter -/
def lane0 : Lane W where
  S := List Nat × Int
  init := ([], 0)
  step s c v f _ _ := do
    need P .lnOnce (!s.1.contains c); need P .lnFund (0 ≤ v || c != 0); need P .lnPool (v + f ≤ s.2)
    pure (if c = 0 then s.1 else c :: s.1, s.2 - v - f)
  mint s c v := do need P .lnOnce (c != 0 && !s.1.contains c); pure (c :: s.1, s.2 + v.toNat)

/-! Two windows: two = false (any lag) and two = true (lag 0), with plain gap files. -/
variable (two : Bool)
/-- before block t, T = t / E: the sets T - 1 (until it is dropped), T, T + 1; file roots closed, in force -/
structure Win (W : Type) where
  (s0 s1 s2 : List W)
  (shut cur : Fr W)
def Par.exp (x : Nat) : Nat := (x + 2) * P.E - 1 - if two then P.L else 0
def Win.file (t : Nat) (s : Win W) (g : Nat × W × W) : Except Ck (Win W) :=
  if g.1 = t / P.E then do
    need P .p0 (!s.s1.contains g.2.1); need P .p1 (!s.s2.contains g.2.2)
    pure { s with s1 := g.2.1 :: s.s1, s2 := if two then g.2.2 :: s.s2 else s.s2 }
  else do
    need P .p0 (!s.s0.contains g.2.1); need P .p1 (!s.s1.contains g.2.2)
    pure { s with s0 := if two then g.2.1 :: s.s0 else s.s0, s1 := g.2.2 :: s.s1 }
/-- set w as a function of the views (newest word first) -/
def setOf (vs : List (View W)) (w : Nat) : List W :=
  (vs.zipIdx.flatMap fun (v, t) => v.pairs.filterMap fun g => if !two ∧ t / P.E ≠ w then none else
    if g.1 = w then some g.2.1 else if g.1 + 1 = w then some g.2.2 else none).reverse
def insW (x : W) : List W → List W
  | [] => [x] | y :: r => if o.lt y x then y :: insW x r else x :: y :: r
def sortW (l : List W) : List W := l.foldr (insW o) []
/-- gaps of a sorted list; 0 stands for either end -/
def gaps (l : List W) : List (W × W) := (zero o :: l).zip (l ++ [zero o])
def Par.dF : Nat := P.lgE + P.dI + 2
def gapLeaves (l : List W) : List W := (gaps o (sortW o l)).map fun g => o.H DomainTagNumber.gap [g.1, g.2]
def fileRoot (l : List W) : W := root o DomainTagNumber.hn P.dF (gapLeaves o l)
def drops (t : Nat) : Bool := P.E ≤ t ∧ t = P.exp two (t / P.E - 1)
def Win.step (s : Win W) (t : Nat) (v : View W) : Except Ck (Win W) := do
  let s ← v.pairs.foldlM (Win.file P two t) s
  let atSeam := (t + 1) % P.E = 0
  let shut := if two then (if drops P two t then s.shut.push o DomainTagNumber.hn (fileRoot o P s.s0) else s.shut)
    else if atSeam then s.shut.push o DomainTagNumber.hn (fileRoot o P s.s1) else s.shut
  let cur := if P.turn t then s.shut else s.cur
  pure (if atSeam then ⟨s.s1, s.s2, [], shut, cur⟩ else ⟨if drops P two t then [] else s.s0, s.s1, s.s2, shut, cur⟩)
def lastN (k : Nat) (l : List W) : List W := l.drop (l.length - k)
def Win.undo (t : Nat) (s : Win W) (r : Win W × Nat × Nat × Nat) : Win W :=
  if (t + 1) % P.E = 0 then { r.1 with s1 := lastN r.2.2.1 s.s0, s2 := lastN r.2.2.2 s.s1 }
  else { r.1 with s0 := r.1.s0 ++ lastN r.2.1 s.s0, s1 := lastN r.2.2.1 s.s1, s2 := lastN r.2.2.2 s.s2 }
def inGap (x : W) (g : W × W) : Bool := (g.1 == zero o || o.lt g.1 x) && (g.2 == zero o || o.lt x g.2)

section
variable {N B : Type} (A : Alg W N B)
def nfOf (mk : W) (j : N) : W := A.H DomainTagNumber.nf [mk, A.z, A.n (uN A P .i_nf_j j)]
/-- One read. ws = [lo, hi, mk]; bs = lo is the end, hi is the end, skip one, then one selector a position.
    c = (mk, first index not yet covered) for each position. With two set, a read at w covers w - 1 and w. -/
def gapRow (hr : W) (c : List (W × N)) (r : Row W N B) : List (W × N) × Cks W N B :=
  let lo := r.ws.getD 0 A.z; let hi := r.ws.getD 1 A.z; let f := A.cB false
  let w := A.bits ((r.path.drop P.dF).map (·.1)); let qs := (r.bs.drop 3).zip c
  let on := qs.foldl (fun a q => A.or a q.1) f
  let x := nfOf P A (r.ws.getD 2 A.z) w
  (qs.map fun q => (q.2.1, A.selN q.1 (A.inc w) q.2.2),
   [(.gapIn, .eqW on (A.climb DomainTagNumber.hn (A.H DomainTagNumber.gap [lo, hi]) r.path) hr),
    (.gapLo, .eqW (r.bs.getD 0 f) lo A.z), (.gapLo, .isT on (A.or (r.bs.getD 0 f) (A.ltW lo x))),
    (.gapHi, .eqW (r.bs.getD 1 f) hi A.z), (.gapHi, .isT on (A.or (r.bs.getD 1 f) (A.ltW x hi)))] ++
   qs.flatMap fun q => [(.gapMk, .eqW q.1 q.2.1 (r.ws.getD 2 A.z)),
     (.gapAt, .eqN q.1 w (if two then A.add q.2.2 (A.bits [r.bs.getD 2 f]) else q.2.2))])
def gapChk (hr : W) (x : N) (ps : List (B × W × N)) (rs : List (Row W N B)) : Cks W N B :=
  let r := rs.foldl (fun a r => let y := gapRow P two A hr a.1 r; (y.1, a.2 ++ y.2)) (ps.map (·.2), [])
  r.2 ++ (ps.zip r.1).map fun q => (.cover, .isT q.1.1 (A.le x (if two then A.inc q.2.2 else q.2.2)))
end
/-- the reads of a note born at b, spent at index x; with two set: w odd or w = x - 2 -/
def reads (b x : Nat) : List Nat := (List.range (x - two.toNat)).filter fun w => b ≤ w ∧ (!two ∨ w % 2 = 1 ∨ w + 2 = x)
def gapRead (files : List (List W)) (roots : List W) (i : Nat) (mk : W) (b w : Nat) : Option (Row W U Bool) := do
  let l := files.getD w []; let gs := gaps o (sortW o l)
  let j ← gs.findIdx? (inGap o (nfOf P (val o) mk (.ofNat w)))
  let g ← gs[j]?
  pure ⟨[g.1, g.2, mk], [], [g.1 == zero o, g.2 == zero o, two ∧ b < w ∧ w % 2 = 1] ++ (List.range P.C).map (· == i),
    pathOf o DomainTagNumber.hn P.dF (gapLeaves o l) j ++
    pathOf o DomainTagNumber.hn (P.dH - P.lgE) roots w⟩
/-- hGap: one sorted gap file a closed set, file roots in a tree, K pooled reads. -/
def hGap (K : Nat) : Hist where
  S := Win
  Un W := Win W × Nat × Nat × Nat
  exp := P.exp two
  early := if two then P.L else 0
  kept := 2 + two.toNat
  cap := if two then 2 * (K / P.C) + 1 else K / P.C
  shape := .replicate K (3, 0, 3 + P.C, P.dF + (P.dH - P.lgE))
  Nf A := nfOf P A
  chk A := gapChk P two A
  init := ⟨[], [], [], Fr.new (P.dH - P.lgE), Fr.new (P.dH - P.lgE)⟩
  step o := Win.step o P two
  mark t s := (⟨if drops P two t then s.s0 else [], [], [], s.shut, s.cur⟩, s.s0.length, s.s1.length, s.s2.length)
  undo := Win.undo P
  root o s := s.cur.root o DomainTagNumber.hn
  doc s := .list [.ws s.s0, .ws s.s1, .ws s.s2, s.shut.doc, s.cur.doc]
  build o vs ps := do
    let x := P.x vs.length; let files := (List.range (x - two.toNat)).map (setOf P two vs)
    let roots := files.map (fileRoot o P)
    let rs ← (ps.zipIdx.flatMap fun (p, i) => if p.1 then (reads two p.2.2.toNat x).map fun w => (i, p.2, w) else []).mapM
      fun (i, p, w) => gapRead o P two files roots i p.1 p.2.toNat w
    guard (rs.length ≤ K)
    let z := zero o
    pure (rs ++ .replicate (K - rs.length)
      ⟨[z, z, z], [], .replicate (3 + P.C) false, .replicate (P.dF + (P.dH - P.lgE)) (false, z)⟩)
  start := !two || P.lag == 0
  asks := reads two
  store o vs := let files := (List.range (P.x vs.length - two.toNat)).map (setOf P two vs)
    files.zipIdx.flatMap fun (l, w) => (gaps o (sortW o l)).zipIdx.map fun (g, j) => (w, g.1 :: g.2 ::
      (pathOf o DomainTagNumber.hn P.dF (gapLeaves o l) j ++ pathOf o DomainTagNumber.hn (P.dH - P.lgE) (files.map (fileRoot o P)) w).map (·.2))
  pub o vs j := if two.toNat ≤ j then [fileRoot o P (setOf P two vs (j - two.toNat))] else []
/-- The ideal signature box: R reports (au, msg), the circuit checks nothing. -/
def box : Auth where
  shape := []
  met _ _ _ _ := []
  ports _ au msg _ := [(au, msg)]
  au o sd := o.H 0 [o.H DomainTagNumber.key [sd]]
  sign _ _ _ := []
end LedgerRules.ChainCircuits

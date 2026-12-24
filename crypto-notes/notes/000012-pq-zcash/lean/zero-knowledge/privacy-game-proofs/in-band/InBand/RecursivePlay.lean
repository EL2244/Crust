import InBand.RecursiveScheme
import InBand.ListsSlotsBooks
/-! The game of side s on terms. It answers from public data, and stops with the output t where a test on secret
nodes says that the real wallets might answer otherwise. The counters Q and Z of the theorem are those of this play. -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable (P : Params) (S : PrunedLedger.Scheme Nat) (R : Pubr) {U : Nat}
local notation "G" => sig U
structure NT (U : Nat) where (a : Fin U) (k : Nat) (N : Note T)
/-- pend: approved plans; plans: those seen or named, with order and mask decoded -/
structure Hon (U : Nat) where (pend plans : List (Nat × Entry U T)) (notes : List (Hd × NT U))
/-- public: notes given, forms shown, the box -/
structure Aux where (gv : List (Nat × Note Nat)) (ups : List (Frm × Form)) (B : Box) (enc : List Ct)
/-- each output but an open void has a cell -/
abbrev Roomy (p : Side G) : Prop := ∀ o ∈ p.outs.zipIdx, o.2 < p.memo.length ∨ o.1.2.1 = false ∧ ∀ a ∈ o.1.2.2.1.getLeft?, pkOf a = 0
def roomy : Ins G → Bool | .pay _ p .. => Roomy p | _ => true
def Xr : Query G → Bool | .seen i _ => ∀ d, roomy (i d) | .unseen _ i => roomy i | _ => true
def X (C : Pub G) (q : Query G) : Bool := Xs P [0, 1, 2] C q && (Xh P R C q && (shared C q && Xr q))
def texts (p : Side G) : List Nat := (List.range p.memo.length).map ((p.outs.map (p.txt ·.1)).getD · 0)
def oi (p : Side G) (j : Nat) : Nat := (p.outs.map (·.1)).idxOf j
def full (p : Side G) (j : Nat) : Bool := (p.opn j).any (pkOf ·.1 ≠ 0)
/-- the cells in the order of drawing: open outputs by place (l lists the slots by place), then the others -/
def ord (p : Side G) (c : Nat) (l : List Nat) : List Nat :=
  (l.filter (full p)).map (oi p) ++ (List.range c).filter (· ∉ (l.filter (full p)).map (oi p))
def Hon.cells (h : Hon U) : List (Nat × Nat) := h.pend.flatMap fun x => (List.range x.2.q.text.length).map (x.1, ·)
/-- the slots of the actions of the request -/
def sl (p : Side G) : List Nat := (p.slots.zipIdx.filterMap fun x => x.1.in?.map fun _ => x.2) ++ p.outs.map (·.1)
def adrs (K : Book G) (w : Fin U) : List (Nat ⊕ Nat) := (K.adr.filter (·.2 = w)).map (·.1)
abbrev Shape (p : Side G) : Prop := (1 ≤ p.slots.length ∧ p.slots.length ≤ P.nmax ∧ p.v.natAbs ≤ P.M) ∧
  R.pay p.v p.info p.memo ∧ ∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ P.M
def keysOf (n : Nat) : List Key := (List.range ((n + P.C - 1) / P.C)).map .A ++
  (List.range n).map (.tg · false) ++ (List.range n).map (.tg · true) ++ [.cms]
def formOf (p : Side G) (y : Frm) (ℓ : Nat) (wd : Key → Nat) : Form :=
  ⟨⟨p.slots.length, p.v, p.info.1, p.info.2, p.memo,
    (List.range ((p.slots.length + P.C - 1) / P.C)).map fun j => wd (.A j)⟩, ℓ, y.e,
    (List.range p.slots.length).map fun q => (wd (.tg q false), wd (.tg q true)), y.f, wd .cms⟩
inductive Sym (U : Nat) | lab (x : Thing (sig U) × Nat) | rc (x : Thing (sig U) × Nat) (a v : Nat) | A (u j : Nat) | chg (u f : Nat)
  | nm (k i j : Nat)
  deriving DecidableEq
/-- what the words of the forms vs stand for on side s, slot by slot -/
def labels (s : Bool) (H : Hist G) (vs : List Frm) : List (Sym U) := vs.flatMap fun y =>
  (H.pays.lookup y.u).toList.flatMap fun p => ((List.range (p false).slots.length).flatMap fun j =>
    [.lab (lab ((p s).name y.u j) y.e 0), .lab (lab ((p s).name y.u j) y.e 1)]) ++ [.chg y.u y.f]
/-- no word repeats among vs, or in a shown form that zs hold -/
abbrev Clear (s : Bool) (H : Hist G) (a : Aux) (vs : List Frm) (zs : List Form) : Prop :=
  (labels s H vs).Nodup ∧ ∀ r ∈ a.ups, holds zs r.2 → ∀ x ∈ labels s H [r.1], x ∉ labels s H vs
/-- the payments that a Build names at once, whether or not it fails -/
def early (C : Pub G) (q : Query G) : List (Nat × (Bool → Side G)) := match q with
  | .build .. => if ∀ x ∈ C.news q, ∀ d, Shape P R (x.2 d) then C.news q else [] | _ => []
def NT.nf (x : NT U) (f : Nat) : Id U := .nf x.a x.k x.N.rcm x.N.ψ f
def Hon.key (h : Hon U) : Thing G → Option (NT U)
  | .note x => h.notes.lookup x | .decoy w d => some ⟨w, 0, ⟨.w 0, 0, .w 0, .w d⟩⟩ | .out .. => none
def lands (C : Pub G) (a : Aux) (b : List Form) : List (Nat × Nat) :=
  (((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)).filterMap fun u =>
    (a.ups.find? fun x => x.1.u = u && holds b x.2).map fun x => (u, x.1.f)
def boxOf (Y : Form) (an tx : Nat) : Box :=
  ⟨(List.range Y.eff.c).map (Y.inst P an), sgn Y :: (List.range Y.eff.c).map fun j => (Y.eff.a j, j, tx)⟩
def txT (Y : Form) : T := .h .tx (Y.eff.args.map .w)
def heldT (B : Box) (ch : Chain) (Y : Form) : M (Bool × Nat) := do
  let an ← shw (anchorT P (ch.take Y.ℓ))
  let tx ← shw (txT Y)
  return (decide ((∀ j < Y.eff.c, Y.inst P an j ∈ B.v ∧ (Y.eff.a j, j, tx) ∈ B.s) ∧ sgn Y ∈ B.s), tx)
def validT (B : Box) (ch : Chain) : M Bool := do
  let a ← each (fun x : Nat × Form => heldT P B ch x.2) (forms ch)
  return Rules P ch ∧ a.all (·.1) ∧ N6 ch ∧ R.node ch (a.map (·.2))
variable (s t : Bool) (E : Env U T)
/-- no nullifier of x is 0 or on the chain -/
def unspentT (ch : Chain) (x : NT U) : M Bool := do
  return !(← each (fun f => memT (tm P E (x.nf f)) ((0 :: ch.flatten.flatMap Form.shows).map .w))
    (List.range (ep P ch.length + 1))).any id
def otherT (x y : Hd × NT U) : M Bool := do
  let a ← eqT x.2.N.rcm y.2.N.rcm
  let b ← eqT x.2.N.ψ y.2.N.ψ
  return x.1 = y.1 || !(x.2.a = y.2.a && x.2.k = y.2.k && a && b)
/-- new notes enter: none is spent, none has the key of another note -/
def enter (ch : Chain) (h : Hon U) (new : List (Hd × NT U)) : M (Hon U) := do
  needAll t (unspentT P E ch ·.2) new
  needAll t (fun x : (Hd × NT U) × (Hd × NT U) => otherT x.1 x.2) (new ×ˢ (h.notes ++ new))
  return { h with notes := h.notes ++ new }
def adrT (K : Book G) (a : Nat ⊕ Nat) : T :=
  a.elim (.w <| pkOf ·) fun _ => (K.adr.lookup a).elim (.w 0) fun w => tm P E (.pk w ((adrs K w).idxOf a + 1))
def entry (C : Pub G) (h : Hon U) (p : Side G) : Entry U T :=
  let g := (p.rest (C.K s) 0).toNat
  ⟨p.w, ⟨p.ins.filterMap fun x => (h.notes.lookup x).map fun y => (y.k, y.N),
    p.outs.map fun o => (adrT P E (C.K s) o.2.2.1, o.2.2.2), (Payee.addr p.w 0).get E, g, g, p.v, p.info.1, p.info.2,
    lastEp P R p.info C.L.length, texts p⟩, E.z C.t, fun _ => 0⟩
def freeT (L : Chain) (e : Entry U T) : M Unit :=
  needAll t (fun x : Nat × Note T => unspentT P E (fullChain P L) ⟨e.a, x.1, x.2⟩) e.q.ins
abbrev nmT (k i j : Nat) : T := tm P E (.r (seed U k i j))
/-- cells differ from one another and from A's -/
def apartT (en : List Ct) (l : List (Nat × Nat)) : M Unit := do
  needAll t (fun x : (Nat × Nat) × Nat × Nat => do
    return x.1 = x.2 || !(← eqT (nmT P E 2 x.1.1 x.1.2) (nmT P E 2 x.2.1 x.2.2))) (l ×ˢ l)
  needAll t (fun x : Nat × Nat => do return !(← memT (nmT P E 2 x.1 x.2) ((0 :: en.map (·.c)).map .w))) l
/-- what an instruction does unseen -/
def execT (en : List Ct) (C : Pub G) (h : Hon U) : Ins G → M (Hon U)
  | .addr w => do
    needAll t (fun k => do return !(← eqT (tm P E (.pk w k)) (tm P E (.pk w ((adrs (C.K s) w).length + 1)))))
      (List.range ((adrs (C.K s) w).length + 1))
    return h
  | .pay u p .. => if Shape P R p then do
      freeT P t E C.L (entry P R s E C h p)
      apartT P t E en (Hon.cells { h with pend := h.pend ++ [(u, entry P R s E C h p)] })
      return { h with pend := h.pend ++ [(u, entry P R s E C h p)] }
    else pure h
  | .redo u r _ => (h.pend.lookup u).elim (pure h) fun e => do
      need t (min (r / P.E) (2 ^ P.d') ≤ e.q.eb); freeT P t E C.L e; return h
  | _ => pure h
def nameT : List (Nat × (Bool → Side G)) → Hon U → M (Hon U)
  | [], h => pure h
  | x :: l, h => do
    let e ← got t (h.pend.lookup x.1)
    let mask ← dec (e.co E 7 0)
    let c ← each (fun j => dec (e.co E 0 ((sl (x.2 s)).idxOf j))) (List.range (x.2 false).slots.length)
    nameT l { h with plans := h.plans ++ [(x.1, { e with dec := decT mask ((sl (x.2 s)).map (c.getD · 0)) })] }
def actAt (e : Entry U T) (q : Nat) : Nat := ((e.ord E).map (·.2)).getD q 0
def cellsT (u : Nat) (p : Bool → Side G) (e : Entry U T) : M (List Nat) :=
  each (fun j => shw (nmT P E 2 u ((ord (p s) (p false).memo.length ((e.ord E).map fun z => (sl (p s)).getD z.2 0)).getD j 0)))
    (List.range (p false).memo.length)
def showT (H : Hist G) (L : Chain) (h : Hon U) (ℓ : Nat) (y : Frm) : M (Form × Box) := do
  let p ← got t (H.pays.lookup y.u)
  let e ← got t (h.plans.lookup y.u)
  let vs ← each (fun κ => shw (tm P E (rid E e y.e y.f κ))) (keysOf P (p false).slots.length)
  let cs ← cellsT P s E y.u p e
  let Y := formOf P { p false with memo := srt cs } y ℓ fun κ => (((keysOf P (p false).slots.length).zip vs).lookup κ).getD 0
  let an ← shw (anchorT P ((fullChain P L).take ℓ))
  let tx ← shw (txT Y)
  return (Y, boxOf P Y an tx)
/-- place, address and value of the open outputs, by place -/
def opens (p : Side G) (e : Entry U T) : List (Nat × Nat × Nat) :=
  (List.range p.slots.length).filterMap fun q => (p.opn ((sl p).getD (actAt E e q) 0)).map (q, ·)
def openT (H : Hist G) (h : Hon U) (u : Nat) : M (List (Nat × (Nat × Nat) × Opn)) := do
  let p ← got t (H.pays.lookup u)
  let e ← got t (h.plans.lookup u)
  let _ ← each (fun o : Nat × Nat × Nat => shw (tm P E (rid E e 0 0 (.tg o.1 false)))) (opens E (p s) e)
  let ψ ← each (fun o : Nat × Nat × Nat => shw (tm P E (rid E e 0 0 (.tg o.1 true)))) (opens E (p s) e)
  let rc ← each (fun o : Nat × Nat × Nat => shw (e.co E 3 (actAt E e o.1))) (opens E (p s) e)
  let cs ← cellsT P s E u p e
  return ((opens E (p s) e).zip (ψ.zip rc)).map fun o => (u, o.1.2, some (⟨pkOf o.1.2.1, o.1.2.2, o.2.1, o.2.2⟩,
    if pkOf o.1.2.1 = 0 then 0 else (p s).txt ((sl (p s)).getD (actAt E e o.1.1) 0)),
    if pkOf o.1.2.1 = 0 then 0 else cs.getD (((opens E (p s) e).filter (pkOf ·.2.1 ≠ 0)).idxOf o.1) 0)
/-- the cm of the open outputs of u -/
def cmsT (H : Hist G) (h : Hon U) (u : Nat) : M (List Nat) := do
  let p ← got t (H.pays.lookup u)
  let e ← got t (h.plans.lookup u)
  each (fun o : Nat × Nat × Nat => shw (tm P E (rid E e 0 0 (.tg o.1 false)))) (opens E (p s) e)
/-- a form less pairs, change and anchor, with its tx -/
def effT (H : Hist G) (h : Hon U) (y : Frm) : M (Form × Nat) := do
  let p ← got t (H.pays.lookup y.u)
  let e ← got t (h.plans.lookup y.u)
  let l ← each (fun j => shw (tm P E (.A e j))) (List.range (((p false).slots.length + P.C - 1) / P.C))
  let cs ← cellsT P s E y.u p e
  let Y : Form := ⟨{ (formOf P (p false) y 0 fun _ => 0).eff with A := l, memo := srt cs }, 0, y.e, [], y.f, 0⟩
  return (Y, ← shw (txT Y))
/-- names, the forms vs (at chain length ℓ) and openings are shown; out makes the string that A gets -/
def revealT (C : Pub G) (q : Query G) (ℓ : Nat) (vs : List Frm) (out : List Form → Option (Form ⊕ Multiset Form))
    (tst : List Form → Bool) (h : Hon U) (a : Aux) : M (Ans G × Hon U × Aux) :=
  if ∀ y ∈ C.vers false q, ∀ p ∈ (C.add P.E q).pays.lookup y.u, Shape P R (p s) then do
    let h ← nameT s t E (C.news q) h
    let ys ← each (showT P s t E (C.add P.E q) C.L h ℓ) vs
    need t (tst (ys.map (·.1)))
    let os ← each (openT P s t E (C.add P.E q) h) ((C.vers false q).map (·.u))
    return (.sent [] (out (ys.map (·.1))) os.flatten false, h,
      ⟨a.gv, a.ups ++ vs.zip (ys.map (·.1)), ⟨ys.flatMap (·.2.v) ++ a.B.v, ys.flatMap (·.2.s) ++ a.B.s⟩, a.enc⟩)
  else pure (.fail, h, a)
def madeT (K : Book G) (h : Hon U) (u f : Nat) (p : Side G) : List (Hd × NT U) :=
  (h.plans.lookup u).toList.flatMap fun e => (.rest u, ⟨p.w, 0, e.change P E f⟩) ::
    (p.outs.zipIdx.filter (·.1.2.1)).filterMap fun o => (K.adr.lookup o.1.2.2.1).map fun w =>
      (.slot u o.1.1, ⟨w, (adrs K w).idxOf o.1.2.2.1 + 1, (e.out E o.2).getD .zero⟩)
def seenT (C : Pub G) (q : Query G) (h : Hon U) (a : Aux) : Ins G → M (Ans G × Hon U × Aux)
  | .addr w => do
    let j ← shw (nmT P E 0 C.t 0)
    let k ← shw (nmT P E 1 w (j % 8))
    let v ← shw (tm P E (.pk w ((adrs (C.K s) w).length + 1)))
    need t (∀ x ∈ (C.K s).adr, ∀ b ∈ x.1.getLeft?, pkOf b ≠ v)
    return (.addr (adr v k), h, a)
  | .wake _ => pure (.sent [] none 0 false, h, a)
  | .ask lo hi x => do
    let y ← got t (h.key x)
    let vs ← each (fun f => shw (tm P E (y.nf f))) (List.range' lo (hi - lo))
    return (.sent [(List.range' lo (hi - lo)).zip vs] none 0 false, h, a)
  | .pay _ _ r _ | .redo _ r _ =>
    revealT P R s t E C q (P.L + 1 + r) ((C.vers false q).map (·.form P.E)) (·.head?.map .inl) (fun _ => true) h a
def giveT (C : Pub G) (h : Hon U) (a : Aux) (v : Nat) (x : Note Nat) : M (Ans G × Hon U × Aux) := do
  let κ ← (Play.ask .own [x.rcm, x.pk] : M Nat)
  let c ← (Play.ask .cm [κ, x.ψ, x.v] : M Nat)
  if x.pk = pkOf v ∧ x.v ≤ P.M ∧ Leaf (fullChain P C.L) c ∧ ∀ y ∈ a.gv, (y.2.pk, y.2.rcm, y.2.ψ) ≠ (x.pk, x.rcm, x.ψ) then
    let h ← enter P t E (fullChain P C.L) h (((C.K s).adr.lookup (.inl v)).toList.map fun w =>
      (.given C.t, ⟨w, (adrs (C.K s) w).idxOf (.inl v) + 1, x.map .w⟩))
    return (.took x.v (born (fullChain P C.L) c - P.L), h, { a with gv := a.gv ++ [(C.t, x)] })
  else return (.fail, h, a)
/-- if cell x is c, its note is foreign, not on L, or taken -/
def deadT (C : Pub G) (h : Hon U) (v c : Nat) (x : Nat × Nat) : M Bool := do
  if ← eqT (nmT P E 2 x.1 x.2) (.w c) then (h.plans.lookup x.1).elim (pure false) fun e => (e.out E x.2).elim (pure true) fun N => do
    let b ← eqT N.pk (.w (pkOf v))
    let b' ← memT (cmT N) ((C.L.flatMap leaves).map .w)
    let l ← each (fun y : Hd × NT U => do
      return (C.K s).adr.lookup (.inl v) = some y.2.a &&
        (← eqT y.2.N.pk N.pk) && (← eqT y.2.N.rcm N.rcm) && (← eqT y.2.N.ψ N.ψ)) h.notes
    return !b || !b' || l.any id
  else pure true
def known (en : List Ct) (os : List (Nat × (Nat × Nat) × Opn)) : List Ct :=
  en ++ os.filterMap fun o => if pkOf o.2.1.1 = 0 then none else o.2.2.1.map fun y => ⟨o.2.2.2, ekOf o.2.1.1, y.1, y.2⟩
/-- if cell x is c, it is a filler, a void, or under a key of a wallet, which is not k -/
def lockT (C : Pub G) (k c : Nat) (x : Nat × Nat) : M Bool := do
  if ← eqT (nmT P E 2 x.1 x.2) (.w c) then
    (C.pays.lookup x.1).elim (pure false) fun p => (p s).outs[x.2]?.elim (pure true) fun o =>
      if o.2.2.1.getLeft?.any (pkOf · = 0) then pure true else ((C.K s).adr.lookup o.2.2.1).elim (pure false) fun w => do
        return !(← each (fun i => eqT (nmT P E 1 w i) (.w k)) (List.range 8)).any id
  else pure true
def opnT (C : Pub G) (h : Hon U) (a : Aux) (d c : Nat) : M Nat := do
  let os ← each (openT P s t E C.toHist h) (C.pays.map (·.1))
  let k ← (Play.ask .key [d, 5] : M Nat)
  ((known a.enc os.flatten).find? (·.c = c)).elim (do needAll t (lockT P s E C k c) h.cells; return 0) fun z => pure (rd k z)
def stepT (rq : Nat → Option (List (Nat × Nat))) (C : Pub G) (h : Hon U) (a : Aux) (q : Query G) : M (Ans G × Hon U × Aux) := match q with
  | .seen i _ => do seenT P R s t E C q (← execT P R s t E a.enc C h (i s)) a (i s)
  | .unseen d i => do return (.sent [] none 0 false, ← if d = s then execT P R s t E a.enc C h i else pure h, a)
  | .build k x _ => if k = .none then revealT P R s t E C q 0 [] (fun _ => none) (fun _ => true) h a else do
    let ss := (x false).filterMap (·.getLeft?); let vs := (C.vers false q).map (·.form P.E); let zs := others k C.L ss
    let v ← each (heldT P a.B (fullChain P C.L)) zs
    let an ← shw (anchorT P ((fullChain P C.L).take (top P R C.L)))
    let es ← each (effT P s t E C.toHist h) (vs.filter (·.u ∈ C.pays.map (·.1)))
    let ms ← each (cmsT P s t E C.toHist h) (((C.vers false q).map (·.u)).filter (· ∈ C.pays.map (·.1)))
    if (∀ y ∈ C.vers false q, ∀ p ∈ (C.add P.E q).pays.lookup y.u, Shape P R (p s)) ∧ Clear s (C.add P.E q) a vs zs ∧
      R.build k C.L (zs.zip (v.map (·.2))) es ∧ (∀ Z ∈ zs, N1 P Z) ∧ v.all (·.1) ∧ ∀ m ∈ ms.flatten, m ∉ words zs then
      revealT P R s t E C q (top P R C.L) vs
        (fun ys => some (.inr (ss.map ({ · with ℓ := top P R C.L }) ++ ys : List Form))) (Apart · zs) h
        { a with B := ⟨ss.flatMap (insts P an) ++ a.B.v, a.B.s⟩ }
    else pure (.fail, h, a)
  | .hear x y => do
    let vs ← each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) y.1
    return (.sent [] none 0 ((rq x).any (R.hear · y.2 vs C.L)), h, a)
  | .give v x => do
    let os ← each (openT P s t E C.toHist h) (C.pays.map (·.1))
    if x.1.isSome ∨ x.2 ∉ C.L.flatten.flatMap (·.eff.memo) then pure (.fail, h, a) else
    ((known a.enc os.flatten).find? (·.c = x.2)).elim (do needAll t (deadT P s E C h v x.2) h.cells; return (.fail, h, a))
      fun z => if z.ek = ekOf v then giveT P s t E C h a v z.N else pure (.fail, h, a)
  | .block b => do
    if ← validT P R a.B (fullChain P (C.L ++ [b])) then
      let new := (lands C a b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT P E (C.K s) h x.1 x.2 (p s)
      needAll t (fun x : Hd × NT U => do return !(← memT (cmT x.2.N) ((C.L.flatMap leaves).map .w))) new
      let h ← enter P t E (fullChain P (C.L ++ [b])) h new
      return (.joined (lands C a b), h, a)
    else return (.fail, h, a)
def callT (L : Chain) (B : Box) : Own → M (Nat × Box)
  | .ask c => do return (← (Play.ask c.1 c.2 : M Nat), B)
  | .boxV x w D => do return (0, B.addV P (← askAll D) x w D)
  | .boxS x w D => do return (0, B.addS P S (← askAll D) x w D)
  | .lift x ℓ ℓ' => do
    let an ← shw (anchorT P ((fullChain P L).take ℓ))
    let an' ← shw (anchorT P ((fullChain P L).take ℓ'))
    return (0, if x ∈ B.v ∧ x.an = an ∧ ℓ ≤ ℓ' then ⟨{ x with an := an' } :: B.v, B.s⟩ else B)
  | .enc .. | .dec .. => pure (0, B)
  | .free x ss D => do
    let vs ← each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D
    return (0, if x.outs ⊆ vs then ⟨x :: B.v, ss.map (x.A, ·) ++ B.s⟩ else B)
def req : Ans G → Option (List (Nat × Nat)) | .sent l .. => l.head? | _ => none
/-- rq: the request shown in each session; ps: the payments seen or named in the game; C names more -/
def gameT : Adv G → (Nat → Option (List (Nat × Nat))) → List (Nat × (Bool → Side G)) → Pub G → Hon U → Aux → Play Tag
  | .out b, _, _, _, _, _ => .ret b
  | .call (.enc e r N x) k, rq, ps, C, h, a => .ask .pub [e, r, N.pk, N.v, N.ψ, N.rcm, x] fun c =>
      apartT P t E (a.enc ++ [⟨c, e, N, x⟩]) h.cells fun _ => gameT (k (c, mb a.B)) rq ps C h { a with enc := a.enc ++ [⟨c, e, N, x⟩] }
  | .call (.dec d c) k, rq, ps, C, h, a => opnT P s t E C h a d c fun g => gameT (k (g, mb a.B)) rq ps C h a
  | .call c k, rq, ps, C, h, a => callT P S C.L a.B c fun r => gameT (k (r.1, mb r.2)) rq ps C h { a with B := r.2 }
  | .query q k, rq, ps, C, h, a => if (C.real ps).allows P.E P.M (X P R) q then nameT s t E (early P R C q) h fun h =>
      stepT P R s t E rq (C.real (C.pays ++ early P R C q)) h a q fun r => gameT (k r.1) (Function.update rq C.t (req r.1))
        ((C.real ps).after P.E q r.1).pays ((C.real (C.pays ++ early P R C q)).after P.E q r.1) r.2.1 r.2.2
    else gameT (k .refused) rq ps (C.after P.E q .refused) h a
def playT (A : Adv G) : Play Tag :=
  each (fun a => dec (sigKey .h (.atom (2 * a)))) (List.range U) fun rs =>
    gameT P S R s t (envT S rs) A (fun _ => none) [] .init ⟨[], [], []⟩ ⟨[], [], ⟨[], []⟩, []⟩
end PrivacyGame.Recursive

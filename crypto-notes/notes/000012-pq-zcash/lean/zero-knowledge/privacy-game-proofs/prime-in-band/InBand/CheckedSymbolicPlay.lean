import InBand.CheckedDesign
import InBand.RepeatPattern
/-! The game of side s on terms, with stops; nodes; slots. -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable (P : Par) {U : Nat}
local notation "G" => sig U
/-! The challenger's books with forms by index -/
def shown (C : Pub G) (q : Query G) : List Frm := match q with | .build .none .. => [] | _ => (C.vers false q).map (form P)
def add (C : Pub G) (q : Query G) : Hist G := { C.add P.E q with forms := C.forms ++ shown P C q }
theorem le_add (C : Pub G) (q) : C.toHist.Le (add P C q) := ⟨List.prefix_append .., List.subset_append_left .., List.subset_append_left ..⟩
def nextF (F : List Frm) (C : Pub G) (q : Query G) (a : Ans G) : List Frm := match q, a with
  | .seen .., .sent .. | .build .., .sent .. => F ++ shown P C q | _, _ => F
def book (C : Pub G) (q : Query G) (a : Ans G) : Pub G := { C.book P.E q a with forms := nextF P C.forms C q a }
def after (C : Pub G) (q : Query G) (a : Ans G) : Pub G := { book P C q a with t := C.t + 1 }
def PLag (C : Pub G) (q : Query G) : Bool :=
  (∀ y ∈ C.vers false q, ∃ p ∈ (add P C q).pays.lookup y.u, (p false).common = (p true).common) && match q with
  | .seen i _ => (i false).common = (i true).common
  | .build k .. => k ≠ .none → ((C.vers false q).map (form P)).Perm ((C.vers true q).map (form P))
  | _ => true
def allows (C : Pub G) (q : Query G) : Bool := inBand q && Keys C q && Both serves C q && PLag P C q && match q with
  | .seen i β => (∀ d, (C.K d).ok P.M C.L.length (i d)) ∧ ((i false).common.length = 1 ∨ J (add P C q) β)
  | .unseen d i => (C.K d).ok P.M C.L.length i | .build _ _ β => J (add P C q) β
  | .give a _ => ∀ d, ((C.K d).adr.lookup (.inl a)).isSome | _ => true
abbrev sT (a : Fin U) : T := .atom (2 * a)
abbrev Rt := Nat × Option Nat
def zT : Rt → T | (t, none) => .atom (2 * t + 1) | (t, some a) => root .h (.atom (2 * a)) (coin .h (.atom (2 * t + 1)) 3 0)
def tagOf : Bool → Tag | true => .pad | false => .cm
inductive Id (U : Nat) | co (t : Rt) (r i : Nat) | pk (a : Fin U) (k : Nat) | nf (a : Fin U) (k : Nat) (ψ id : T) (f : Nat)
  | nt (g : Bool) (t : Rt) (i : Nat) (o : T × Nat) (y : T) (x : Nat) | rk (t : Rt) (info : List Nat) (l : List (Row T)) (j : Nat)
  | fw (t : Rt) (info : List Nat) (l : List (Row T)) (j : Nat) | ch (t : Rt) (e : Nat) (o : T × Nat) (y : T)
  | ek (a : Fin U) (k : Nat) | ce (t : Rt) (i : Nat) (o x : T × Nat) (y : T)
def tm : Id U → T
  | .co t r i => coin .h (zT t) r i | .pk a k => pk .h a (sT a) k | .nf a k ψ id f => .h .nf [mk .h ψ (nk .h (sT a) k) id, .w f]
  | .nt g t i o y x => hn .h (tagOf g) (fin .h x (mint .h (zT t) y i o))
  | .ch t e o y => hn .h .cm ⟨o.1, o.2, y, .h .cg [.h .fr [zT t], .w e]⟩
  | .rk t info l j => rkAt .h (zT t) info l j | .fw t info l j => fwAt .h (zT t) info l j
  | .ek a k => ek .h (sT a) k | .ce t i o x y => .h .cell (plain (mint .h (zT t) y i o) (coin .h (zT t) 2 i) x)
structure NT (U : Nat) where (a : Fin U) (k : Nat) (N : Note T) (id : T) (lo b : Nat)
/-- a plan; c holds the names, by action, once it is seen or named -/
structure TE (U : Nat) where
  (t : Rt) (ins : List (NT U)) (outs eks : List (T × Nat)) (a : Fin U) (w : Nat) (v : Int) (info memo c : List Nat) (em fc sg : Option Nat)
structure Hon (U : Nat) where (pend plans : List (Nat × TE U)) (notes : List (Hd × NT U))
structure Aux where
  (gv : List ((Nat × Nat) × Note Nat × Nat)) (ups : List (Frm × Body)) (asked : List (Nat × List (Nat × Nat))) (B : Multiset Obj)
  (ow : List (Nat × Nat))   -- the words of opened outputs, by payment
  (ot me : Tab) (pt : List (Nat × Option (List Nat))) (sg : List (Nat × Nat))   -- open cells; memos; the table as A knows it
inductive Sym (U : Nat) | lab (x : Thing (sig U) × Nat) | rc (x : Thing (sig U) × Nat) (o : (Ad × Nat) × Nat) (b : Bool) (q : Nat)
  | A (u q : Nat) | chg (y : Frm) | fw (u : Nat) | cel (x : Thing (sig U) × Nat) | fil (u m : Nat) | X (u : Nat) (c : Option Bool) deriving DecidableEq
def ny (y : Frm) : Frm := ⟨y.u, me y.e, 0⟩
def sl (p : Side G) : List Nat := (p.slots.zipIdx.filterMap fun x => x.1.in?.map fun _ => x.2) ++ p.outs.map (·.1)
abbrev Shape (K : Book G) (p : Side G) : Prop := (p.slots.length < P.nmax ∧ p.memo.length = cnt (p.slots.length + 1) p.info ∧ p.v.natAbs ≤ P.M ∧
    serves p.w (K.owners p.ins) p.info) ∧
  ∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ P.M
def keysOf (n : Nat) : List Key :=
  (List.range n).map .A ++ (List.range n).map (.tg · false) ++ (List.range n).map (.tg · true) ++ [.chg, .fw, .X none, .X false, .X true]
def NT.nf (x : NT U) (f : Nat) : Id U := .nf x.a x.k x.N.rcm x.id f
def TE.I (e : TE U) : List (Row T) := e.ins.map fun x => ⟨x.a, 0, avk .h x.a (sT x.a), ak .h x.a (sT x.a) x.k, x.id, x.N⟩
def TE.π (e : TE U) : T := payer .h (zT (e.t.1, none)) e.I e.a (sT e.a) e.info
def TE.fm (e : TE U) : Nat := e.fc.getD 0
def TE.rows (e : TE U) : List (Row T) := PrimeChecked.rows .h (zT e.t) e.I e.outs e.a e.π (tm (.pk e.a 0), e.fm) e.em e.fm fun k => (e.eks.getD k (.w 0, 0)).2
def TE.rk (e : TE U) (j : Nat) : Id U := .rk e.t e.info e.rows j
def TE.fw (e : TE U) : Id U := .fw e.t e.info e.rows (e.rows.length - 1)
def TE.ψ (e : TE U) (k : Nat) : T := ((List.range (e.ins.length + e.outs.length)).map (tm <| e.rk ·)).getD (e.ins.length + k) (.w 0)
def TE.act (e : TE U) (q : Nat) : Nat := (perm e.c).getD q 0
def TE.tx (e : TE U) : T := .w (e.sg.getD 0)
def TE.χ (e : TE U) : Bool → Nat → T | true, k => e.ψ k | false, _ => e.tx
def TE.seal (e : TE U) (g : Option Nat) : TE U := { e with sg := e.sg.or g }
def Hon.seal (h : Hon U) (l : List (Nat × Nat)) : Hon U := { h with plans := h.plans.map fun x => (x.1, x.2.seal (l.lookup x.1)) }
def TE.xo (e : TE U) : T × Nat := (tm (.pk e.a 0), e.w - e.fm)
def TE.rx (e : TE U) : Id U := .rk e.t e.info (e.rows ++ [xrow .h (zT e.t) e.a e.π e.xo]) e.rows.length
def TE.out (e : TE U) (k : Nat) : T × Nat := e.outs.getD k (.w 0, 0)
def TE.ek (e : TE U) (k : Nat) : T × Nat := e.eks.getD k (.w 0, 0)
def TE.cell (e : TE U) (k : Nat) : Id U := if k < e.outs.length then .ce e.t (k + 1) (e.out k) (e.ek k) (e.ψ k) else
  if k + 4 = e.memo.length then .co (e.t.1, none) 3 0 else .co e.t (k + 4) (worth e.memo.length (e.w - e.fm) e.fm k)
def TE.mint (e : TE U) (y : T) (k : Nat) : Note T := PrimeChecked.mint .h (zT e.t) y (k + 1) (e.out k)
def TE.note (e : TE U) (y : T) (k : Nat) : Note T := fin .h (e.ek k).2 (e.mint y k)
/-- the cells that are not opened -/
def shut (p : Side G) : List Nat := (List.range p.memo.length).filter fun k => p.outs[k]?.all (·.2.1)
def rid (e : TE U) (ep _f : Nat) : Key → Id U
  | .A q => e.rk (e.act q) | .chg => .ch e.t (me ep) (tm (.pk e.a 0), 0) e.tx | .fw => e.fw
  | .X none => e.rx | .X (some false) => .nt false e.t 0 e.xo e.tx 0 | .X (some true) => .nt true e.t 0 e.xo (tm e.rx) 0
  | .tg q b => e.ins[e.act q]?.elim (.nt b e.t (e.act q - e.ins.length + 1) (e.out (e.act q - e.ins.length))
      (e.χ b (e.act q - e.ins.length)) (e.ek (e.act q - e.ins.length)).2)
      (·.nf (ep + b.toNat))
def Hon.key (h : Hon U) : Thing G → Option (NT U)
  | .note x => h.notes.lookup x | .decoy w d => some ⟨w, 0, ⟨.w 0, 0, .w 0, .w d⟩, .w 0, 0, 0⟩ | .out .. => none
def lands (C : Pub G) (a : Aux) (b : List Body) : List (Nat × Nat) :=
  (((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)).filterMap fun u =>
    (a.ups.find? fun x => x.1.u = u && holds P b x.2).map fun x => (u, x.1.f)
def epo (a : Aux) (b : List Body) (u : Nat) : Nat := (a.ups.find? fun x => x.1.u = u && holds P b x.2).elim 0 (·.1.e)
variable (s t : Bool)
def stop {α} : M α := fun _ => .ret t
def need (c : Bool) : M Unit := if c then pure () else stop t
def needAll {α} (f : α → M Bool) (l : List α) : M Unit := do need t ((← each f l).all id)
def got {α} (x : Option α) : M α := x.elim (stop t) pure
def unspentT (L : Led) (x : NT U) : M Bool := do
  return !(← each (fun f => memT (tm (x.nf f)) ((vals L.flatten).map .w)) (List.range (P.be L.length + 2))).any id
def otherT (x : (Hd × NT U) × (Hd × NT U)) : M Bool := do
  return x.1.1 = x.2.1 || !(x.1.2.a = x.2.2.a && x.1.2.k = x.2.2.k && (← eqT x.1.2.N.rcm x.2.2.N.rcm) &&
    (← eqT x.1.2.id x.2.2.id))
def date (ε : Note T → Nat) (y : Hd × NT U) : Hd × NT U := (y.1, { y.2 with id := hn .h .cm y.2.N, b := ε y.2.N })
/-- the height of the first filing, found by tests -/
def dateT (L : Led) (y : Hd × NT U) : M (Hd × NT U) := do
  let l ← each (fun b => memT (hn .h .cm y.2.N) ((vals b).map .w)) L
  return date (fun _ => l.findIdx id + 1) y
def enter (h : Hon U) (new : List (Hd × NT U)) : M (Hon U) := do
  needAll t otherT (new ×ˢ (h.notes ++ new))
  return { h with notes := h.notes ++ new }
def freeT (L : Led) (l : List (NT U)) : M Unit := do
  needAll t (unspentT P L) l
  needAll t (fun x : (NT U × Nat) × NT U × Nat => do return x.1.2 = x.2.2 || !(← eqT (tm (x.1.1.nf 0)) (tm (x.2.1.nf 0))))
    (l.zipIdx ×ˢ l.zipIdx)
def adrT (K : Book G) (a : Ad ⊕ Nat) : T :=
  a.elim (.w ·.1) fun _ => (K.adr.lookup a).elim (.w 0) fun w => tm (.pk w ((adrs K w).idxOf a + 1))
def ekT (K : Book G) (a : Ad ⊕ Nat) : T :=
  a.elim (.w ·.2) fun _ => (K.adr.lookup a).elim (.w 0) fun w => tm (.ek w (Dial.kx ((adrs K w).idxOf a + 1)))
def entry (C : Pub G) (h : Hon U) (p : Side G) (em fc : Option Nat) : TE U := ⟨(C.t, some p.w), p.ins.filterMap (h.notes.lookup ·),
  p.outs.map fun o => (adrT (C.K s) o.2.2.1, o.2.2.2), p.outs.map fun o => (ekT (C.K s) o.2.2.1, p.txt o.1),
  p.w, (p.rest (C.K s) 0).toNat, p.v, p.info, p.memo, [], em, fc, none⟩
def execT (C : Pub G) (h : Hon U) : Ins G → M (Hon U)
  | .addr w => do
    needAll t (fun k => do return !(← eqT (tm (.pk w k)) (tm (.pk w ((adrs (C.K s) w).length + 1)))))
      (List.range ((adrs (C.K s) w).length + 1))
    return h
  | .pay u p r f => if Shape P (C.K s) p then do
      freeT P t C.L (entry s C h p (P.em p.info r) (some f)).ins
      return { h with pend := h.pend ++ [(u, entry s C h p (P.em p.info r) (some f))] }
    else pure h
  | .redo u .. => (h.pend.lookup u).elim (pure h) fun e => do freeT P t C.L e.ins; return h
  | _ => pure h
def nameT : List (Nat × (Bool → Side G)) → Hon U → M (Hon U)
  | [], h => pure h
  | x :: l, h => do
    let e ← got t (h.pend.lookup x.1)
    let c ← each (fun j => dec (tm (e.rk ((sl (x.2 s)).idxOf j)))) (List.range (x.2 false).slots.length)
    nameT l { h with plans := h.plans ++ [(x.1, { e with c := (sl (x.2 s)).map (c.getD · 0), sg := none })] }
def showT (H : Hist G) (h : Hon U) (ℓ : Nat → Nat) (y : Frm) : M Body := do
  let p ← got t (H.pays.lookup y.u)
  let e ← got t (h.plans.lookup y.u)
  let vs ← each (fun κ => shw (tm (rid e y.e y.f κ))) (keysOf (p false).slots.length)
  return body (p false).slots.length (p false).v (p false).info [] (ℓ y.e) y.f
    fun κ => (((keysOf (p false).slots.length).zip vs).lookup κ).getD 0
def opens (p : Side G) (e : TE U) : List (Nat × (Ad × Nat) × Nat) := (List.range p.slots.length).filterMap fun q =>
  (p.opn ((sl p).getD (e.act q) 0)).map (q, ·, p.txt ((sl p).getD (e.act q) 0))
abbrev Opd := List (Nat × (Ad × Nat) × Op) × List (Nat × Nat) × Tab × Nat × List Nat
def Aux.opened (a : Aux) (b : Opd) : Aux := { a with ow := a.ow ++ b.2.1, ot := a.ot ++ b.2.2.1, me := a.me ++ [b.2.2.2] }
def opd (u τ : Nat) (ol : List (Nat × (Ad × Nat) × Nat)) (ws ce fl : List Nat) (rc : List (Nat × Nat)) (ψ : List Nat) : Opd :=
  ((ol.zip (ψ.zip rc)).map fun o => (u, o.1.2.1, .inl (⟨o.1.2.1.1.1, o.1.2.1.2, τ, o.2.1⟩, o.2.2.2)), ws.map (u, ·),
    (ol.zip (ce.zip (ψ.zip rc))).map fun o => (o.2.1, [o.2.2.1, o.2.2.2.2, o.1.2.1.1.1, o.1.2.1.2, o.1.2.1.1.2, o.1.2.2]),
    u, lay (ce ++ fl))
def openT (H : Hist G) (h : Hon U) (u : Nat) : M Opd := do
  let p ← got t (H.pays.lookup u)
  let e ← got t (h.plans.lookup u)
  let cm ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (rid e 0 0 (.tg o.1 false)))) (opens (p s) e)
  let pad ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (rid e 0 0 (.tg o.1 true)))) (opens (p s) e)
  let ce ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (e.cell (e.act o.1 - e.ins.length)))) (opens (p s) e)
  let fl ← each (fun m => shw (tm (e.cell ((shut (p s)).getD m 0)))) (List.range (shut (p s)).length)
  let rc ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (rid e 0 0 (.A o.1)))) (opens (p s) e)
  let co ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (U := U) (.co e.t 2 (e.act o.1 - e.ins.length + 1)))) (opens (p s) e)
  let ψ ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (U := U) (.co e.t 1 (e.act o.1 - e.ins.length + 1)))) (opens (p s) e)
  return opd u (e.sg.getD 0) (opens (p s) e) (cm ++ pad) ce fl (rc.zip co) ψ
/-- cells, fcw and names are drawn; the txid is then a public call -/
def cellT (H : Hist G) (h : Hon U) (u : Nat) : M (Nat × Nat) := do
  let p ← got t (H.pays.lookup u)
  let e ← got t (h.plans.lookup u)
  let ce ← each (fun o : Nat × (Ad × Nat) × Nat => shw (tm (e.cell (e.act o.1 - e.ins.length)))) (opens (p s) e)
  let fl ← each (fun m => shw (tm (e.cell ((shut (p s)).getD m 0)))) (List.range (shut (p s)).length)
  let v ← each (fun κ => shw (tm (rid e 0 0 κ))) (.fw :: .X none :: (List.range (p false).slots.length).map .A)
  let τ ← (Play.ask .tx (Sg.ser ⟨v.tail.insertionSort (· ≤ ·), v.headD 0, (p false).v, (p false).info, lay (ce ++ fl)⟩) : M Nat)
  return (u, τ)
def fill (me : Tab) (x : Frm × Body) : Body := { x.2 with sg := { x.2.sg with memo := (me.lookup x.1.u).getD [] } }
def restT (C : Pub G) (q : Query G) (ℓ : Nat → Nat) (vs : List Frm) (out : List Body → Option (Body ⊕ Multiset Body))
    (xs : List Body) (ok : List Body → Bool) (h : Hon U) (a : Aux) : M (Ans G × Hon U × Aux) := do
    let ys ← each (showT t (add P C q) h ℓ) vs
    need t (ok ys)
    let os ← each (openT s t (add P C q) h) ((C.vers false q).map (·.u))
    let a := os.foldl Aux.opened a; let ys := (vs.zip ys).map (fill a.me)
    return (.sent [] (out ys) (os.flatMap (·.1)) false, h, { a with
      ups := a.ups ++ vs.zip ys, B := ((xs ++ ys).map (wd P) : List Obj) + a.B
      pt := a.pt ++ (ys.flatMap (·.sg.memo)).map (·, none) })
def revealT (C : Pub G) (q : Query G) (ℓ : Nat → Nat) (vs : List Frm) (out : List Body → Option (Body ⊕ Multiset Body))
    (xs : List Body) (ok : List Body → Bool) (h : Hon U) (a : Aux) : M (Ans G × Hon U × Aux) :=
  if ∀ y ∈ C.vers false q, ∀ p ∈ (add P C q).pays.lookup y.u, Shape P (C.K s) (p s) then do
    let h ← nameT s t (C.news q) h
    let ms ← each (cellT s t (add P C q) h) ((C.vers false q).map (·.u))
    restT P s t C q ℓ vs out xs ok (h.seal ms) { a with sg := a.sg ++ ms }
  else pure (.fail, h, a)
/-- what the values of a form stand for on side s -/
def syms (H : Hist G) (y : Frm) : List (Sym U) := (H.pays.lookup y.u).toList.flatMap fun p =>
  (.X y.u none :: (List.range (p false).slots.length).map (.A y.u)) ++ .chg (ny y) :: .X y.u false :: .X y.u true ::
  (List.range (p false).slots.length).flatMap fun j => [false, true].map fun b => .lab (lab ((p s).name y.u j) y.e b.toNat)
abbrev cf (Y : Body) := (Y.sg.fw, Y.f)
/-- the tests of Build, read from the books: strings xs, forms vs -/
abbrev Builds (H : Hist G) (L : Led) (a : Aux) (k : Kind) (xs : List Body) (vs : List Frm) : Prop :=
  ((∀ Y ∈ xs, Verifies P L a.B Y) ∧ (k = .merged → ∀ r ∈ xs.map (P.ix ·.r) ++ vs.map (·.e),
    ∀ r' ∈ xs.map (P.ix ·.r) ++ vs.map (·.e), top P L r = top P L r') ∧ ((marks xs).Nodup ∧ ((xs.map cf).Nodup ∧ (vs.map fun y => (y.u, y.f)).Nodup ∧
      ∀ r ∈ a.ups, (r.1.u, r.1.f) ∈ vs.map (fun y => (y.u, y.f)) → cf r.2 ∉ xs.map cf) ∧
    (vals xs).length + (vs.map fun y => (H.pays.lookup y.u).elim 0 fun p => 2 * (p false).slots.length + 3).sum ≤ P.cap) ∧
    (∀ x ∈ a.ow, x.1 ∈ vs.map (·.u) → x.2 ∉ marks xs) ∧
    ∀ r ∈ a.ups, ny r.1 ∈ vs.map ny → r.2.chg ∉ marks xs) ∧ (vs.flatMap (syms s H)).Nodup ∧
  ∀ r ∈ a.ups, holds P xs r.2 → ∀ x ∈ syms s H r.1, x ∉ vs.flatMap (syms s H)
def madeT (ε : Note T → Nat) (_η : Nat → Nat) (K : Book G) (h : Hon U) (u _f : Nat) (p : Side G) : List (Hd × NT U) :=
  (h.plans.lookup u).toList.flatMap fun e => date ε (.rest u, ⟨p.w, 0, fin .h 0 (mint .h (zT e.t) e.tx 0 e.xo), .w 0, 0, 0⟩) ::
    (p.outs.zipIdx.filter (·.1.2.1)).filterMap fun o => (K.adr.lookup o.1.2.2.1).map fun w =>
      date ε (.slot u o.1.1, ⟨w, (adrs K w).idxOf o.1.2.2.1 + 1, e.note e.tx o.2, .w 0, 0, 0⟩)
/-- the cells of shown payments -/
def ents (h : Hon U) (a : Aux) : List (Nat × TE U × Nat) := a.ups.flatMap fun r =>
  (h.plans.lookup r.1.u).toList.flatMap fun e => (List.range e.memo.length).map (r.1.u, e, ·)
/-- a sealed cell that lands is no cell of A and no other shown cell -/
def soleT (h : Hon U) (a : Aux) (u : Nat) (p : Side G) : M Unit := do
  let e ← got t (h.plans.lookup u)
  needAll t (fun k => do return !(← memT (tm (e.cell k)) (((a.pt.filter (·.2.isSome)).map (·.1)).map .w))) (shut p)
  needAll t (fun x : Nat × Nat × TE U × Nat => do
    return (u = x.2.1 ∧ x.1 = x.2.2.2) || !(← eqT (tm (e.cell x.1)) (tm (x.2.2.1.cell x.2.2.2)))) (shut p ×ˢ ents h a)
/-- the honest cell c holds g if it was opened; else it is a filler, or its note is not on L, or it was taken -/
def honestT (ψ : TE U → T) (L : Led) (h : Hon U) (c : Nat) (g : Option (List Nat)) (x : Nat × TE U × Nat) : M Bool := do
  let e := x.2.1; let N := e.note (ψ e) x.2.2
  let b ← eqT (tm (e.cell x.2.2)) (.w c)
  let l ← each (fun y : T × Nat => eqT y.1 (.w y.2)) ((plain (e.mint (ψ e) x.2.2) (coin .h (zT e.t) 2 (x.2.2 + 1)) (e.ek x.2.2)).zip (g.getD []))
  let o ← memT (hn .h .cm N) ((vals L.flatten).map .w)
  let d ← each (fun y : Hd × NT U => do return (← eqT y.2.N.pk N.pk) && (← eqT y.2.N.rcm N.rcm) && (← eqT (hn .h .cm y.2.N) (hn .h .cm N))) h.notes
  return !b || g.elim (e.outs.length ≤ x.2.2 || !o || d.any id) fun g => x.2.2 < e.outs.length && g.length = 6 && l.all id
def readT (ψ : Nat) (C : Pub G) (h : Hon U) (a : Aux) (v : Ad) (x : Op) : M (Option (List Nat)) :=
  match x.getRight?.bind fun y => if y.1 ∈ C.L.flatten.map (·.sg) then y.1.memo[y.2]? else none with
  | none => pure none
  | some c => match a.pt.lookup c with
    | some none => do
      needAll t (honestT (fun _ => .w ψ) C.L h c (a.ot.lookup c)) ((ents h a).filter (·.1 ∈ C.pays.map (·.1)))
      needAll t (fun y : Hd × NT U => do return ((C.K s).adr.lookup (.inl v) = some y.2.a ∧
        y.2.k = (adrs (C.K s) y.2.a).idxOf (.inl v) + 1) || !(← eqT (tm (.pk y.2.a y.2.k)) (.w v.1))) h.notes
      return a.ot.lookup c
    | some (some g) => pure g | none => pure none
/-- the unopened cell c is a filler, or is under a key of a wallet, which is not k -/
def lockT (C : Pub G) (c k : Nat) (g : Bool) (x : Nat × TE U × Nat) : M Bool := do
  let b ← eqT (tm (x.2.1.cell x.2.2)) (.w c)
  let d ← ((C.pays.lookup x.1).bind fun p => (p s).outs[x.2.2]?.bind fun o => ((C.K s).adr.lookup o.2.2.1).map (o.2.2.1, ·)).elim
    (pure true) fun y => eqT (tm (.ek y.2 (Dial.kx ((adrs (C.K s) y.2).idxOf y.1 + 1)))) (.w k)
  return !b || g || x.2.1.outs.length ≤ x.2.2 || !d
def decT (C : Pub G) (h : Hon U) (a : Aux) (k c : Nat) : M (Option (List Nat)) :=
  if a.pt.lookup c = some none then do
    needAll t (honestT TE.tx C.L h c (a.ot.lookup c)) (ents h a)
    needAll t (lockT s C c k (a.ot.lookup c).isSome) (ents h a)
    return a.ot.lookup c
  else pure (a.pt.lookup c).join
def giveT (C : Pub G) (h : Hon U) (a : Aux) (v : Ad) (x : Note Nat) : M (Ans G × Hon U × Aux) := do
  let c ← (Play.ask .cm [x.rcm, x.pk, x.v, x.ψ] : M Nat)
  if x.pk = v.1 ∧ x.v ≤ P.M ∧ born C.L c ≤ C.L.length ∧
      ∀ y ∈ a.gv, (y.2.1.pk, y.1.2, y.2.1.rcm, y.2.2) ≠ (x.pk, v.2, x.rcm, c) then
    let h ← enter t h (((C.K s).adr.lookup (.inl v)).toList.map fun w =>
      (.given C.t, ⟨w, (adrs (C.K s) w).idxOf (.inl v) + 1, x.map .w, .w c, 0, born C.L c⟩))
    return (.took x.v (born C.L c), h, { a with gv := a.gv ++ [((C.t, v.2), x, c)] })
  else return (.fail, h, a)
def seenT (C : Pub G) (q : Query G) (h : Hon U) (a : Aux) : Ins G → M (Ans G × Hon U × Aux)
  | .addr w => do
    let x ← shw (tm (.pk w ((adrs (C.K s) w).length + 1)))
    return (.addr (x, ← shw (tm (.ek w (Dial.kx ((adrs (C.K s) w).length + 1))))), h, a)
  | .wake _ => pure (.sent [] none 0 false, h, a)
  | .ask lo hi x => do
    let y ← got t (h.key x)
    let vs ← each (fun f => shw (tm (y.nf f))) (List.range' lo (hi - lo))
    return (.sent [(List.range' lo (hi - lo)).zip vs] none 0 false, h,
      { a with asked := a.asked ++ [(C.t, (List.range' lo (hi - lo)).zip vs)] })
  | .pay _ _ r _ | .redo _ r _ =>
    revealT P s t C q (fun _ => r) ((C.vers false q).map (form P)) (·.head?.map .inl) [] (fun _ => true) h a
/-- F, the forms shown so far, is carried for the simulation invariant; no step reads it -/
def stepT (F : List Frm) (C : Pub G) (h : Hon U) (a : Aux) (q : Query G) : M (Ans G × Hon U × Aux) := match q with
  | .seen i _ => do seenT P s t C q (← execT P s t C h (i s)) a (i s)
  | .unseen d i => do return (.sent [] none 0 false, ← if d = s then execT P s t C h i else pure h, a)
  | .build k x _ => if k = .none then revealT P s t C q id [] (fun _ => none) [] (fun _ => true) h a else
    let xs := (x false).filterMap (·.getLeft?); let vs := (C.vers false q).map (form P)
    if Builds P s (add P C q) C.L a k xs vs then revealT P s t C q (top P C.L) vs
      (fun ys => some (.inr (xs.map (lift P C.L) ++ ys : List Body))) (xs.map (lift P C.L))
      (fun ys => (marks (xs ++ ys)).Nodup ∧ ((xs ++ ys).map cf).Nodup) h a
    else pure (.fail, h, a)
  | .hear x y => pure (.sent [] none 0 ((a.asked.lookup x).any (P.hear · y C.L)), h, a)
  | .give v x => do
    let ψ ← (Play.ask .tx (x.getRight?.elim [] (·.1.ser)) : M Nat)
    let g ← readT s t ψ C h a v x
    let ρ ← (Play.ask .wf ([0, 3, 5].map ((g.getD []).getD · 0)) : M Nat)
    (g.bind (parse (fun _ => ρ) ψ v)).elim (pure (.fail, h, a)) (giveT P s t C h a v)
  | .block b => if valid P C.L b a.B then do
      let _ ← each (fun x => do soleT t h a x.1 ((← got t (C.pays.lookup x.1)) s)) (lands P C a b)
      let h ← enter t h (← each (dateT (C.L ++ [b])) ((lands P C a b).flatMap fun x =>
        (C.pays.lookup x.1).toList.flatMap fun p => madeT (fun _ => 0) (epo P a b) (C.K s) h x.1 x.2 (p s)))
      return (.joined (lands P C a b), h, a)
    else pure (.fail, h, a)
def callT (L : Led) (B : Multiset Obj) : Own → M ((Nat × Multiset Obj) × Tab)
  | .ask c => do let v ← (Play.ask c.1 c.2 : M Nat); return ((v, B), tabled [c] [v])
  | .dec .. => pure ((0, B), [])
  | .step w D => do
    let vs ← each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D
    return ((0, (step P D vs L B w).elim B (· ::ₘ B)), tabled D vs)
def gameT : Adv G → List Frm → Pub G → Hon U → Aux → Play Tag
  | .out b, _, _, _, _ => .ret b
  | .call (.dec d c) k, F, C, h, a => .ask .ek [d] fun v => decT s t C h a v c fun g => gameT (k (rd v g, a.B)) F C h a
  | .call c k, F, C, h, a => callT P C.L a.B c fun r => gameT (k r.1) F C h { a with B := r.1.2, pt := a.pt ++ r.2.map (·.map id some) }
  | .query q k, F, C, h, a => if C.allows P.E P.M (X P) q then
      stepT P s t F C h a q fun r => gameT (k r.1) (nextF P F C q r.1) (C.after P.E q r.1) r.2.1 r.2.2
    else gameT (k .refused) F (C.after P.E q .refused) h a
def playT (A : Adv G) : Play Tag := gameT P s t A [] .init ⟨[], [], []⟩ ⟨[], [], [], 0, [], [], [], [], []⟩

variable {P} {p : Side (sig U)}
theorem sl_aux (l : List (Slot G × Nat)) : ((l.filterMap fun x => x.1.in?.map fun _ => x.2) ++
    (l.filterMap Slot.out?).map (·.1)).Perm (l.map (·.2)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases x with ⟨_ | _ | _, j⟩
    exacts [ih.cons j, List.perm_middle.trans (ih.cons j), List.perm_middle.trans (ih.cons j)]
theorem sl_perm (p : Side G) : (sl p).Perm (List.range p.slots.length) := by
  simpa [List.range_eq_range', sl, Side.outs] using sl_aux p.slots.zipIdx
theorem sl_nd (p : Side G) : (sl p).Nodup := (sl_perm p).nodup_iff.2 List.nodup_range
theorem ins_aux : ∀ (l : List (Slot G)) (k : Nat), List.Forall₂ (fun x j => k ≤ j ∧ l[j - k]? = some (.inp x))
    (l.filterMap Slot.in?) ((l.zipIdx k).filterMap fun x => x.1.in?.map fun _ => x.2)
  | [], _ => .nil
  | x :: l, k => by
    have := (ins_aux l (k + 1)).imp (S := fun y j => k ≤ j ∧ (x :: l)[j - k]? = some (.inp y)) fun y j a =>
      ⟨by omega, by rw [show j - k = j - (k + 1) + 1 by omega]; exact a.2⟩
    cases x
    exacts [.cons (by simp) this, this, this]
theorem sl_in {i : Nat} {x} (e : p.ins[i]? = some x) : p.slots[(sl p).getD i 0]? = some (.inp x) := by
  obtain ⟨j, a, -, b⟩ := (f2_get (ins_aux p.slots 0)).1 e
  simpa [sl, List.getD, get_app a] using b
theorem sl_out {i : Nat} {o} (e : p.outs[i]? = some o) : (sl p).getD (p.ins.length + i) 0 = o.1 := by
  simp [sl, List.getD, Side.ins, (ins_aux p.slots 0).length_eq, List.getElem?_append_right, e]
theorem sl_len (p : Side G) : p.ins.length + p.outs.length = p.slots.length := by
  simpa [sl, Side.ins, (ins_aux p.slots 0).length_eq] using (sl_perm p).length_eq
theorem outs_idx {i i' : Nat} {o o'} (e : p.outs[i]? = some o) (e' : p.outs[i']? = some o') (g : o.1 = o'.1) : i = i' := by
  have := (List.nodup_append.1 (sl_nd p)).2.1
  exact (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 e).1) this).1 (by simp [e, e', g])
theorem marks_app (a b) : marks (a ++ b) = marks a ++ marks b := List.flatMap_append
theorem vals_flat (l) : vals l = l.flatMap fun Y => vals [Y] := by simp [vals]
theorem vals_srt {Y Z : Body} (a : Z.pairs.map srt = Y.pairs.map srt) (b : Z.chg = Y.chg) : vals [Y] ⊆ vals [Z] := by
  simp only [vals, List.flatMap_singleton, b]
  refine List.cons_subset_cons _ fun v m => ?_
  obtain ⟨p, m, c⟩ := List.mem_flatMap.1 m
  obtain ⟨q, m', d⟩ := List.mem_map.1 (a ▸ List.mem_map_of_mem m)
  refine List.mem_flatMap.2 ⟨q, m', ?_⟩
  simp only [srt, Prod.mk.injEq, List.mem_cons, List.not_mem_nil, or_false] at c d ⊢; omega
theorem marks_srt {Y Z : Body} (c : Z.sg = Y.sg) (a : Z.pairs.map srt = Y.pairs.map srt) (b : Z.chg = Y.chg) :
    Y.sg.names ++ vals [Y] ⊆ Z.sg.names ++ vals [Z] := fun _ m =>
  List.mem_append.2 ((List.mem_append.1 m).imp (c ▸ id) (vals_srt a b ·))
theorem f2_flat {α β γ} {R : β → γ → Prop} {f : α → List β} {g : α → List γ} : ∀ l : List α,
    (∀ a ∈ l, List.Forall₂ R (f a) (g a)) → List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a :: l, h => List.rel_append (h a (.head _)) (f2_flat l fun b m => h b (.tail _ m))
theorem f2_zip {α β γ} {R : α → β → Prop} {S : α → γ → Prop} {f : α × β → γ} {l l'} (h : List.Forall₂ R l l')
    (g : ∀ a ∈ l, ∀ b, R a b → S a (f (a, b))) : List.Forall₂ S l ((l.zip l').map f) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (g _ (.head _) _ a) (ih fun a m => g a (.tail _ m))
theorem mem_lay {l x} : x ∈ lay l ↔ x ∈ l := by rw [lay, List.mem_append, List.mem_insertionSort, or_comm, ← List.mem_append, List.take_append_drop]
theorem lay_eq {l : List Nat} (f : Nat → Nat) (c : (l ++ shut p).Perm (List.range p.memo.length)) (rm : p.outs.length + 4 ≤ p.memo.length) :
    lay ((l ++ shut p).map f) = lay ((List.range p.memo.length).map f) := by
  obtain ⟨m, e⟩ : ∃ m, p.memo.length = m + 4 := ⟨p.memo.length - 4, by omega⟩
  have : shut p = (List.range m).filter (fun k => p.outs[k]?.all (·.2.1)) ++ (List.range 4).map (m + ·) := by
    rw [shut, e, List.range_add, List.filter_append, (List.filter_eq_self (l := List.map ..)).2 (List.forall_mem_map.2 fun k _ => by
      rw [List.getElem?_eq_none (by omega)]; rfl)]
  rw [this, ← List.append_assoc, e, List.range_add] at c ⊢
  have h4 : (((List.range 4).map (m + ·)).map f).length = 4 := by simp
  generalize l ++ _ = l at *
  simp only [lay, List.map_append, List.length_append, h4, Nat.add_sub_cancel, List.drop_left, List.take_left]
  exact congrArg _ (List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
    ((List.perm_insertionSort ..).trans ((((List.perm_append_right_iff _).1 c).map f).trans (List.perm_insertionSort ..).symm)))
theorem parse_eq (F ψ v) (g : Option (List Nat)) : g.bind (parse (fun _ => F ([0, 3, 5].map ((g.getD []).getD · 0))) ψ v) = g.bind (parse F ψ v) := by
  cases g; rfl
  simp only [Option.bind_some, parse]; split <;> rfl
theorem seal_look {h : Hon U} {l u} : (h.seal l).plans.lookup u = (h.plans.lookup u).map (·.seal (l.lookup u)) := by
  simp only [Hon.seal]; induction h.plans with
  | nil => rfl
  | cons x _ ih => obtain ⟨a, b⟩ := x; simp only [List.map_cons, List.lookup]; split; rw [eq_of_beq ‹(u == a) = true›]; rfl; exact ih
theorem seal_some {e : TE U} (c : e.sg.isSome) (g) : e.seal g = e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := e; cases c; rfl
theorem fold_eq : ∀ (os : List Opd) (a : Aux), os.foldl Aux.opened a =
    { a with ow := a.ow ++ os.flatMap (·.2.1), ot := a.ot ++ os.flatMap (·.2.2.1), me := a.me ++ os.map (·.2.2.2) }
  | [], a => by simp
  | b :: os, a => by simp [fold_eq os, Aux.opened]
theorem fold_opened (os : List Opd) (a : Aux) : (os.foldl Aux.opened a).B = a.B ∧
    os.map (·.2.2.2.1) ⊆ (os.foldl Aux.opened a).me.map (·.1) := by simp [fold_eq, Function.comp_def]
def Key.Ok (n : Nat) : Key → Prop | .A q => q < n | .tg q _ => q < n | _ => True
theorem mem_keys {m} {κ : Key} : κ ∈ keysOf m ↔ κ.Ok m := by
  rcases κ with _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp [keysOf, Key.Ok]
theorem ord_perm (n wd) : (ord n wd).Perm (none :: (List.range n).map some) := List.perm_insertionSort ..
theorem mem_ord {n wd o} : o ∈ ord n wd ↔ (kA o).Ok n := by rw [(ord_perm ..).mem_iff]; cases o <;> simp [kA, Key.Ok]
theorem ok_kT {n o} (c : (kA o).Ok n) (b) : (kT o b).Ok n := by cases o <;> exact c
theorem ord_names (n wd) : (ord n wd).map (wd <| kA ·) = (wd (.X none) :: (List.range n).map (wd <| .A ·)).insertionSort (· ≤ ·) := by
  rw [ord, List.map_insertionSort _ (· ≤ ·) _ _ fun _ _ _ _ => Iff.rfl, List.map_cons, List.map_map]; rfl
theorem body_congr {n v i m r f wd wd'} (w : ∀ κ : Key, κ.Ok n → wd κ = wd' κ) : body n v i m r f wd = body n v i m r f wd' := by
  have ok := fun o (m : o ∈ _) => w _ (mem_ord.1 ((ord_perm n wd).symm.subset m))
  have : ord n wd = ord n wd' := by
    simpa only [ord, List.map_id] using List.map_insertionSort _ (fun a b => wd' (kA a) ≤ wd' (kA b)) id _ fun a c b d => by rw [ok a c, ok b d]; rfl
  simp only [body, this, w .fw trivial, w .chg trivial]
  congr 1; congr 1
  · exact List.map_congr_left fun j m => w _ (mem_ord.1 m)
  · exact List.map_congr_left fun j m => by rw [w _ (ok_kT (mem_ord.1 m) _), w _ (ok_kT (mem_ord.1 m) _)]
theorem body_perm (n v i m r f wd) : let Y := body n v i m r f wd
    (Y.sg.names ++ vals [Y]).Perm ((wd (.X none) :: (List.range n).map (wd <| .A ·)) ++ wd .chg :: wd (.X false) :: wd (.X true) ::
      (List.range n).flatMap fun q => [wd (.tg q false), wd (.tg q true)]) := by
  simp only [vals, body, List.flatMap_singleton, List.flatMap_map]
  refine .append (((ord_perm ..).map _).trans (.of_eq ?_)) (.cons _ (((ord_perm ..).flatMap_right _).trans (.of_eq ?_)))
  exacts [by rw [List.map_cons, List.map_map]; rfl, by rw [List.flatMap_cons, List.flatMap_map]; rfl]
theorem tag_mem {n v i m r f wd o} (c : (kA o).Ok n) (b) : wd (kT o b) ∈ (body n v i m r f wd).pairs.flatMap fun p => [p.1, p.2] :=
  List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (mem_ord.2 c), by cases b <;> simp⟩
theorem adrs_add (K : Book G) (t a w w') : adrs (K.add t a (.addr w)) w' = adrs K w' ++ if w = w' then [a] else [] := by
  simp only [adrs, Book.add, List.filter_append, List.map_append]; split <;> simp [*]
theorem mem_kin {K : Book G} {w v} : v ∈ kin K (.addr w) ↔
    ∃ i, (adrs K w)[i]? = some (.inl v) ∧ Dial.kx (i + 1) = Dial.kx ((adrs K w).length + 1) := by
  simp only [kin, List.mem_filterMap, List.mem_filter, List.mem_zipIdx_iff_getElem?, decide_eq_true_eq, Sum.getLeft?_eq_some_iff]
  exact ⟨fun ⟨x, a, b⟩ => ⟨x.2, b ▸ a.1, a.2⟩, fun ⟨i, a⟩ => ⟨(_, i), a, rfl⟩⟩
theorem adr_idx {K : Book G} {a w} (e : K.adr.lookup a = some w) : (adrs K w)[(adrs K w).idxOf a]? = some a :=
  List.getElem?_idxOf (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem e, by simp⟩, rfl⟩)
theorem f2_look {α β} {f : α → Option β} : ∀ l : List α, (∀ x ∈ l, ∃ y, f x = some y) →
    List.Forall₂ (fun x y => f x = some y) l (l.filterMap f)
  | [], _ => .nil
  | x :: l, g => by
    obtain ⟨y, e⟩ := g x (.head _)
    simp only [List.filterMap_cons, e]
    exact .cons e (f2_look l fun z m => g z (.tail _ m))
theorem mem_lands {C : Pub G} {a b x} (m : x ∈ lands P C a b) :
    x.1 ∉ C.landed ∧ ∃ r ∈ a.ups, r.1.u = x.1 ∧ (r.1.f = x.2 ∧ r.1.e = epo P a b x.1) ∧ holds P b r.2 := by
  simp only [lands, List.mem_filterMap, Option.map_eq_some_iff, List.mem_insertionSort, List.mem_filter,
    decide_eq_true_eq] at m
  obtain ⟨u, ⟨-, c⟩, r, e, rfl⟩ := m
  have := List.find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨c, r, List.mem_of_find?_eq_some e, this.1, ⟨rfl, by rw [epo, e]; rfl⟩, this.2⟩
theorem act_lt {c : List Nat} {q} (h : q < c.length) : (perm c).getD q 0 < c.length := by
  rw [getD_lt (by rwa [perm_len])]; exact List.mem_range.1 ((perm_perm c).subset (List.getElem_mem _))
theorem act_inj {c : List Nat} {q q'} (h : q < c.length) (h' : q' < c.length)
    (e : (perm c).getD q 0 = (perm c).getD q' 0) : q = q' := by
  rw [getD_lt (by rwa [perm_len]), getD_lt (by rwa [perm_len])] at e
  exact (List.Nodup.getElem_inj_iff ((perm_perm c).nodup_iff.2 List.nodup_range)).1 e
theorem cells_perm {e : TE U} (lc : e.c.length = p.slots.length) (li : e.ins.length = p.ins.length)
    (rm : p.outs.length ≤ p.memo.length) :
    ((opens p e).map (fun o => e.act o.1 - e.ins.length) ++ shut p).Perm (List.range p.memo.length) := by
  refine .trans (List.perm_append_comm.trans (.append_left _ ?_)) (List.filter_append_perm _ _)
  let F := fun i => (p.opn ((sl p).getD i 0)).map fun _ => i - e.ins.length
  refine (List.Perm.of_eq ?_).trans (((perm_perm e.c).filterMap F).trans (.of_eq ?_))
  · rw [opens, List.map_filterMap, ← map_getD (perm _), List.filterMap_map, perm_len, lc]
    exact List.filterMap_congr fun q _ => by simp only [F, Option.map_map]; rfl
  obtain ⟨d, rm⟩ := Nat.exists_eq_add_of_le rm
  rw [lc, ← sl_len, List.range_add, List.filterMap_append, List.filterMap_eq_nil_iff.2 fun i m => by
    simp only [F, Side.opn, sl_in (List.getElem?_eq_getElem (List.mem_range.1 m))]; rfl, List.nil_append, rm, List.range_add,
    List.filter_append, (List.filter_eq_nil_iff (l := List.map ..)).2 (by simp), List.append_nil, List.filterMap_map,
    ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun k m => ?_
  obtain ⟨o, g⟩ : ∃ o, p.outs[k]? = some o := ⟨_, List.getElem?_eq_getElem (List.mem_range.1 m)⟩
  obtain ⟨-, n1, n2⟩ := out_name (u := 0) (List.mem_of_getElem? g)
  simp only [F, Function.comp, li, sl_out g, Nat.add_sub_cancel_left, Option.guard, g, Option.all_some]
  cases c : o.2.1
  · obtain ⟨_, -, e⟩ := n2 c; rw [e]; rfl
  · rw [n1 c]; rfl

theorem Shape.of {K K' : Book G} (a : Shape P K p) (e : K'.owners p.ins = K.owners p.ins) : Shape P K' p := by
  simpa only [Shape, e] using a
theorem own_eq {K K' : Book G} (e : K'.notes = K.notes) (l) : K'.owners l = K.owners l := by simp only [Book.owners, e]
theorem own_app {K K' : Book G} {l} (e : K'.notes = K.notes ++ l) (h : ∀ x ∈ p.ins, (K.notes.lookup x).isSome) :
    K'.owners p.ins = K.owners p.ins := List.filterMap_congr fun x m => by
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (h x m); rw [e, look_app g, g]
theorem top_ep (hE : 0 < P.E) (L e) : P.ix (top P L e) = e :=
  Nat.div_eq_of_lt_le (by rw [top]; split; simp [*]; omega) (by rw [top, Nat.succ_mul]; split <;> omega)
theorem form_eq (e : P.d = 0) : form P = (·.form P.E) := by funext y; simp only [form, Par.ix, e]; rfl
theorem perm_of {C : Pub G} {k x β} (a : C.allows P.E P.M (X P) (.build k x β)) (c : k ≠ .none) :
    ((C.vers false (.build k x β)).map (form P)).Perm ((C.vers true (.build k x β)).map (form P)) := by
  simp only [Pub.allows, X, Lag, Pub.P, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, if_neg c] at a
  exact a.1.1.2.elim (fun e => form_eq e ▸ a.1.2.2.2) (·.2 c)
theorem made_date (ε η) {K : Book G} {ps : List (Nat × (Bool → Side G))} {h s} (l : List (Nat × Nat)) :
    (l.flatMap fun x => (ps.lookup x.1).toList.flatMap fun p => madeT (fun _ => 0) η K h x.1 x.2 (p s)).map (date ε) =
    l.flatMap fun x => (ps.lookup x.1).toList.flatMap fun p => madeT ε η K h x.1 x.2 (p s) := by
  simp only [madeT, List.map_flatMap, List.map_cons, List.map_filterMap, Option.map_map]; rfl
theorem tbl_mem {D vs t a v} (e : tbl D vs t a = some v) : v ∈ vs := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact (List.of_mem_zip (look_mem e)).2
/-- a root of a new header has words that A got from H, or comes from a header in B; if that header is a wd, the new one is a wd of the same epoch -/
theorem step_src {D vs L B w o x} (e : step P D vs L B w = some o) (m : x ∈ o.A) : x.words ⊆ vs ∨
    ∃ o' ∈ B, x ∈ o'.A ∧ (o'.ty = .wd → o.ty = .wd ∧ P.ix o'.r = P.ix o.r) := by
  have sr : ∀ {a b c m}, a ∈ vs → b ∈ vs → c ∈ vs → (Rc.d a (srt (b, c)) m).words ⊆ vs := fun {a b c _} _ _ _ => by
    rcases Nat.le_total b c with g | g <;> simp [Rc.words, srt, *]
  cases w <;> simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Option.ite_none_right_eq_some] at e
  · obtain ⟨_, -, -, -, _, a, _, b, _, c, rfl⟩ := e
    cases Multiset.mem_singleton.1 m; exact .inl (sr (tbl_mem a) (tbl_mem b) (tbl_mem c))
  · obtain ⟨_, a, -, -, _, b, _, c, rfl⟩ := e
    cases Multiset.mem_singleton.1 m; exact .inl (sr (tbl_mem a) (tbl_mem b) (tbl_mem c))
  · rename_i o1 o2
    have : o1.ty ≠ .wd ∧ o2.ty ≠ .wd ∧ o.A = o1.A + o2.A := by
      obtain ⟨-, e⟩ := e; split at e <;> simp_all <;> (first | rw [← e.2] | rw [← e])
    exact .inr ((Multiset.mem_add.1 (this.2.2 ▸ m)).elim (⟨_, e.1.1, ·, (absurd · this.1)⟩) (⟨_, e.1.2, ·, (absurd · this.2.1)⟩))
  · rename_i o1 _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨_, g, _, a, _, b, rfl⟩ := e
    rcases Multiset.mem_cons.1 m with rfl | m
    · exact .inl (by simp [Rc.words, tbl_mem a, tbl_mem b])
    cases o1; cases m
    simp at g; exact .inr ⟨_, g.2.2.2.1, m, fun c => by simp [c] at g⟩
  · obtain ⟨a, rfl⟩ := e; exact .inr ⟨_, a.1, m, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨_, -, c, a, -, -, _, -, rfl⟩ := e
    obtain ⟨y, b, rfl⟩ := List.mem_map.1 m
    refine .inl (List.cons_subset.2 ⟨?_, nofun⟩)
    clear m; rename_i l _ _ _
    induction l generalizing c with
    | nil => cases a; cases b
    | cons z l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Option.map_eq_some_iff] at a
      obtain ⟨_, ⟨_, a, rfl⟩, _, d, rfl⟩ := a
      exact (List.mem_cons.1 b).elim (· ▸ tbl_mem a) (ih _ d)
  · obtain ⟨a, rfl⟩ := e; exact .inr ⟨_, a.1, m, fun c => ⟨c, a.2.1⟩⟩
  · obtain ⟨a, rfl⟩ := e
    refine (a.2 x m).imp_right fun g => ?_
    obtain ⟨o, b, c⟩ := Multiset.mem_bind.1 g
    exact ⟨o, (Multiset.mem_filter.1 b).1, c, fun _ => ⟨rfl, congrArg P.ix (Multiset.mem_filter.1 b).2⟩⟩

/-! ### when two nodes are one -/
variable {ω : K Tag Nat → Nat} {D : List (Id U × Nat)} {ans : List Nat} {n : T → T}
def Id.tag : Id U → Tag | .co .. => .co | .pk .. => .pk | .nf .. => .nf | .nt g .. => tagOf g | .rk .. => .rk | .fw .. => .fee | .ch .. => .cm | .ek .. => .nd | .ce .. => .cell
def Eqv (n : T → T) : Id U → Id U → Prop
  | .co t r i, .co t' r' i' => t = t' ∧ r = r' ∧ i = i' | .pk a k, .pk a' k' => a = a' ∧ k = k'
  | .nf a k ψ i f, .nf a' k' ψ' i' f' => a = a' ∧ k = k' ∧ (n ψ = n ψ' ∧ n i = n i') ∧ f = f'
  | .rk t _ _ j, .rk t' _ _ j' => t = t' ∧ j = j'
  | .fw t .., .fw t' .. => t = t' | .ch t e o _, .ch t' e' o' _ => t = t' ∧ e = e' ∧ o.2 = o'.2
  | .nt g t i o .., .nt g' t' i' o' .. => g = g' ∧ t = t' ∧ i = i' ∧ o.2 = o'.2
  | .ek a k, .ek a' k' => a = a' ∧ k = k' | .ce t i .., .ce t' i' .. => t = t' ∧ i = i' | _, _ => False
theorem Eqv.rfl' (x : Id U) : Eqv n x x := by cases x <;> simp [Eqv]
def Cl (D : List (Id U × Nat)) : Id U → Prop | .nt _ t i .. | .ce t i .. => ∀ v, (.co t 1 i, v) ∉ D | _ => True
def Ctx (ω : K Tag Nat → Nat) (D : List (Id U × Nat)) (ans : List Nat) (n : T → T) : Prop :=
  Fix ω (D.map fun y => (tm y.1, y.2)) ans n
theorem tm_tag (x : Id U) : ∃ a, tm x = .h x.tag a := by cases x <;> exact ⟨_, rfl⟩
theorem tm_nw (x : Id U) : ¬ (tm x).IsW := by obtain ⟨a, e⟩ := tm_tag x; rw [e]; exact id
theorem miss {t a} (h : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t a) (tm y.1)) :
    ∀ e ∈ D.map fun y => (tm y.1, y.2), ¬ Same n (.h t a) e.1 := by
  intro e m0 s; obtain ⟨y, m, rfl⟩ := List.mem_map.1 m0
  obtain ⟨b, g⟩ := tm_tag y.1
  exact h y m (by simp only [g, Same] at s; exact s.1.symm) s
namespace Ctx
variable (C : Ctx ω D ans n)
include C
theorem F : Fix ω (D.map fun y => (tm y.1, y.2)) ans n := C
theorem hit {x v} (m : (x, v) ∈ D) : n (tm x) = .w v :=
  C.F.hit _ (List.mem_map.2 ⟨_, m, rfl⟩) _ (Same.rfl' (tm_nw x))
theorem w (v) : n (.w v) = .w v := C.F.w v
theorem sec {t a x} (m : x ∈ a) (s : Hide.Sec n x) (h : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t a) (tm y.1)) :
    Hide.Sec n (.h t a) := C.F.sec' (miss h) (fun o => s (o x m)) id
theorem free {t a x} (s : Hide.Sec n x) (m : x ∈ a := by simp) (f : t ∉ [Tag.co, .pk, .nf, .cm, .pad, .rk, .fee, .nd, .cell] := by decide) :
    Hide.Sec n (.h t a) :=
  C.sec m s fun y _ e => by
    rcases y with ⟨_ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _, _⟩ <;> subst e <;> simp [Id.tag, tagOf] at f
theorem atom (i) : n (.atom i) = .atom i := C.F.atom i fun e m s => by
  obtain ⟨y, m, rfl⟩ := List.mem_map.1 m
  obtain ⟨b, g⟩ := tm_tag y.1
  simp only [g, Same] at s
theorem satom (i) : Hide.Sec n (.atom i) := by simp [Hide.Sec, C.atom, Tm.IsW]
theorem z (t) : Hide.Sec n (zT t) := by
  rcases t with ⟨_, _ | _⟩; exacts [C.satom _, C.free (C.free (t := .bt) (C.satom _) (.head _)) (.head _)]
theorem z_inj {t t'} : n (zT t) = n (zT t') ↔ t = t' := ⟨fun e => by
  have s := C.F.same_sec (C.z _) e
  rcases t with ⟨_, _ | _⟩ <;> rcases t' with ⟨_, _ | _⟩ <;> try first | (simpa [zT, Same] using s) | exact s.elim
  have a := List.cons.inj s.2
  have b := C.F.same_sec (C.free (t := .bt) (C.satom _) (.head _)) a.1
  have c := C.F.same_closed (x := coin .h _ 3 0) (y := coin .h _ 3 0) (fun o => C.satom _ (o _ (.head _))) id (fun o => C.satom _ (o _ (.head _))) id (List.cons.inj a.2).1
  simp [Same, coin, C.atom] at b c; simp [b, c], fun e => e ▸ rfl⟩
theorem nk (a : Fin U) (k) : Hide.Sec n (nk .h (sT a) k) := C.free (C.satom _) (.head _)
theorem mk (a : Fin U) (k ψ i) : Hide.Sec n (mk .h ψ (PrimeChecked.nk .h (sT a) k) i) := C.free (C.nk a k) (.tail _ (.head _))
theorem drv (t j g) (f : g ∉ [Tag.co, .pk, .nf, .cm, .pad, .rk, .fee, .nd, .cell] := by decide) : Hide.Sec n (drv .h (zT t) j g) :=
  C.free (C.z _) (.head _) f
theorem alpha (t j) (b : Bool) (i) : Hide.Sec n (.h (if b then .sp else .out) (PrimeChecked.drv .h (zT t) j .th :: i)) :=
  C.free (C.drv t j .th) (.head _) (by cases b <;> decide)
theorem be (t j i) : Hide.Sec n (.h .be (PrimeChecked.drv .h (zT t) j .k :: i)) := C.free (C.drv t j .k) (.head _)
theorem au (t info l j) : Hide.Sec n (au .h (zT t) info l j) := C.free (C.be t j _) (.tail _ (.head _))
theorem drv_inj {t j t' j' g} (e : n (PrimeChecked.drv .h (zT t) j g) = n (PrimeChecked.drv .h (zT t') j' g))
    (f : g ∉ [Tag.co, .pk, .nf, .cm, .pad, .rk, .fee, .nd, .cell] := by decide) : t = t' ∧ j = j' := by
  simpa [Same, PrimeChecked.drv, cast_w, C.w, C.atom, C.z_inj] using C.F.same_sec (C.drv t j g f) e
theorem cg (t e) : Hide.Sec n (.h .cg [.h .fr [zT t], e]) := C.free (C.free (t := .fr) (C.z _) (.head _)) (.head _)
theorem cg_co {t e l} (g : n (.h .cg [.h .fr [zT t], e]) = n (.h .wf l)) : False :=
  Tag.noConfusion (C.F.same_sec (C.cg _ _) g).1
theorem cg_inj {t t'} {e e' : Nat} (g : n (.h .cg [.h .fr [zT t], e]) = n (.h .cg [.h .fr [zT t'], e'])) : t = t' ∧ e = e' := by
  have a := List.cons.inj (C.F.same_sec (C.cg _ _) g).2
  have b := C.F.same_sec (C.free (t := .fr) (C.z _) (.head _)) a.1
  simp [Same, cast_w, C.w, C.atom, C.z_inj] at a b; exact ⟨b, a.2⟩
theorem nk_inj {a b : Fin U} {k l} (e : n (PrimeChecked.nk .h (sT a) k) = n (PrimeChecked.nk .h (sT b) l)) : a = b ∧ k = l := by
  have := C.F.same_sec (C.nk _ _) e; simp [Same, PrimeChecked.nk, cast_w, C.w, C.atom, C.z_inj] at this
  exact ⟨Fin.ext this.1, this.2⟩
theorem co_same {t r i t' r' i'} (s : Same n (coin .h (zT t) r i) (coin .h (zT t') r' i')) : t = t' ∧ r = r' ∧ i = i' := by
  simpa [Same, coin, cast_w, C.w, C.atom, C.z_inj] using s
theorem co {t r i} (h : ∀ v, (.co t r i, v) ∉ D) : Hide.Sec n (coin .h (zT t) r i) :=
  C.sec (.head _) (C.z _) fun y m g s => by
    rcases y with ⟨_ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _, v⟩ <;> cases g
    obtain ⟨rfl, rfl, rfl⟩ := C.co_same s; exact h v m
theorem rc {t i l} (h : ∀ v, (.co t 1 i, v) ∉ D) : Hide.Sec n (.h .wf (coin .h (zT t) 1 i :: l)) := C.free (C.co h) (.head _)
theorem closed {x : Id U} (h : Cl D x) : ¬ Opened n (tm x) := by
  cases x with
  | co => exact fun o => C.z _ (o _ (.head _))
  | pk a k => exact fun o => C.nk a k (o _ (.tail _ (.head _)))
  | nf a => exact fun o => C.mk a _ _ _ (o _ (.head _))
  | nt => exact fun o => C.rc h (o _ (.head _))
  | ce => exact fun o => C.co h (o _ (.head _))
  | ek => exact fun o => C.free (C.satom _) (.head _) (by decide) (o _ (.head _))
  | rk => exact fun o => C.alpha _ _ _ _ (o _ (.head _))
  | fw => exact fun o => C.au _ _ _ _ (o _ (.tail _ (.head _)))
  | ch => exact fun o => C.cg _ _ (o _ (.head _))
theorem co_eq {t r i t' r' i'} (e : n (coin .h (zT t) r i) = n (coin .h (zT t') r' i')) : t = t' ∧ r = r' ∧ i = i' :=
  C.co_same (C.F.same_closed (C.closed (x := .co ..) trivial) id (C.closed (x := .co ..) trivial) id e)
theorem rc_eq {t i l t' i' l'} (h : ∀ v, (.co t 1 i, v) ∉ D) (e : n (.h .wf (coin .h (zT t) 1 i :: l)) = n (.h .wf (coin .h (zT t') 1 i' :: l'))) :
    t = t' ∧ 1 = 1 ∧ i = i' := C.co_eq (List.cons.inj (C.F.same_sec (C.rc h) e).2).1
theorem same {x y : Id U} (h : Cl D x) (s : Same n (tm x) (tm y)) : Eqv n x y := by
  rcases x with _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> rcases y with _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> try first | exact Tag.noConfusion s.1 | exact C.cg_co (List.cons.inj s.2).1 | exact C.cg_co (List.cons.inj s.2).1.symm
  · exact C.co_same s
  · exact C.nk_inj (List.cons.inj (List.cons.inj s.2).2).1
  · have a := (C.F.same_sec (C.mk _ _ _ _) (List.cons.inj s.2).1).2
    have b := (List.cons.inj (List.cons.inj s.2).2).1
    simp only [List.map_cons, List.cons.injEq, C.w, Tm.w.injEq] at a b
    exact ⟨(C.nk_inj a.2.1).1, (C.nk_inj a.2.1).2, ⟨a.1, by simpa using a.2.2⟩, b⟩
  rotate_left 2
  · exact C.drv_inj (List.cons.inj (C.F.same_sec (C.alpha _ _ _ _) (List.cons.inj s.2).1).2).1
  · exact (C.drv_inj (List.cons.inj (C.F.same_sec (C.be _ _ _) (List.cons.inj (List.cons.inj (C.F.same_sec (C.au _ _ _ _)
      (List.cons.inj (List.cons.inj s.2).2).1).2).2).1).2).1).1
  · have a := C.cg_inj (List.cons.inj s.2).1
    exact ⟨a.1, a.2, by simpa [cast_w, C.w, change] using (List.cons.inj (List.cons.inj (List.cons.inj s.2).2).2).1⟩
  · have := C.F.same_sec (C.free (C.satom _) (.head _) (by decide)) (List.cons.inj s.2).1
    simp [Same, cast_w, C.w, C.atom, C.z_inj] at this; exact ⟨Fin.ext this.1, this.2⟩
  · have a := C.co_eq (List.cons.inj s.2).1; exact ⟨a.1, a.2.2⟩
  all_goals
    have a := C.rc_eq h (List.cons.inj s.2).1
    exact ⟨rfl, a.1, a.2.2, by
      simpa [cast_w, C.w, mint, fin] using (List.cons.inj (List.cons.inj (List.cons.inj s.2).2).2).1⟩
theorem eqv {x y : Id U} (h : Cl D x) (h' : Cl D y) (e : n (tm x) = n (tm y)) : Eqv n x y :=
  C.same h (C.F.same_closed (C.closed h) (tm_nw _) (C.closed h') (tm_nw _) e)
theorem uniq {x y v} (a : (x, v) ∈ D) (b : (y, v) ∈ D) : x = y := by
  have := (List.nodup_cons.1 C.F.nodup).2; rw [List.map_map] at this
  exact congrArg Prod.fst (List.inj_on_of_nodup_map this a b rfl)
theorem val {x v v'} (a : (x, v) ∈ D) (b : (x, v') ∈ D) : v = v' := by simpa using (C.hit a).symm.trans (C.hit b)
theorem entry {x : Id U} {v} (h : Cl D x) (e : n (tm x) = .w v) : v ∉ ans ∧ ∃ y, (y, v) ∈ D ∧ Eqv n x y := by
  obtain ⟨y, m0, s⟩ := C.F.entry e (C.closed h) (tm_nw _)
  refine ⟨fun c => C.closed h (s.symm'.opened (C.F.ans _ m0 c)), ?_⟩
  obtain ⟨y, m, g⟩ := List.mem_map.1 m0; cases g
  exact ⟨y.1, m, C.same h s⟩
theorem fresh {x : Id U} (c : Cl D x) (h : ∀ y ∈ D, ¬ Eqv n x y.1) : Hide.Sec n (tm x) :=
  fun w => by obtain ⟨v, e⟩ := isW_iff.1 w; obtain ⟨-, y, m, g⟩ := C.entry c e; exact h _ m g
theorem memW (x) (l : List Nat) : Det n (memT x (l.map .w)) (by classical exact decide (n x ∈ l.map Tm.w)) :=
  (Det.each _ _ fun _ _ => .eqT _ _).bind (.pure (by rw [Bool.eq_iff_iff]; simp [C.w, @eq_comm _ (n x)]))
end Ctx
end PrivacyGame.PrimeChecked

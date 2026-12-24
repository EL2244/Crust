import InBand.LoggedScheme
import InBand.RepeatPattern
/-! The game of side s on terms; it stops with output t where a test on secret nodes fails. -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable (P : Par) (E : Nat) {U : Nat}
local notation "G" => sig U
inductive Id (U : Nat) | co (t r i : Nat) | fr (t r f i : Nat) | pk (a : Fin U) (k : Nat) | nf (a : Fin U) (x : In T) (f : Nat)
  | dm (t q f : Nat) | B (t g : Nat) (l : List T) | cm (t q : Nat) (pk ψ : T) (v : Nat)
  | sel (a : Fin U) (k : Nat) | ek (a : Fin U) (i : Nat) | pt (t q : Nat) (l : List T)
abbrev zT (t : Nat) : T := .atom (2 * t + 1)
abbrev sT (a : Fin U) : T := .atom (2 * a)
def tm : Id U → T
  | .co t r i => coin .h (zT t) r i | .fr t r f i => .h .rng [zT t, r, f, i] | .pk a k => pk .h (sT a) k
  | .nf a x f => nf .h (sT a) x f | .dm t q f => .h .sp [coin .h (zT t) 2 q, f] | .B t g l => .h .acts (coin .h (zT t) 5 g :: l)
  | .cm t q y ψ v => .h .cm [.h .own [coin .h (zT t) 3 q, y], ψ, v]
  | .sel a k => sel .h (sT a) k | .ek a i => ek .h (sT a) i | .pt t q l => .h .msg (coin .h (zT t) 3 q :: l)
structure Pl (U : Nat) where (a : Fin U) (t : Nat) (e : Ent T)
def Pl.ent (p : Pl U) : Ent T := { p.e with sk := sT p.a, z := zT p.t }
def rid (p : Pl U) (r f : Nat) : Key → Id U
  | .B g => .B p.t g (p.ent.body .h g) | .out q => .cm p.t (q + 1) (p.e.outAt q).pk (p.ent.ψ .h (q + 1)) (p.e.outAt q).v
  | .rk g => .co p.t 4 g | .chg => .cm p.t 0 (pk .h (sT p.a) 0) (p.ent.ψ .h 0) (p.e.w - f)
  | .nf q x => (p.e.inAt q).elim (.dm p.t q x) (.nf p.a · x) | .fr i => .fr p.t r f i
  | .pt q => .pt p.t (q + 1) [(p.e.outAt q).ek, (p.e.outAt q).v, (p.e.outAt q).txt, (p.e.outAt q).pk]
def Opn.map {W W'} (f : W → W') (x : Opn W) : Opn W' := ⟨x.id.map f, x.q, x.full.map fun z => (z.1.map f, z.2)⟩
structure NT (U : Nat) where (a : Fin U) (x : In T) (N : Note T) (o : Opn T) (cell : T)
structure Hon (U : Nat) where (pend plans : List (Nat × Pl U)) (notes : List (Hd × NT U)) (ks : Fin U → Nat → Nat)
/-- public: notes given (g, address, cm), bundles shown, the box, triples shown, parts (A's with their texts), keys shown -/
structure Aux where
  (gv : List (Nat × Ad × Nat)) (ups : List (Ver × Bun)) (B : Multiset (Bun × Nat)) (tr : List Frm)
  (tab : List (Nat × Option (List Nat))) (ks : List (Nat × Nat))
def adrs (K : Book G) (w : Fin U) : List (Ad ⊕ Nat) := (K.adr.filter (·.2 = w)).map (·.1)
def keysOf (N r : Nat) : List Key := .chg :: .rk N :: (List.range ((N + 1) / 2)).map .B ++ (List.range (N - 1)).map .out ++
  (List.range (N - 1)).map .pt ++
  (List.range ((N + 1) / 2)).map .rk ++ (List.range (4 * ((N + 1) / 2))).map .fr ++
  (List.range N).flatMap fun q => (span P r).map (.nf q)
def lands (C : Pub G) (a : Aux) (b : List Bun) : List (Nat × Nat) :=
  (((C.pays.map (·.1)).filter (· ∉ C.landed)).insertionSort (· ≤ ·)).filterMap fun u =>
    (a.ups.find? fun x => x.1.u = u && x.2 ∈ b).map fun x => (u, x.1.f)
variable (s t : Bool)
def freeT (L : Led) (p : Pl U) : M Unit :=
  needAll t (fun x : In T × Nat × Nat => do return !(← eqT (.w x.2.2) (tm (.nf p.a x.1 x.2.1))))
    (p.e.ins ×ˢ filed P L)
def enter (h : Hon U) (new : List (Hd × NT U)) : M (Hon U) := do
  needAll t (fun x : (Hd × NT U) × (Hd × NT U) => do
    return x.1.1 = x.2.1 || !(x.1.2.a = x.2.2.a && x.1.2.x.k = x.2.2.x.k && (← eqT x.1.2.x.c x.2.2.x.c)))
    (new ×ˢ (h.notes ++ new))
  return { h with notes := h.notes ++ new }
def adrT (K : Book G) (h : Hon U) (a : Ad ⊕ Nat) : T × T :=
  a.elim (fun x => (.w x.1, .w x.2)) fun _ => (K.adr.lookup a).elim (.w 0, .w 0) fun w =>
    (tm (.pk w ((adrs K w).idxOf a + 1)), tm (.ek w (h.ks w ((adrs K w).idxOf a + 1))))
def entry (C : Pub G) (h : Hon U) (p : Side G) (r : Nat) : Pl U :=
  let g := (p.rest (C.K s) 0).toNat
  ⟨p.w, C.t, .w 0, .w 0, p.ins.filterMap fun x => (h.notes.lookup x).map (·.x),
    p.outs.map fun o => ⟨(adrT (C.K s) h o.2.2.1).1, (adrT (C.K s) h o.2.2.1).2, o.2.2.2, p.txt o.1⟩,
    sizeOf P p, g, P.cap (sizeOf P p) p.info p.memo g, P.lmax r,
    p.v, p.info, p.memo, [], []⟩
abbrev Planned (K : Book G) (p : Side G) : Prop :=
  Owns K p ∧ Caps P K p ∧ (∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ P.M) ∧ P.form (sizeOf P p) p.v p.info p.memo ∧
  Shows P p
def execT (C : Pub G) (h : Hon U) : Ins G → M (Hon U)
  | .addr w => do
    needAll t (fun k => do return !(← eqT (tm (.pk w k)) (tm (.pk w ((adrs (C.K s) w).length + 1)))))
      (List.range ((adrs (C.K s) w).length + 1))
    return h
  | .pay u p r _ => if Planned P (C.K s) p then do
      freeT P t C.L (entry P s C h p r)
      return { h with pend := h.pend ++ [(u, entry P s C h p r)] }
    else pure h
  | .redo u .. => (h.pend.lookup u).elim (pure h) fun e => do freeT P t C.L e; return h
  | _ => pure h
def Pl.ord (p : Pl U) (ci co : List Nat) : Pl U := { p with e := { p.e with ci := ci, co := co } }
def nameT : List (Nat × (Bool → Side G)) → Hon U → M (Hon U)
  | [], h => pure h
  | x :: l, h => do
    let e ← got t (h.pend.lookup x.1)
    let ci ← each (fun j => dec (tm (U := U) (.co e.t 0 j))) (List.range (sizeOf P (x.2 false)))
    let co ← each (fun j => dec (tm (U := U) (.co e.t 1 j))) (List.range (sizeOf P (x.2 false) - 1))
    nameT l { h with plans := h.plans ++ [(x.1, e.ord ci co)] }
def bunOf (p : Side G) (y : Ver) (wd : Key → Nat) : Bun := bun P (sizeOf P p) p.v p.info p.memo y.r y.f wd
def showT (H : Hist G) (h : Hon U) (y : Ver) : M Bun := do
  let p ← got t (H.pays.lookup y.u)
  let e ← got t (h.plans.lookup y.u)
  let vs ← each (fun κ => shw (tm (rid e y.r y.f κ))) (keysOf P (sizeOf P (p false)) y.r)
  return bunOf P (p false) y fun κ => (((keysOf P (sizeOf P (p false)) y.r).zip vs).lookup κ).getD 0
def opnT (p : Side G) (j : Nat) : Option ((Ad × Nat) × Nat) := (p.opn j).map (·, p.txt j)
def opnItem (p : Side G) (k : Nat) : Option ((Ad × Nat) × Nat) := p.outs[k]?.bind (opnT p ·.1)
abbrev OI := Nat × (Ad × Nat) × Nat
def opens (N : Nat) (p : Side G) (c : List Nat) : List OI :=
  (List.range (N - 1)).filterMap fun q => (opnItem p ((perm c).getD q 0)).map (q, ·)
def openT (H : Hist G) (h : Hon U) (u : Nat) : M (List (Nat × (Ad × Nat) × Opn Nat)) := do
  let p ← got t (H.pays.lookup u)
  let e ← got t (h.plans.lookup u)
  let ol := opens (sizeOf P (p false)) (p s) e.e.co
  let bs ← each (fun g => shw (tm (rid e 0 0 (.B g)))) (List.range ((sizeOf P (p false) + 1) / 2))
  let _ ← each (fun o : OI => shw (tm (rid e 0 0 (.out o.1)))) ol
  let _ ← each (fun o : OI => shw (tm (rid e 0 0 (.pt o.1)))) ol
  let ψ ← each (fun o : OI => shw (e.ent.ψ .h (o.1 + 1))) ol
  let rc ← each (fun o : OI => shw (tm (U := U) (.co e.t 3 (o.1 + 1)))) ol
  return (ol.zip (ψ.zip rc)).map fun o => (u, o.1.2.1, ⟨bs, o.1.1, some (⟨o.1.2.1.1.1, o.1.2.1.2, o.2.1, o.2.2⟩, o.1.2.2)⟩)
def revealT (C : Pub G) (q : Query G) (vs : List Ver) (out : List Bun → Option (Bun ⊕ Multiset Bun))
    (tst : List Bun → Bool) (h : Hon U) (a : Aux) : M (Ans G × Hon U × Aux) := do
  let h ← nameT P t (C.news q) h
  let ys ← each (showT P t (C.add E q) h) vs
  need t (tst ys)
  let os ← each (openT P s t (C.add E q) h) ((C.vers false q).map (·.u))
  return (.sent [] (out ys) os.flatten false, h, ⟨a.gv, a.ups ++ vs.zip ys, (ys.map recs).sum + a.B, a.tr ++ vs.map tri,
    a.tab ++ (ys.flatMap (·.pts)).map (·, none), a.ks⟩)
def mkNT (a : Fin U) (k : Nat) (N : Note T) (o : Opn T) (c : Id U) : NT U := ⟨a, ⟨k, N.rcm, cmT N⟩, N, o, tm c⟩
def madeT (K : Book G) (h : Hon U) (u f : Nat) (p : Side G) : List (Hd × NT U) :=
  (h.plans.lookup u).toList.flatMap fun e =>
    (.rest u, mkNT p.w 0 (e.ent.change .h f) ⟨e.ent.id .h, 0, some (e.ent.change .h f, 0)⟩ (.pt e.t 0 [])) ::
    (p.outs.zipIdx.filter (·.1.2.1)).filterMap fun o => (K.adr.lookup o.1.2.2.1).map fun w =>
      (.slot u o.1.1, mkNT w ((adrs K w).idxOf o.1.2.2.1 + 1) (e.ent.out .h ((perm e.e.co).idxOf o.2))
        ⟨e.ent.id .h, (perm e.e.co).idxOf o.2, none⟩ (rid e 0 0 (.pt ((perm e.e.co).idxOf o.2))))
def newT (C : Pub G) (h : Hon U) (l : List (Nat × Nat)) : List (Hd × NT U) :=
  l.flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT (C.K s) h x.1 x.2 (p s)
abbrev planned (C : Pub G) (q : Query G) : Prop :=
  (∀ y ∈ C.vers false q, ∀ p ∈ (C.add E q).pays.lookup y.u, Planned P (C.K s) (p s)) ∧ timely P s C q
/-- change and anchor of the versions whose (u, r, f) no bundle showed -/
def hidden (C : Pub G) (h : Hon U) (a : Aux) : List (Id U × Nat) :=
  ((C.K s).vers.filter fun y => (y.u, y.r, y.f) ∉ a.ups.map fun r => (r.1.u, r.1.r, r.1.f)).filterMap fun y =>
    (h.plans.lookup y.u).map (rid · 0 y.f .chg, y.r)
/-- y and z show one value for epoch x -/
abbrev Clash (H : Hist G) (y z : Ver) (x : Nat) : Prop := x ∈ span P y.r ∧ x ∈ span P z.r ∧
  (y.u = z.u ∨ ∃ p ∈ H.pays.lookup y.u, ∃ p' ∈ H.pays.lookup z.u, ∃ h ∈ (p s).ins, h ∈ (p' s).ins)
abbrev Clear (H : Hist G) (a : Aux) (L : Led) (vs : List Ver) (ss : List Bun) : Prop :=
  vs.Pairwise (¬ Clash P s H · · ((L.length + P.g) / P.E)) ∧
  ∀ y ∈ vs, ∀ r ∈ a.ups, ∀ b ∈ (L ++ [ss]).zipIdx, r.2 ∈ b.1 → ¬ Clash P s H y r.1 ((b.2 + P.g) / P.E)
abbrev Pubs (H : Hist G) (a : Aux) (L : Led) (vs : List Ver) (ss : List Bun) : Prop :=
  (∀ Y ∈ ss, Proved a.B Y) ∧ (∀ Y ∈ ss, Alive P L Y) ∧ Fresh P L ss ∧ (∀ y ∈ vs, y.r ≤ L.length ∧ L.length < y.r + P.A) ∧
  P.node L (ss.map blank ++ vs.flatMap fun y => (H.pays.lookup y.u).toList.map fun p => blank (bunOf P (p false) y 0) : List _)
def seenT (C : Pub G) (q : Query G) (h : Hon U) (a : Aux) : Ins G → M (Ans G × Hon U × Aux)
  | .addr w => do
    let j ← dec (tm (.sel w ((adrs (C.K s) w).length + 1)))
    let v ← shw (tm (.pk w ((adrs (C.K s) w).length + 1)))
    let e ← shw (tm (.ek w (j % 8)))
    return (.addr ⟨v, e⟩, h, { a with ks := a.ks ++ [(j % 8, e)] })
  | .wake _ => pure (.sent [] none 0 false, h, a)
  | .ask .. => pure (.fail, h, a)
  | _ => revealT P E s t C q (C.vers false q) (·.head?.map .inl) (fun _ => true) h a
/-- the key of an unseen address is drawn on one side only -/
def keyT (K : Book G) (h : Hon U) : Ins G → M (Hon U)
  | .addr w => do
    let j ← dec (tm (.sel w ((adrs K w).length + 1)))
    return { h with ks := fun w' k => if w' = w ∧ k = (adrs K w).length + 1 then j % 8 else h.ks w' k }
  | _ => pure h
abbrev Uniq (a : Aux) : Prop := ∀ r ∈ a.ups, ∀ r' ∈ a.ups, ∀ x ∈ r.2.pts.zipIdx, ∀ x' ∈ r'.2.pts.zipIdx, x.1 = x'.1 →
  r.1.u = r'.1.u ∧ x.2 = x'.2
abbrev Kin (a : Aux) (L : Led) : Prop := ∀ r ∈ a.ups, ∀ Y ∈ L.flatten, Y.bs = r.2.bs → Y.cms = r.2.cms ∧ Y.pts = r.2.pts
/-- the trial on a part whose text l is public -/
def tryT (C : Pub G) (h : Hon U) (a : Aux) (v : Ad) (x : Opn Nat) (Y : Bun) (l : List Nat) : M (Ans G × Hon U × Aux) := do
  let ψ ← (Play.ask .pad ((x.q + 1) :: x.id) : M Nat)
  let κ ← (Play.ask .own [l.getD 0 0, v.1] : M Nat)
  let c ← (Play.ask .cm [κ, ψ, l.getD 2 0] : M Nat)
  if (l.length = 5 ∧ ⟨l.getD 4 0, l.getD 1 0⟩ = v ∧ Y.cms[x.q]? = some c) ∧ l.getD 2 0 ≤ P.M ∧ (v, c) ∉ a.gv.map (·.2) then
    let h ← enter t h (((C.K s).adr.lookup (.inl v)).toList.map fun w => (.given C.t, ⟨w, ⟨(adrs (C.K s) w).idxOf (.inl v) + 1,
      .w (l.getD 0 0), .w c⟩, ⟨.w v.1, l.getD 2 0, .w ψ, .w (l.getD 0 0)⟩, x.map .w, .w 0⟩))
    return (.took (l.getD 2 0) (C.L.findIdx (c ∈ leaves ·) + 1), h, { a with gv := a.gv ++ [(C.t, v, c)] })
  else return (.fail, h, a)
/-- the trial on the sealed or filler part of place q of u fails: another cm, or the note is held -/
def shutT (C : Pub G) (h : Hon U) (v : Ad) (x : Opn Nat) (Y : Bun) (u q : Nat) : M Unit := do
  let e ← got t (h.plans.lookup u)
  let w ← got t ((C.K s).adr.lookup (.inl v))
  let ψ ← (Play.ask .pad ((x.q + 1) :: x.id) : M Nat)
  needAll t (fun m => do
    let b ← eqT (tm (U := U) (.cm e.t (q + 1) (.w v.1) (.w ψ) (e.e.outAt q).v)) (.w m)
    let l ← each (fun z : Hd × NT U => do return z.2.a = w && (← eqT z.2.N.pk (.w v.1)) && (← eqT z.2.x.c (.w m))) h.notes
    return !b || l.any id) Y.cms[x.q]?.toList
def txtOf (o : Nat × (Ad × Nat) × Opn Nat) : List Nat := o.2.2.full.elim [] fun z => [z.1.rcm, o.2.1.1.2, z.1.v, z.2, z.1.pk]
/-- the unopened part of place q of u is a filler, or is under a key of a wallet, which is not k -/
def lockT (C : Pub G) (h : Hon U) (k u q : Nat) : M Unit := do
  let e ← got t (h.plans.lookup u)
  let p ← got t (C.pays.lookup u)
  (p s).outs[(perm e.e.co).getD q 0]?.elim (pure ()) fun o => do
    let w ← got t ((C.K s).adr.lookup o.2.2.1)
    needAll t (fun i => do return !(← eqT (tm (.ek w i)) (.w k))) (List.range 8)
def decT (C : Pub G) (h : Hon U) (a : Aux) (d c : Nat) : M Nat := (a.tab.lookup c).join.elim
  ((a.ups.find? (c ∈ ·.2.pts)).elim (pure 0) fun r => do
    need t (Uniq a)
    let os ← openT P s t C.toHist h r.1.u
    let k ← (Play.ask .rk [d] : M Nat)
    (os.find? (·.2.2.q = r.2.pts.idxOf c)).elim (do lockT s t C h k r.1.u (r.2.pts.idxOf c); return 0) fun o => pure (rd k (txtOf o)))
  fun l => do return rd (← (Play.ask .rk [d] : M Nat)) l
def tabT (D : List Call) (vs : List Nat) : List (Nat × Option (List Nat)) :=
  ((D.zip vs).filter (·.1.1 = .msg)).map fun x => (x.2, some x.1.2)
def stepT (C : Pub G) (h : Hon U) (a : Aux) (q : Query G) : M (Ans G × Hon U × Aux) := match q with
  | .seen i _ => if planned P E s C q then do seenT P E s t C q (← execT P s t C h (i s)) a (i s)
    else pure (.fail, h, a)
  | .unseen d i => do return (.sent [] none 0 false, ← if d = s then execT P s t C h i >>= (keyT (C.K s) · i) else pure h, a)
  | .build .none .. => if planned P E s C q then revealT P E s t C q [] (fun _ => none) (fun _ => true) h a
    else pure (.fail, h, a)
  | .build .block x _ => let ss := (x false).filterMap (·.getLeft?)
    if planned P E s C q ∧ Clear P s (C.add E q) a C.L (C.vers false q) ss ∧ Pubs P (C.add E q) a C.L (C.vers false q) ss then
      revealT P E s t C q (C.vers false q) (fun ys => some (.inr (ss ++ ys : List Bun))) (Fresh P C.L <| ss ++ ·) h a
    else pure (.fail, h, a)
  | .build .merged .. => pure (.fail, h, a)
  | .hear .. => pure (.sent [] none 0 false, h, a)
  | .give v x => (cellAt C.L x).elim (pure (.fail, h, a)) fun y => (a.tab.lookup y.2).join.elim
      ((a.ups.find? (y.2 ∈ ·.2.pts)).elim (pure (.fail, h, a)) fun r => do
        need t (Uniq a)
        let os ← openT P s t C.toHist h r.1.u
        (os.find? (·.2.2.q = r.2.pts.idxOf y.2)).elim
          (do shutT s t C h v x y.1 r.1.u (r.2.pts.idxOf y.2); return (.fail, h, a)) fun o => tryT P s t C h a v x y.1 (txtOf o))
      (tryT P s t C h a v x y.1)
  | .block b => if valid P C.L b a.B then do
      needAll t (fun x : Id U × Nat => do return !(← memT (tm x.1) (((b.filter (·.r = x.2)).map (·.chg)).map .w))) (hidden s C h a)
      needAll t (fun x : Hd × NT U => do return !(← memT x.2.x.c ((C.L.flatMap leaves).map .w))) (newT s C h (lands C a b))
      need t (Uniq a ∧ Kin a (C.L ++ [b]))
      needAll t (fun x : Hd × NT U => do return !(← memT x.2.cell (((a.tab.filter (·.2.isSome)).map (·.1)).map .w)))
        (newT s C h (lands C a b))
      return (.joined (lands C a b), ← enter t h (newT s C h (lands C a b)), a)
    else pure (.fail, h, a)
variable (X : Pub (sig U) → Query (sig U) → Bool)
def gameT : Adv G → Pub G → Hon U → Aux → Play Tag
  | .out b, _, _, _ => .ret b
  | .call (.ask c) k, C, h, a => .ask c.1 c.2 fun v => gameT (k (v, a.B)) C h { a with tab := a.tab ++ tabT [c] [v] }
  | .call (.dec d c) k, C, h, a => decT P s t C h a d c fun g => gameT (k (g, a.B)) C h a
  | .call (.free Y g D) k, C, h, a => each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D fun vs =>
      let B := if Y.group g ⊆ vs then (Y, g) ::ₘ a.B else a.B
      gameT (k (0, B)) C h { a with B := B, tab := a.tab ++ tabT D vs }
  | .query q k, C, h, a => if C.allows E P.M X q then
      stepT P E s t C h a q fun r => gameT (k r.1) (C.after E q r.1) r.2.1 r.2.2
    else gameT (k .refused) (C.after E q .refused) h a
def playT (A : Adv G) : Play Tag := gameT P E s t X A .init ⟨[], [], [], fun _ _ => 0⟩ ⟨[], [], 0, [], [], []⟩
end PrivacyGame.Logged

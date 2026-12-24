import PrunedLedger.CallLists
import Ledger.MintRules
import Ledger.LazyOracleTerms
/-! # The eleven moves. The real game runs Plan, Prove and Accept on a function ω;
Leak runs the same code on terms. -/
namespace PrunedLedger
open Hide
variable (P : Params) (S : Scheme Nat) {U : Nat}

/-- a note is named by its plan (output i of the request, or the change at a fee) or written out -/
inductive NoteName | out (p i : Nat) | change (p fee : Nat) | plain (N : Note Nat)
inductive Payee (U : Nat) | addr (a : Fin U) (k : Nat) | word (pk : Nat)
/-- fresh i is the i-th secret z (new, or used before); chosen z is the adversary's -/
inductive ZName | fresh (i : Nat) | chosen (z : Nat)
structure Ask (U : Nat) where
  (ins : List (Nat × NoteName)) (outs : List (Payee U × Nat)) (pks : Payee U) (w cap : Nat) (vb : Int)
  (id : Nat) (ext : List Nat) (eb : Nat) (text : List Nat)
inductive Move (U : Nat)
  | address (a : Fin U) (k : Nat) | opn (N : NoteName) | list (a : Fin U) (k : Nat) (N : NoteName) (f : Nat)
  | credit (a : Fin U) (k : Nat) (N : NoteName) (ch : Chain) | plan (a : Fin U) (q : Ask U) (z : ZName)
  | release (p : Nat) (ch : Chain) (ℓ fee : Nat) | job (p j : Nat) | jobS (p j : Nat)
  | corrupt (a : Fin U) | steal (p : Nat)
  | walk (p : Nat) (Y : Form)   -- the host compares Y with the terms of plan p
inductive Reply | refuse | words (l : List Nat) | form (Y : Form) (an : Nat)
structure Box where (v : List Inst) (s : List (Nat × Nat × Nat))
/-- The adversary. A witness comes to the box with a list D that holds the calls of its check. -/
inductive Adv (U : Nat) | out (b : Bool) | ask (c : Call) (k : Nat → Adv U)
  | boxV (x : Inst) (w : Wit) (D : List Call) (k : Adv U)
  | boxS (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) (k : Adv U)
  | look (k : Box → Adv U) | move (m : Move U) (k : Reply → Adv U)
def Box.addV (B : Box) (H : Hash Nat) (x : Inst) (w : Wit) (D : List Call) : Box :=
  if ((.pub, [x.id]) :: w.calls P H x ⊆ D ∧ V P H x w) ∨   -- or calls of D compute all its words
      ∀ y ∈ x.prev :: x.A :: x.pairs.flatMap (fun p => [p.1, p.2]) ++ (x.last.map (·.2)).toList, ∃ c ∈ D, y = c.val H
  then { B with v := x :: B.v } else B
def Box.addS (B : Box) (H : Hash Nat) (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) : Box :=
  if s.calls H x.2.2 ⊆ D ∧ Sj P H S x.1 x.2.1 x.2.2 s then { B with s := x :: B.s } else B

/-! ## Honest code, on words or on terms -/
section
variable {W : Type} [NatCast W]
local notation:max "♯" n:max => ((n : Nat) : W)
structure Env (U : Nat) (W : Type) where (H : Hash W) (sk : Fin U → W) (z : Nat → W) (K : Fin U → Keys W)
structure Entry (U : Nat) (W : Type) where (a : Fin U) (q : Req W) (z : W) (dec : W → Nat)
structure Hon (U : Nat) (W : Type) where (plans : List (Entry U W)) (corrupt chosen : List (Fin U))
variable (E : Env U W) (h : Hon U W)
def Entry.plan (e : Entry U W) : Plan W := PrunedLedger.plan P E.H (E.K e.a) e.q e.z e.dec e.q.text
def Entry.co (e : Entry U W) : Nat → Nat → W := coin E.H (E.K e.a) e.q e.z
def Entry.cell (e : Entry U W) (j : Nat) : Cell W := pcell P E.H (E.K e.a) e.q e.z e.dec j
def Entry.eff (e : Entry U W) : Eff W := (e.plan P E).run.eff
def Entry.change (e : Entry U W) (fee : Nat) : Note W :=
  ⟨e.q.pks, e.q.w - fee, (e.eff P E).a (e.q.c P - 1), e.co E 7 2⟩
def Entry.out (e : Entry U W) (i : Nat) : Option (Note W) := e.q.outs[i]?.map fun x =>
  ⟨x.1, x.2, E.H .pad [rho E.H (E.K e.a) e.q e.z e.dec, e.co E 2 (e.q.ins.length + i)], e.co E 3 (e.q.ins.length + i)⟩
def Entry.pairs (e : Entry U W) (ep : Nat) : List (W × W) :=
  (e.plan P E).cells.flatMap fun c => c.acts.map (·.pair E.H c.ρ ep)
/-- the terms of the plan at an epoch and fee, in turn: two an action, then the change -/
def Entry.terms (e : Entry U W) (ep fee : Nat) : List W :=
  (e.pairs P E ep).flatMap (fun p => [p.1, p.2]) ++ [((e.change P E fee).tri E.H).cm E.H]
def Note.zero : Note W := ⟨♯0, 0, ♯0, ♯0⟩
/-- a name without a plan or output stands for the written note of zeros -/
def NoteName.get : NoteName → Note W
  | .out p i => (h.plans[p]?.bind (·.out E i)).getD .zero
  | .change p fee => (h.plans[p]?.map (·.change P E fee)).getD .zero
  | .plain N => ⟨N.pk, N.v, N.ψ, N.rcm⟩
def Payee.get : Payee U → W
  | .addr a k => ((E.K a).full E.H k .zero).pk E.H | .word pk => pk
def Ask.get (q : Ask U) : Req W :=
  ⟨q.ins.map fun x => (x.1, x.2.get P E h), q.outs.map fun x => (x.1.get E, x.2), q.pks.get E,
    q.w, q.cap, q.vb, q.id, q.ext, q.eb, q.text⟩
def ZName.get : ZName → W | .fresh i => E.z i | .chosen z => z
def Hon.add (a : Fin U) (q : Req W) (z : ZName) (dec : W → Nat) : Hon U W :=
  { h with plans := h.plans ++ [⟨a, q, z.get E, dec⟩]
           chosen := match z with | .chosen _ => a :: h.chosen | _ => h.chosen }
def Opening.ser (x : Opening W) : List W := [x.rk, x.B, x.ρ, x.σ, x.o, x.eb]
def Act.ser : Act W → List W
  | .spend N θ => [♯1, N.v, θ, N.ak, N.nk, N.ψ, N.rcm] | .out ak v θ κ s => [♯0, v, θ, ak, κ, s]
def Cell.ser (c : Cell W) : List W :=
  [♯c.acts.length, c.eb, ♯c.new.toNat, ♯c.clear.toNat, c.w, c.cap] ++ c.prev.ser ++ c.acts.flatMap Act.ser ++
    c.vacant ++ [c.γ, c.ρ, c.τ, c.g, c.κs]
def DCell.ser (c : DCell W) : List W :=
  c.acts.flatMap (fun a => [a.N.pk, a.N.rcm]) ++ c.β ++ [c.ζ] ++ (c.fee.map fun f => [f.pk, f.rcm]).getD []
/-- Job: witness and instance of V_j, less anchor, epoch, nullifiers, fee, cm*, paths and reads -/
def Entry.job (e : Entry U W) (j : Nat) : List W :=
  let c := e.q.c P; let vb := if j = 0 then e.q.vb else 0
  [♯e.q.id, ♯(decide (j + 1 = c)).toNat, ♯vb.toNat, ♯(-vb).toNat] ++ (e.cell P E j).ser ++
    [(e.eff P E).a ((j + c - 1) % c), (e.eff P E).a j] ++
    ((e.cell P E j).outs E.H).flatMap fun t => [t.ψ, t.cm E.H]
/-- JobS: r, then witness and instance of S_j; the signature follows -/
def Entry.jobS (e : Entry U W) (j : Nat) : List W :=
  [sigKey E.H (E.sk e.a), (E.K e.a).avk, ♯j, ♯0, ♯(e.q.c P), (e.cell P E j).γ,
    (popen P E.H (E.K e.a) e.q e.z e.dec j).rest E.H] ++ (dcell P E.H (E.K e.a) e.q e.z e.dec j).β ++
    [(e.eff P E).a j, (e.eff P E).tx E.H]
def Entry.steal (e : Entry U W) : List W :=
  nats (e.q.ins.map (·.1)) ++ (e.plan P E).run.cells.flatMap DCell.ser ++ (e.plan P E).cells.flatMap Cell.ser ++
    (e.eff P E).args
/-- What a move without a verdict shows, and the plan whose signature it also shows; none refuses. -/
def Move.shows : Move U → Option (List W × Option (Entry U W))
  | .address a k => some ([(Payee.addr a k).get E], none)
  | .opn N => let N := N.get P E h; some ([N.pk, N.v, N.ψ, N.rcm], none)
  | .list a k N f => some ([♯f, ((E.K a).full E.H k (N.get P E h)).nf E.H f], none)
  | .job p j => h.plans[p]?.bind fun e => if j < e.q.c P then some (e.job P E j, none) else none
  | .jobS p j => h.plans[p]?.bind fun e => if j < e.q.c P then some (e.jobS P E j, some e) else none
  | .corrupt a => if a ∈ h.chosen then none else some ([sigKey E.H (E.sk a), E.sk a], none)
  | .steal p => h.plans[p]?.bind fun e => if e.a ∈ h.corrupt then some (e.steal P E, some e) else none
  | _ => none
def Move.after : Move U → Hon U W
  | .corrupt a => { h with corrupt := a :: h.corrupt } | _ => h
def ZName.Allowed (a : Fin U) : ZName → Prop | .chosen _ => a ∉ h.corrupt | _ => True
instance (a : Fin U) (z : ZName) : Decidable (z.Allowed h a) := by cases z <;> unfold ZName.Allowed <;> infer_instance
end

/-! ## The real game on ω: seeds, z and H -/
def envR (ω : K Tag Nat → Nat) : Env U Nat :=
  let H : Hash Nat := fun t a => ω (.call t a)
  ⟨H, fun a => ω (.atom (2 * a)), fun i => ω (.atom (2 * i + 1)), fun a => keys H S (ω (.atom (2 * a)))⟩
def Entry.sig (E : Env U Nat) (e : Entry U Nat) : Nat := S.sign (sigKey E.H (E.sk e.a)) ((e.plan P E).run.msg E.H)
/-- Y has the values of the terms of plan p at its epoch and fee -/
abbrev Terms (E : Env U Nat) (h : Hon U Nat) (p : Nat) (Y : Form) : Prop :=
  ∃ e ∈ h.plans[p]?, Y.fee ≤ e.q.w ∧ e.terms P E Y.e Y.fee = Y.shows ++ [Y.cms]
def moveR (E : Env U Nat) (h : Hon U Nat) (B : Box) : Move U → Reply × Hon U Nat × Box
  | .walk p Y => (.words [(decide (Terms P E h p Y)).toNat], h, B)
  | .credit a k N ch => (.words [(decide (Accept P E.H (E.K a) ch k (N.get P E h))).toNat], h, B)
  | .plan a q z => if z.Allowed h a ∧ (q.get P E h).Ok P E.H (E.K a) then
      (.words [], h.add E a (q.get P E h) z id, B) else (.refuse, h, B)
  | .release p ch ℓ fee =>
    match h.plans[p]?.bind fun e =>
        if RulesM P ch then prove P E.H (E.K e.a) (e.plan P E) (e.sig P S E) ch ℓ fee else none with
    | none => (.refuse, h, B)
    | some Y => let an := anchor P E.H (ch.take ℓ); let js := List.range Y.eff.c; let tx := Y.eff.tx E.H
      (.form Y.toForm an, h,   -- the box records the statements whose witnesses pass
        ⟨(js.filter fun j => V P E.H (Y.inst P an j) (Y.v j)).map (Y.inst P an) ++ B.v,
         (js.filter fun j => Sj P E.H S (Y.eff.a j) j tx (Y.s j)).map (fun j => (Y.eff.a j, j, tx)) ++ B.s⟩)
  | m => match m.shows P E h with
    | none => (.refuse, h, B)
    | some (l, e) => (.words (l ++ (e.map (·.sig P S E)).toList), m.after h, B)
def gameR (E : Env U Nat) : Adv U → Hon U Nat → Box → Bool
  | .out b, _, _ => b
  | .ask c k, h, B => gameR E (k (c.val E.H)) h B
  | .boxV x w D k, h, B => gameR E k h (B.addV P E.H x w D)
  | .boxS x s D k, h, B => gameR E k h (B.addS P S E.H x s D)
  | .look k, h, B => gameR E (k B) h B
  | .move m k, h, B => let r := moveR P S E h B m; gameR E (k r.1) r.2.1 r.2.2

/-! ## The same moves on terms -/
abbrev T := Tm Tag
def M (α : Type) := (α → Play Tag) → Play Tag
instance : Monad M where
  pure a k := k a
  bind m f k := m fun a => f a k
def each {α β} (f : α → M β) : List α → M (List β)
  | [] => pure [] | a :: l => do let b ← f a; let bs ← each f l; pure (b :: bs)
def shw (x : T) : M Nat := Play.shw x
def dec (x : T) : M Nat := Play.dec x
def eqT (x y : T) : M Bool := Play.test x y
def memT (x : T) (l : List T) : M Bool := do return (← each (eqT x) l).any id
def askAll (D : List Call) : M (Hash Nat) := do
  let vs ← each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D
  return fun t a => ((D.zip vs).lookup (t, a)).getD 0
/-- rs are the decoded r; avk enters terms as the word S.pub r -/
def envT (rs : List Nat) : Env U T :=
  ⟨.h, fun a => .atom (2 * a), fun i => .atom (2 * i + 1),
    fun a => keys .h ⟨fun _ => .w (S.pub (rs.getD a 0)), fun x _ => x, fun _ _ _ => true⟩ (.atom (2 * a))⟩
def treeT (t : Tag) : Nat → List T → T
  | _, [] => .w 0
  | 0, x :: _ => x
  | d + 1, x :: l => .h t [treeT t d ((x :: l).take (2 ^ d)), treeT t d ((x :: l).drop (2 ^ d))]
def forestT (t : Tag) (ls : List (List T)) : T := treeT t P.d' (ls.map (treeT t P.d))
def anchorT (ch : Chain) : T :=
  .h .an [.w (ep P ch.length), forestT P .nd (ch.map fun b => (leaves b).map .w), forestT P .hn
    ((List.range (ep P ch.length)).map fun f => (gaps (F P ch f)).map fun g => .h .gap [.w g.1, .w g.2])]
def nodupT : List T → M Bool
  | [] => pure true | x :: l => do let a ← memT x l; let b ← nodupT l; pure (!a && b)
def okT (K : Keys T) (q : Req T) : M Bool := do
  let a ← nodupT (q.ins.map fun x => (x.2.tri .h).cm .h)
  let b ← each (fun x : Nat × Note T => eqT x.2.pk ((K.full .h x.1 x.2).pk .h)) q.ins
  return 1 ≤ q.n ∧ q.n ≤ P.nmax ∧ q.vb.natAbs ≤ P.M ∧ (∀ x ∈ q.ins, x.2.v ≤ P.M) ∧
    (∀ x ∈ q.outs, x.2 ≤ P.M) ∧ q.cap ≤ q.w ∧ q.w ≤ P.M ∧ a ∧ b.all id ∧
    ((q.ins.map (·.2.v)).sum : Int) - (q.outs.map (·.2)).sum - q.w = q.vb ∧ (q.ins ≠ [] ∨ q.id ≠ 0)
def acceptT (K : Keys T) (ch : Chain) (k : Nat) (N : Note T) : M Bool := do
  let a ← eqT N.pk ((K.full .h k N).pk .h)
  let b ← memT ((K.full .h k N).cm .h) ((ch.flatMap leaves).map .w)
  let c ← each (fun s : Shown => eqT (.w s.tg.1) ((K.full .h k N).nf .h s.e)) (shown P ch)
  return a && b && !c.any id
/-- whether a path and all reads exist, and the number of reads -/
def evidT (ch : Chain) (N : Full T) : M (Bool × Nat) := do
  let i := (← each (fun b => memT (N.cm .h) ((leaves b).map .w)) ch).findIdx id
  let n := ep P ch.length - i / P.E
  let c ← each (fun f => memT (N.nf .h f) ((0 :: F P ch f).map .w)) (List.range' (i / P.E) n)
  return (i < ch.length && !c.any id, n)
def proveT (E : Env U T) (e : Entry U T) (ch : Chain) (ℓ fee : Nat) : M Bool := do
  let a ← each (fun x : Nat × Note T => acceptT P (E.K e.a) ch x.1 x.2) e.q.ins
  let b ← each (fun c : Cell T => each (evidT P (ch.take ℓ)) c.ins) (e.plan P E).cells
  return ℓ ≤ ch.length ∧ a.all id ∧ ep P ℓ ≤ e.q.eb ∧ fee ≤ e.q.cap ∧
    ∀ l ∈ b, l.all (·.1) ∧ (l.map (·.2)).sum ≤ P.K
/-- compare in turn; end at the first difference -/
def allEq : List T → List Nat → M Bool
  | [], [] => pure true
  | x :: l, v :: l' => do if ← eqT x (.w v) then allEq l l' else pure false
  | _, _ => pure false
def walkT (E : Env U T) (h : Hon U T) (p : Nat) (Y : Form) : M Bool := match h.plans[p]? with
  | none => pure false
  | some e => if Y.fee ≤ e.q.w then allEq (e.terms P E Y.e Y.fee) (Y.shows ++ [Y.cms]) else pure false
/-- reads a decoded coin by its last argument: mask 7, order coin 8 i -/
def decT (mask : Nat) (ord : List Nat) : T → Nat
  | .h _ a => match a.getLast? with | some (.w n) => if n = 7 then mask else ord.getD (n / 8) 0 | _ => 0
  | _ => 0
def moveT (rs : List Nat) (h : Hon U T) (B : Box) (m : Move U) : M (Reply × Hon U T × Box) :=
  let E := envT S rs
  match m with
  | .walk p Y => do return (.words [(← walkT P E h p Y).toNat], h, B)
  | .credit a k N ch => do return (.words [(← acceptT P (E.K a) ch k (N.get P E h)).toNat], h, B)
  | .plan a q z => do
    let q := q.get P E h
    if z.Allowed h a ∧ (← okT P (E.K a) q) then
      let mask ← dec (coin .h (E.K a) q (z.get E) 7 0)
      let ord ← each (fun i => dec (coin .h (E.K a) q (z.get E) 0 i)) (List.range q.n)
      return (.words [], h.add E a q z (decT mask ord), B)
    else return (.refuse, h, B)
  | .release p ch ℓ fee => match h.plans[p]? with
    | none => pure (.refuse, h, B)
    | some e => do
      if RulesM P ch ∧ (← proveT P E e ch ℓ fee) then
        let x := e.eff P E
        let A ← each shw x.A
        let ps ← each (fun p : T × T => do return (← shw p.1, ← shw p.2)) (e.pairs P E (ep P ℓ))
        let cms ← shw (((e.change P E fee).tri .h).cm .h)
        let an ← shw (anchorT P (ch.take ℓ))
        let tx ← shw (x.tx .h)
        let Y : Form := ⟨⟨x.n, x.vb, x.id, x.ext, x.memo, A⟩, ℓ, ep P ℓ, ps, fee, cms⟩
        let js := List.range Y.eff.c   -- recorded without a check
        return (.form Y an, h, ⟨js.map (Y.inst P an) ++ B.v, js.map (fun j => (Y.eff.a j, j, tx)) ++ B.s⟩)
      else return (.refuse, h, B)
  | m => match m.shows P E h with
    | none => pure (.refuse, h, B)
    | some (l, e) => do
      let l ← each shw l
      let sg ← each (fun e : Entry U T => do return S.sign (rs.getD e.a 0) (← shw ((e.plan P E).run.msg .h))) e.toList
      return (.words (l ++ sg), m.after h, B)
def gameT (rs : List Nat) : Adv U → Hon U T → Box → Play Tag
  | .out b, _, _ => .ret b
  | .ask c k, h, B => .ask c.1 c.2 fun v => gameT rs (k v) h B
  | .boxV x w D k, h, B => askAll D fun H => gameT rs k h (B.addV P H x w D)
  | .boxS x s D k, h, B => askAll D fun H => gameT rs k h (B.addS P S H x s D)
  | .look k, h, B => gameT rs (k B) h B
  | .move m k, h, B => moveT P S rs h B m fun r => gameT rs (k r.1) r.2.1 r.2.2
/-- Leak first decodes each r. -/
def play (A : Adv U) : Play Tag :=
  each (fun a => dec (sigKey .h (.atom (2 * a)))) (List.range U) fun rs => gameT P S rs A ⟨[], [], []⟩ ⟨[], []⟩
end PrunedLedger

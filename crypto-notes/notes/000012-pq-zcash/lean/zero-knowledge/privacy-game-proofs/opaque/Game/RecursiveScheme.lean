import Game.PrivacyGame
import PrunedLedger.PlanOrderRing
/-! # The recursive design on the pruned ledger, with the ideal proof box of its hiding game, as a scheme of P-IND.
A wallet is an account. Setup lays L + 1 empty blocks, so height t of the game is block L + t of the chain, and
ep(r) is the e of a form. info is (id, ext). Address 0 takes the change. An upload is a form with the statements proved for it; the box lists the statements whose proofs A holds, so joining and
splitting are free. Beyond the design, the scheme has lifts, records for words that A computed (mints), and public rules R. -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable (P : Params) (S : PrunedLedger.Scheme Nat) (U : Nat)
/-- A's calls to H and to the box; each answer shows the box -/
inductive Own | ask (c : Call) | boxV (x : Inst) (w : Wit) (D : List Call)
  | boxS (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) | lift (x : Inst) (ℓ ℓ' : Nat)
  | free (x : Inst) (tx : Nat) (D : List Call)
/-- public rules: what Pay serves (v, info, memo); what nodes accept (chain, its tx): expiry, lanes, mints, order; what
Build takes (kind, L, other forms and uploads less pairs, change, anchor, each with tx): size, life, ids; Serve, and the check of an answer (request,
words, values of the calls it lists, L). Host settings, none = off: epochs a plan lasts; grid of Build's anchors. -/
structure Pubr where
  (pay : Int → Nat × List Nat → List Nat → Bool) (node : Chain → List Nat → Bool)
  (build : Kind → Chain → Multiset (Form × Nat) → Multiset (Form × Nat) → Bool)
  (serve : Hash Nat → List (Nat × Nat) → Chain → List Call × List Nat)
  (hear : List (Nat × Nat) → List Nat → List Nat → Chain → Bool) (last : Nat × List Nat → Option Nat) (grid : Option Nat)
abbrev MBox := Multiset Inst × Multiset (Nat × Nat × Nat)
def mb (B : Box) : MBox := (B.v, B.s)
structure Wal where                                                            -- n addresses given out
  (a : Fin U) (n : Nat) (plans : List (Nat × Entry U Nat)) (reqs : List (Nat × List (Nat × Nat)))
abbrev sig : Sig := ⟨Fin U, K Tag Nat, MBox, Wal U, Nat, Nat × List Nat, Form × Box, Form, Note Nat,
  List (Nat × Nat), List Call × List Nat, List Form, Multiset Form, Own, Nat × MBox⟩
variable {U} (R : Pubr)
def fullChain (L : Chain) : Chain := List.replicate (P.L + 1) [] ++ L
def lastEp (i : Nat × List Nat) (tip : Nat) : Nat := (R.last i).elim (2 ^ P.d') ((tip + P.L) / P.E + ·)
def top (L : Chain) : Nat := P.L + 1 + R.grid.elim L.length fun g => g * (L.length / g)
def Wal.idx (E : Env U Nat) (w : Wal U) (a : Nat) : Nat :=
  ((List.range (w.n + 1)).map fun k => (Payee.addr w.a k).get E).idxOf a
/-- Req.Ok with True in place of its test of distinct cm -/
abbrev Ok' (H : Hash Nat) (K : Keys Nat) (q : Req Nat) : Prop :=
  1 ≤ q.n ∧ q.n ≤ P.nmax ∧ q.vb.natAbs ≤ P.M ∧ (∀ x ∈ q.ins, x.2.v ≤ P.M) ∧
  (∀ x ∈ q.outs, x.2 ≤ P.M) ∧ q.cap ≤ q.w ∧ q.w ≤ P.M ∧ True ∧ (∀ x ∈ q.ins, x.2.pk = (K.full H x.1 x.2).pk H) ∧
  ((q.ins.map (·.2.v)).sum : Int) - (q.outs.map (·.2)).sum - q.w = q.vb ∧ (q.ins ≠ [] ∨ q.id ≠ 0)
/-- Release of the hiding game: Prove, with the statements whose witnesses pass; the openings are the notes made -/
def release (E : Env U Nat) (e : Entry U Nat) (y : Ver) (L : Chain) : Option (Sent (sig U)) :=
  match moveR P S E ⟨[e], [], []⟩ ⟨[], []⟩ (.release 0 (fullChain P L) (P.L + 1 + y.r) y.f) with
  | (.form Y _, _, B) =>
    some ⟨[], some ⟨(Y, B), (List.range e.q.outs.length).filterMap (e.out E), e.q.pks, e.change P E y.f⟩⟩
  | _ => none
def holds (b : List Form) (Y : Form) : Bool :=
  ∃ Z ∈ b, Z.pairs = Y.pairs ∧ Z.cms = Y.cms ∧ Z.e = Y.e ∧ Z.fee = Y.fee ∧ Z.eff.id = Y.eff.id
def words (l : List Form) : List Nat := l.flatMap fun Y => Y.shows ++ [Y.cms]
def blank (Y : Form) : Form := ⟨Y.eff, 0, Y.e, [], Y.fee, 0⟩
/-- the strings, and for a block the forms of L -/
def others (k : Kind) (L : Chain) (ss : List Form) : List Form := ss ++ if k = .block then L.flatten else []
abbrev Apart (ys zs : List Form) : Prop := (words ys).Nodup ∧ ∀ v ∈ words ys, v ∉ words zs
def insts (an : Nat) (Y : Form) : List Inst := (List.range Y.eff.c).map (Y.inst P an)
def scheme : Scheme (sig U) where
  box := 0
  new _ _ a := ⟨a, 0, [], []⟩
  addr ω _ _ ws B := (ws.head?.map fun w => (Payee.addr w.1.a (w.1.n + 1)).get (envR S ω),
    ws.map fun w => { w.1 with n := w.1.n + 1 }, B)
  wake _ _ _ _ B := (some ⟨[], none⟩, [], B)
  pay y p ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let E := envR S ω
    let c := (ws.getD 1 w).1                                                   -- the account that signs
    let g := (((p.ins.map (·.2.v)).sum : Int) - (p.outs.map (·.2)).sum - p.v).toNat   -- w = cap = rest + f
    let e : Entry U Nat := ⟨c.a, ⟨p.ins.map fun x => (c.idx E x.1, x.2), p.outs, (Payee.addr w.1.a 0).get E, g, g,
      p.v, p.info.1, p.info.2, lastEp P R p.info L.length, p.memo⟩, E.z t, id⟩
    if R.pay p.v p.info p.memo ∧ Ok' P E.H (E.K c.a) e.q ∧ (release P S E e y L).isSome
    then (release P S E e y L, [{ w.1 with plans := w.1.plans ++ [(y.u, e)] }], B) else (none, [], B)
  redo y ω _ L ws B := ((ws.head?.bind (·.1.plans.lookup y.u)).bind (release P S (envR S ω) · y L), [], B)
  take x ω _ L ws B := (ws.head?.bind fun w => let E : Env U Nat := envR S ω
    if w.1.idx E x.1 ≤ w.1.n ∧ x.2.v ≤ P.M ∧ Accept P E.H (E.K w.1.a) (fullChain P L) (w.1.idx E x.1) x.2 ∧
      ∀ y ∈ w.2, (y.1, y.2.rcm, y.2.ψ) ≠ (x.1, x.2.rcm, x.2.ψ)                  -- never taken before
    then some (x.2.v, born (fullChain P L) ((x.2.tri E.H).cm E.H) - P.L) else none, [], B)
  ask x lo hi ω t _ ws B := ws.head?.elim (none, [], B) fun w => let E : Env U Nat := envR S ω
    let y := x.elim (fun x => (w.1.idx E x.1, x.2)) fun d => (0, ⟨0, 0, 0, d⟩)  -- decoy d: rcm = d at address 0
    let r := (List.range' lo (hi - lo)).map fun f => (f, ((E.K w.1.a).full E.H y.1 y.2).nf E.H f)
    (some ⟨[r], none⟩, [{ w.1 with reqs := (t, r) :: w.1.reqs }], B)
  hear s y ω _ L ws B := (some (⟨[], none⟩, (ws.head?.bind (·.1.reqs.lookup s)).any     -- Prove reads L alone
    (R.hear · y.2 (y.1.map (·.val (envR (U := U) S ω).H)) L)), [], B)
  serve r ω _ L _ B := (R.serve (envR (U := U) S ω).H r L, [], B)
  build k l ω _ L _ B :=          -- fails on a string without proofs, a repeated word, an upload above the grid; else lifts all
    let H := (envR (U := U) S ω).H; let ss := l.filterMap (·.getLeft?); let ys := (l.filterMap (·.getRight?)).map (·.1)
    if R.build k L ((others k L ss).map fun Z => (Z, Z.eff.tx H) : List _) (ys.map fun Y => (blank Y, Y.eff.tx H) : List _) ∧
      (∀ Z ∈ others k L ss, N1 P Z ∧ N5 P H (· ∈ B.1) (· ∈ B.2) (anchor P H ((fullChain P L).take Z.ℓ)) Z) ∧
      Apart ys (others k L ss) ∧ (R.grid.isSome → ∀ Y ∈ ys, Y.ℓ ≤ top P R L)
    then (some ((ss ++ ys).map ({ · with ℓ := top P R L }) : List Form), [], mb ⟨(ys ++ ss).flatMap
      (insts P (anchor P H ((fullChain P L).take (top P R L)))), (l.filterMap (·.getRight?)).flatMap (·.2.s)⟩ + B)
    else (none, [], B)
  valid b ω L B := let H := (envR (U := U) S ω).H; let ch := fullChain P (L ++ [b])
    Valid P H (· ∈ B.1) (· ∈ B.2) ch ∧ N6 ch ∧ R.node ch ((forms ch).map (·.2.eff.tx H))
  has b x _ _ _ := holds b x.1
  hand x B := (x.1, mb x.2 + B)
  call c ω L B := let H := (envR (U := U) S ω).H
    match c with
    | .ask c => ((c.val H, B), B)
    | .boxV x w D => let B := mb (Box.addV P ⟨[], []⟩ H x w D) + B; ((0, B), B)
    | .boxS x w D => let B := mb (Box.addS P S ⟨[], []⟩ H x w D) + B; ((0, B), B)
    | .lift x ℓ ℓ' =>
      let B := if x ∈ B.1 ∧ x.an = anchor P H ((fullChain P L).take ℓ) ∧ ℓ ≤ ℓ'
        then mb ⟨[{ x with an := anchor P H ((fullChain P L).take ℓ') }], []⟩ + B else B
      ((0, B), B)
    | .free x tx D => let B := if x.outs ⊆ D.map (·.val H) then mb ⟨[x], [(x.A, 0, tx)]⟩ + B else B; ((0, B), B)

/-! ## The further clauses -/
def sideOf (K : Book (sig U)) : Ins (sig U) → Option (Side (sig U) × Nat)
  | .pay _ p r _ => some (p, r) | .redo u r _ => (K.pays.lookup u).map (·, r) | _ => none
/-- on each Pay and Redo: 0 the inputs have one owner; 1 there is an input or an id; 2 any C inputs are together at
most K epochs old (void if K is out of reach) -/
def onPay (K : Book (sig U)) (p : Side (sig U)) (r : Nat) : Fin 3 → Bool
  | 0 => ∀ a ∈ K.owners p.ins, ∀ b ∈ K.owners p.ins, a = b
  | 1 => p.ins ≠ [] ∨ p.info.1 ≠ 0
  | 2 => P.C * 2 ^ P.d' ≤ P.K ∨ ∀ l ∈ p.ins.sublists, l.length ≤ P.C →
      (l.map fun h => r / P.E - (((K.notes.lookup h).map (·.birth)).getD 0 + P.L) / P.E).sum ≤ P.K
/-- the clauses named in c -/
def Xs (c : List (Fin 3)) (C : Pub (sig U)) (q : Query (sig U)) : Bool := match q with
  | .seen i _ => ∀ d, ∀ x ∈ sideOf (C.K d) (i d), ∀ j ∈ c, onPay P (C.K d) x.1 x.2 j
  | .unseen d i => ∀ x ∈ sideOf (C.K d) i, ∀ j ∈ c, onPay P (C.K d) x.1 x.2 j
  | _ => true
/-- host clauses: a Redo stays within the epochs that a plan lasts from the r of its Pay; Build names no r above the grid, in Xh -/
def inTime (K : Book (sig U)) : Ins (sig U) → Bool
  | .redo u r _ => ∀ p ∈ K.pays.lookup u, ∀ k ∈ R.last p.info, ∀ y ∈ K.vers.find? fun y : Ver => y.u = u,
      r / P.E ≤ (y.r + P.L) / P.E + k
  | _ => true
def Xh (C : Pub (sig U)) (q : Query (sig U)) : Bool := match q with
  | .seen i _ => ∀ d, inTime P R (C.K d) (i d) | .unseen d i => inTime P R (C.K d) i
  | .build k .. => k ≠ .none → R.grid.isSome → ∀ d, ∀ y ∈ C.vers d q, P.L + 1 + y.r ≤ top P R C.L | _ => true
def X (C : Pub (sig U)) (q : Query (sig U)) : Bool := Xs P [0, 1, 2] C q && Xh P R C q
end PrivacyGame.Recursive

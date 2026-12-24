import InBand.PrivacyGame
import PrunedLedger.PlanOrderRing
import Mathlib.Logic.Equiv.List
/-! # The recursive design on the pruned ledger, with its proof box, as a scheme of P-IND.
A wallet is an account. Setup lays L + 1 empty blocks, so height t of the game is block L + t of the chain, and
ep(r) is the e of a form. info is (id, ext). Address 0 takes the change. An upload is a form with the statements proved for it; the box lists the statements whose proofs A holds, so joining and
splitting are free. Beyond the design: lifts, records for words that A computed (mints), and public rules R.
With ideal encryption: an address adds one of eight keys; a cell is a fresh name, which a hidden
table opens; memo is the sorted cells, bound to the ring by a record; Take gets a cell on L. -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable (P : Params) (S : PrunedLedger.Scheme Nat) (U : Nat)
/-- A's calls to H and to the box; each answer shows the box -/
inductive Own | ask (c : Call) | boxV (x : Inst) (w : Wit) (D : List Call)
  | boxS (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) | lift (x : Inst) (ℓ ℓ' : Nat)
  | free (x : Inst) (ss : List (Nat × Nat)) (D : List Call) | enc (ek coin : Nat) (N : Note Nat) (txt : Nat) | dec (d c : Nat)
structure Ct where (c ek : Nat) (N : Note Nat) (txt : Nat)                     -- cell, key, plaintext
abbrev Tab := List Ct × List Ct                                                -- A's cells, honest cells
abbrev Opn := Option (Note Nat × Nat) × Nat                                    -- a note and text, a cell
def adr (pk ek : Nat) : Nat := pk.pair ek + 1                                  -- 0 is the void
def pkOf (a : Nat) : Nat := (a - 1).unpair.1
def ekOf (a : Nat) : Nat := if pkOf a = 0 then 0 else (a - 1).unpair.2         -- no pk, no key
/-- what the holder of key k reads in a cell: 0, or 1 + the code of its plaintext; 0 is no key -/
def rd (k : Nat) (z : Option Ct) : Nat :=
  (z.filter (·.ek = k ∧ k ≠ 0)).elim 0 fun z => Encodable.encode [z.N.pk, z.N.v, z.N.ψ, z.N.rcm, z.txt] + 1
/-- seeds beyond the accounts: 0 index word of an Addr, 1 key j of wallet i, 2 cell j of payment i -/
def seed (k i j : Nat) : Nat := U + k.pair (i.pair j)
def name (ω : K Tag Nat → Nat) (k i j : Nat) : Nat := ω (.call .key [ω (.atom (2 * seed U k i j)), 5])
def srt (l : List Nat) : List Nat := l.insertionSort (· ≤ ·)
def Tab.dec (B : Tab) (c : Nat) : Option Ct := (B.1 ++ B.2).find? (·.c = c)
def Tab.res (B : Tab) (x : Opn) : Option (Note Nat) := (x.1.map (·.1)).or ((B.dec x.2).map (·.N))
def sgn (Y : Form) : Nat × Nat × Nat := (Y.eff.a 0, Y.eff.c, Encodable.encode Y.eff.memo)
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
abbrev sig : Sig := ⟨Fin U, K Tag Nat, MBox × Tab, Wal U, Nat, Nat × List Nat, Form × Box, Form, Opn,
  List (Nat × Nat), List Call × List Nat, List Form, Multiset Form, Own, Nat × MBox⟩
variable {U} (R : Pubr)
def fullChain (L : Chain) : Chain := List.replicate (P.L + 1) [] ++ L
def lastEp (i : Nat × List Nat) (tip : Nat) : Nat := (R.last i).elim (2 ^ P.d') ((tip + P.L) / P.E + ·)
def top (L : Chain) : Nat := P.L + 1 + R.grid.elim L.length fun g => g * (L.length / g)
def Wal.idx (E : Env U Nat) (w : Wal U) (a : Nat) : Nat :=
  ((List.range (w.n + 1)).map fun k => (Payee.addr w.a k).get E).idxOf (pkOf a)
/-- Req.Ok with True in place of its test of distinct cm -/
abbrev Ok' (H : Hash Nat) (K : Keys Nat) (q : Req Nat) : Prop :=
  1 ≤ q.n ∧ q.n ≤ P.nmax ∧ q.vb.natAbs ≤ P.M ∧ (∀ x ∈ q.ins, x.2.v ≤ P.M) ∧
  (∀ x ∈ q.outs, x.2 ≤ P.M) ∧ q.cap ≤ q.w ∧ q.w ≤ P.M ∧ True ∧ (∀ x ∈ q.ins, x.2.pk = (K.full H x.1 x.2).pk H) ∧
  ((q.ins.map (·.2.v)).sum : Int) - (q.outs.map (·.2)).sum - q.w = q.vb ∧ (q.ins ≠ [] ∨ q.id ≠ 0)
/-- Release of the hiding game: Prove, with the statements whose witnesses pass; the openings are the notes made -/
def release (ω : K Tag Nat → Nat) (e : Entry U Nat) (y : Ver) (L : Chain) : Option (Sent (sig U)) :=
  let E : Env U Nat := envR S ω; let cell := name U ω 2 y.u; let ℓ := P.L + 1 + y.r; let ks := List.range e.q.outs.length
  let p := plan P E.H (E.K e.a) e.q e.z e.dec (srt ((List.range e.q.text.length).map cell))
  (if Rules P (fullChain P L) then prove P E.H (E.K e.a) p (S.sign (sigKey E.H (E.sk e.a)) (p.run.msg E.H)) (fullChain P L) ℓ y.f
    else none).map fun Y => let an := anchor P E.H ((fullChain P L).take ℓ); let js := List.range Y.eff.c; let tx := Y.eff.tx E.H
    ⟨[], some ⟨(Y.toForm, ⟨(js.filter fun j => V P E.H (Y.inst P an j) (Y.v j)).map (Y.inst P an), sgn Y.toForm ::
        (js.filter fun j => Sj P E.H S (Y.eff.a j) j tx (Y.s j)).map fun j => (Y.eff.a j, j, tx)⟩),
      ks.filterMap fun k => (e.out E k).map fun N => if N.pk = 0 then (some (N, 0), 0) else (some (N, e.q.text.getD k 0), cell k),
      ks.map fun k => (none, cell k), adr e.q.pks 0, some (e.change P E y.f, 0), 0⟩⟩
abbrev HeldProofs (H : Hash Nat) (pv : Inst → Prop) (ps : Nat × Nat × Nat → Prop) (an : Nat) (Y : Form) : Prop :=
  N5 P H pv ps an Y ∧ ps (sgn Y)
def holds (b : List Form) (Y : Form) : Bool :=
  ∃ Z ∈ b, Z.pairs = Y.pairs ∧ Z.cms = Y.cms ∧ Z.e = Y.e ∧ Z.fee = Y.fee ∧ Z.eff.id = Y.eff.id ∧ Z.eff.memo = Y.eff.memo
def words (l : List Form) : List Nat := l.flatMap fun Y => Y.shows ++ [Y.cms]
def blank (Y : Form) : Form := ⟨Y.eff, 0, Y.e, [], Y.fee, 0⟩
/-- the strings, and for a block the forms of L -/
def others (k : Kind) (L : Chain) (ss : List Form) : List Form := ss ++ if k = .block then L.flatten else []
abbrev Apart (ys zs : List Form) : Prop := (words ys).Nodup ∧ ∀ v ∈ words ys, v ∉ words zs
def insts (an : Nat) (Y : Form) : List Inst := (List.range Y.eff.c).map (Y.inst P an)
/-- the scheme on plans that are padded already -/
def scheme : Scheme (sig U) where
  box := (0, [], [])
  new _ _ a := ⟨a, 0, [], []⟩
  addr ω t _ ws B := (ws.head?.map fun w =>
      adr ((Payee.addr w.1.a (w.1.n + 1)).get (envR S ω)) (name U ω 1 w.1.a (name U ω 0 t 0 % 8)),
    ws.map fun w => { w.1 with n := w.1.n + 1 }, B)
  wake _ _ _ _ B := (some ⟨[], none⟩, [], B)
  pay y p ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let E := envR S ω
    let i := p.ins.map fun x => (w.1.idx E x.1, (B.2.res x.2).getD .zero)        -- the payer signs
    let g := (((i.map (·.2.v)).sum : Int) - (p.outs.map (·.2)).sum - p.v).toNat  -- w = cap = rest + f
    let e : Entry U Nat := ⟨w.1.a, ⟨i, p.outs.map fun o => (pkOf o.1, o.2), (Payee.addr w.1.a 0).get E, g, g,
      p.v, p.info.1, p.info.2, lastEp P R p.info L.length, (List.range p.memo.length).map (p.txts.getD · 0)⟩, E.z t, id⟩
    if R.pay p.v p.info p.memo ∧ Ok' P E.H (E.K w.1.a) e.q ∧ (release P S ω e y L).isSome
    then (release P S ω e y L, [{ w.1 with plans := w.1.plans ++ [(y.u, e)] }], B.1, B.2.1,
      B.2.2 ++ (List.range p.memo.length).filterMap fun k => (e.out E k).map fun N =>
        ⟨name U ω 2 y.u k, ekOf (p.outs.getD k (0, 0)).1, N, p.txts.getD k 0⟩) else (none, [], B)
  redo y ω _ L ws B := ((ws.head?.bind (·.1.plans.lookup y.u)).bind (release P S ω · y L), [], B)
  take x ω _ L ws B := (ws.head?.bind fun w => (B.2.res x.2).bind fun N => let E : Env U Nat := envR S ω
    if (if x.2.1.isSome then w.1.idx E x.1 = 0 else                             -- the rest, or a cell on L under a's key
        x.2.2 ∈ L.flatten.flatMap (·.eff.memo) ∧ ∀ z ∈ B.2.dec x.2.2, z.ek = ekOf x.1) ∧
      w.1.idx E x.1 ≤ w.1.n ∧ N.v ≤ P.M ∧ Accept P E.H (E.K w.1.a) (fullChain P L) (w.1.idx E x.1) N ∧
      ∀ y ∈ w.2, ∀ N' ∈ B.2.res y.2, (N'.pk, N'.rcm, N'.ψ) ≠ (N.pk, N.rcm, N.ψ)  -- never taken before
    then some (N.v, born (fullChain P L) ((N.tri E.H).cm E.H) - P.L) else none, [], B)
  ask x lo hi ω t _ ws B := ws.head?.elim (none, [], B) fun w => let E : Env U Nat := envR S ω
    let y := x.elim (fun x => (w.1.idx E x.1, (B.2.res x.2).getD .zero)) fun d => (0, ⟨0, 0, 0, d⟩)
    let r := (List.range' lo (hi - lo)).map fun f => (f, ((E.K w.1.a).full E.H y.1 y.2).nf E.H f)
    (some ⟨[r], none⟩, [{ w.1 with reqs := (t, r) :: w.1.reqs }], B)
  hear s y ω _ L ws B := (some (⟨[], none⟩, (ws.head?.bind (·.1.reqs.lookup s)).any     -- Prove reads L alone
    (R.hear · y.2 (y.1.map (·.val (envR (U := U) S ω).H)) L)), [], B)
  serve r ω _ L _ B := (R.serve (envR (U := U) S ω).H r L, [], B)
  build k l ω _ L _ B :=          -- fails on a string without proofs, a repeated word, an upload above the grid; else lifts all
    let H := (envR (U := U) S ω).H; let ss := l.filterMap (·.getLeft?); let ys := (l.filterMap (·.getRight?)).map (·.1)
    if R.build k L ((others k L ss).map fun Z => (Z, Z.eff.tx H) : List _) (ys.map fun Y => (blank Y, Y.eff.tx H) : List _) ∧
      (∀ Z ∈ others k L ss, N1 P Z ∧ HeldProofs P H (· ∈ B.1.1) (· ∈ B.1.2) (anchor P H ((fullChain P L).take Z.ℓ)) Z) ∧
      Apart ys (others k L ss) ∧ (R.grid.isSome → ∀ Y ∈ ys, Y.ℓ ≤ top P R L)
    then (some ((ss ++ ys).map ({ · with ℓ := top P R L }) : List Form), [], mb ⟨(ys ++ ss).flatMap
      (insts P (anchor P H ((fullChain P L).take (top P R L)))), (l.filterMap (·.getRight?)).flatMap (·.2.s)⟩ + B.1, B.2)
    else (none, [], B)
  valid b ω L B := let H := (envR (U := U) S ω).H; let ch := fullChain P (L ++ [b])
    (Rules P ch ∧ ∀ x ∈ forms ch, HeldProofs P H (· ∈ B.1.1) (· ∈ B.1.2) (anchor P H (ch.take x.2.ℓ)) x.2) ∧ N6 ch ∧ R.node ch ((forms ch).map (·.2.eff.tx H))
  has b x _ _ _ := holds b x.1
  hand x B := (x.1, mb x.2 + B.1, B.2)
  call c ω L B' := let H := (envR (U := U) S ω).H; let B := B'.1
    match c with
    | .ask c => ((c.val H, B), B')
    | .enc k r N x => let c := H .pub [k, r, N.pk, N.v, N.ψ, N.rcm, x]; ((c, B), B, B'.2.1 ++ [⟨c, k, N, x⟩], B'.2.2)
    | .dec d c => ((rd (H .key [d, 5]) (B'.2.dec c), B), B')                   -- d opens the cells under H(d, 5)
    | .boxV x w D => let B := mb (Box.addV P ⟨[], []⟩ H x w D) + B; ((0, B), B, B'.2)
    | .boxS x w D => let B := mb (Box.addS P S ⟨[], []⟩ H x w D) + B; ((0, B), B, B'.2)
    | .lift x ℓ ℓ' =>
      let B := if x ∈ B.1 ∧ x.an = anchor P H ((fullChain P L).take ℓ) ∧ ℓ ≤ ℓ'
        then mb ⟨[{ x with an := anchor P H ((fullChain P L).take ℓ') }], []⟩ + B else B
      ((0, B), B, B'.2)
    | .free x ss D => let B := if x.outs ⊆ D.map (·.val H) then mb ⟨[x], ss.map (x.A, ·)⟩ + B else B; ((0, B), B, B'.2)
/-- groups: c = max(k, ⌈(n + 1) / C⌉) -/
def groups (n k : Nat) : Nat := max k ((n + P.C) / P.C)
/-- **The scheme**: Pay fills c groups with voids and c cells -/
def padded : Scheme (sig U) := { scheme P S R with
  pay := fun y p ω t L ws B => let n := p.ins.length + p.outs.length; let c := groups P n p.memo.length
    (scheme P S R).pay y ⟨p.ins, p.outs ++ .replicate (P.C * c - n) (0, 0), p.v, p.info, .replicate c 1,
      p.txts ++ .replicate (P.C * c - n) 0⟩ ω t L ws B }

/-! ## The further clauses -/
def sideOf (K : Book (sig U)) : Ins (sig U) → Option (Side (sig U) × Nat)
  | .pay _ p r _ => some (p, r) | .redo u r _ => (K.pays.lookup u).map (·, r) | _ => none
/-- on each Pay and Redo: 0 the inputs are the payer's; 1 there is an input or an id; 2 any C inputs are together at
most K epochs old (void if K is out of reach) -/
def onPay (K : Book (sig U)) (p : Side (sig U)) (r : Nat) : Fin 3 → Bool
  | 0 => ∀ a ∈ K.owners p.ins, a = p.w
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
/-- Shared keys: seen addresses, the new one counted, share a wallet in K0 iff in K1 -/
def shared (C : Pub (sig U)) : Query (sig U) → Bool
  | .seen i _ => ∀ w ∈ (C.K false).who (i false), ∀ w' ∈ (C.K true).who (i true), (i false).common = [0] →
      ∀ x ∈ (C.K false).adr, ∀ y ∈ (C.K true).adr, x.1.isLeft → x.1 = y.1 → (x.2 = w ↔ y.2 = w')
  | _ => true
/-- 0 is no address: a matter of form -/
def named : Ins (sig U) → Bool | .pay _ p .. => ∀ o ∈ p.outs, o.2.2.1 ≠ .inl 0 | _ => true
def formed : Query (sig U) → Bool | .seen i _ => ∀ d, named (i d) | .unseen _ i => named i | _ => true
/-- Own inputs, Ground, Age, Shared keys, on the game in band -/
def XW (C : Pub (sig U)) (q : Query (sig U)) : Bool := (inBand q && formed q) && (Xs P [0, 1, 2] C q && shared C q)
end PrivacyGame.Recursive

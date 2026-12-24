import SeedRecovery.WalletDefinition
/-! The variant of the wallet without the ledger property Base (Section 7 of the page: no bound prefix, no index rule), executable. The c words sigma + F(ovk, A_r) end the memo; on the rest Accept is the full wallet's. -/
namespace LedgerRules.ChainCircuits.SeedWallet
structure Pay0 (W : Type) where
  s : Str W
  sg : W
  lab : Option Nat       -- some i: fat
  text : List W
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W)
def strip (b : Body W) : Body W := { b with memo := b.memo.take (b.memo.length - b.As.length) }
def sgW (h : Hd W) (r : Nat) : W := (h.memo.drop (h.memo.length - h.As.length)).getD r (zero o)
namespace Ver
def enc0 (vr : W) (s : Str W) (sg : W) : List W × W := X.enc s.ek (X.coin o (X.ovk o vr) (X.fp o s.pk (X.hr o s)) sg)
def ch0 (vr : W) (s : Str W) (sg : W) : W := X.chOf o (X.enc0 o vr s sg)
def sgP (vr A : W) : W := X.cut 8 (X.F o 21 [X.ovk o vr, A])
def payE0 (vr : W) (w : W × W × W) (A : W) (n : Note W) (y : Pay0 W) : Ent W := let s := y.s; let ch := X.ch0 o vr s y.sg
  match y.lab with
  | some i => ⟨⟨X.lab o s.sa i, X.oT o vr (X.lab o s.sa i) w, some (X.tag o 13 (s.es.getD i (zero o)) (zero o) w)⟩, X.box o ch n y.text,
      s.ts.getD i (zero o) :: (X.mask o 19 [X.ovk o vr, A] [ch] ++ X.mask o 20 [ch, A] [s.pk, X.hr o s] ++ (X.enc0 o vr s y.sg).1)⟩
  | none => ⟨⟨X.tag o 12 ch (zero o) w, X.oT o vr (X.tag o 12 ch (zero o) w) w, none⟩, X.box o ch n y.text, []⟩
def payOk0 (vr : W) (n : Note W) (y : Pay0 W) : Bool := let s := y.s
  n == X.note o s.pk (X.fp o s.pk (X.hr o s)) (X.ch0 o vr s y.sg) n.psi n.v (X.ht o y.text) && n.pk != zero o && X.v0 ≤ n.v && y.text.length == X.t &&
  X.ok s.ek && s.es.length == X.V && s.ts.length == X.V && y.lab.all (· < X.V)
def cellE0 (vr : W) (q : SReq W) (a : (Cell W × Option (Pay0 W)) × Nat) : Option (Ent W × W × List (Line W)) :=
  let A := q.hd.As.getD a.2 (zero o); let w := X.nonce o q.hd.branch q.hd.till q.hd.As.length A
  match a.1.2, (outsOfCell a.1.1).filter (!isVoid o ·) with
  | none, [] => let b := X.blank o (X.chg o vr) A; some (⟨⟨b.1, X.oT o vr b.1 (w false), none⟩, b.2, []⟩, X.cut 8 (X.F o 22 [X.chg o vr, A]), [])
  | some y, [n] => if X.payOk0 o vr n y then some (X.payE0 o vr (w y.lab.isSome) A n y, X.xor y.sg (X.sgP o vr A),
      [⟨a.2, n, X.hr o y.s, X.ch0 o vr y.s y.sg, y.text, y.lab.isSome⟩]) else none
  | _, _ => none
def check0 (au vr : W) (q : SReq W) (z : W) (ys : List (Option (Pay0 W))) : Option (List (Line W)) := do
  let n ← q.chg o P
  let es ← (q.cells.zip ys).zipIdx.mapM (X.cellE0 o vr q)
  guard (q.lo == 0 && q.cells.length == q.hd.As.length && q.plain && ys.length == q.cells.length && X.fit q.hd.branch q.hd.till &&
    q.hd.n.toNat == X.C * q.cells.length && q.cells.all (·.blinds.length == X.C) && n == X.feeN o P au vr z n.psi n.v &&
    q.hd.memo == X.put o (X.rcd o (X.chg o vr) n.psi [putV o n.v, z]) (es.map (·.1)) ++ es.map (·.2.1))
  pure (es.flatMap (·.2.2))
def Rec0 (au vr : W) (ch : List (List (Body W))) : List (Ev W) := X.Rec o P Hs au vr (ch.map (·.map strip))
/-- the payer, from vr, the body and the string: (k, t_i, u_i) for each place of cell r that recomputes -/
def hand (vr : W) (s : Str W) (i : Nat) (b : Body W) (r : Nat) : List (W × W × W) := let ρ := X.row o 0 0 (strip b) r
  let ch := X.ch0 o vr s (X.xor (sgW o b.toHd r) (X.sgP o vr ρ.A))
  (ρ.prs.filterMap (X.opn o s.pk (X.fp o s.pk (X.hr o s)) ch ρ.e.box)).map fun n => (X.kk o ch n.1.psi, s.ts.getD i (zero o), X.lab o s.sa i)
def opnK (pk fp k : W) (bx : List W) (g : W × W) : Option (Note W × List W) :=
  match X.mask o 10 [k, g.1] bx with
  | x :: text => let n : Note W := ⟨pk, g.2, o.H DomainTagNumber.rcm [o.H tsd (X.sdIn o k fp (X.getV x) (X.ht o text)), g.2], X.getV x⟩
    if (X.off 20 || X.v0 ≤ n.v) && (X.off 21 || n.cm o == g.1) then some (n, text) else none
  | [] => none
/-- the payee, from its keys, the body and what was handed: index, note, text -/
def take0 (au vr : W) (h : W × W × W) (b : Body W) (r : Nat) : List (Nat × Note W × List W) := let ρ := X.row o 0 0 (strip b) r
  let j := X.un (X.xor h.2.1 (X.tP o (X.ik o vr) h.2.2)) % 2 ^ 56; let pk := pkJ o P au vr j
  (ρ.prs.filterMap (X.opnK o pk (X.fp o pk (X.hr o (X.adr o P au vr j))) h.1 ρ.e.box)).map (j, ·)
end Ver
end LedgerRules.ChainCircuits.SeedWallet

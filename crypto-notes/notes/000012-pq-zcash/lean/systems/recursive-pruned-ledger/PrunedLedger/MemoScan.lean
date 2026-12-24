import PrunedLedger.RecursiveDesign
/-! Memo and Scan. Keys, ciphertexts and texts are single words; G i is a tag of its own. -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 4000
/-- a KEM: gen, enc, dec and a test wf of keys; dec gives an Option, none when it rejects -/
structure Kem where
  (gen : Nat → Nat × Nat) (enc : Nat → Nat → Nat × Nat) (dec : Nat → Nat → Option Nat) (wf : Nat → Bool)
variable (H : Hash Nat) (Q : Kem)
def G (i : Nat) (a : List Nat) : Nat := H .memo (i :: a)
/-- word n of pad number i -/
def pad (i n : Nat) (a : List Nat) : Nat := G H (20 + i) (n :: a)
def inner (k : Nat) : Bool := k % 2 = 1
abbrev OfVersion (k par : Nat) : Prop := k / 2 % 128 = par % 128
structure Acct where (avk vr : Nat)
/-- a payee: string, coin, value, text -/
structure Pay where (k pk at' ke ξ v text : Nat) (own : Bool) deriving DecidableEq
variable (a : Acct) (par : Nat)
namespace Acct
def keys : Keys Nat := ⟨a.avk, H .key [a.vr, 3], fun k => H .key [a.vr, 1, k], fun k => H .key [a.vr, 2, k], fun _ => none⟩
def pk (k : Nat) : Nat := ((a.keys H).full H k ⟨0, 0, 0, 0⟩).pk H
def ik : Nat := G H 0 [par, a.vr]
def ovk : Nat := G H 1 [par, a.vr]
def xk : Nat := G H 2 [par, a.vr]
def pair (i : Nat) : Nat × Nat := Q.gen (G H 3 [par, a.ik H par, i])
def pick (k : Nat) : Nat := G H 4 [par, a.ik H par, k] % 8
/-- the string of address k, as a payee with no payment -/
def str (k : Nat) : Pay :=
  ⟨k, a.pk H k, G H 5 [par, a.ik H par, k, a.pk H k], (a.pair H Q par (a.pick H par k)).1, 0, 0, 0, false⟩
end Acct
def fpOf (k pk hr : Nat) : Nat := G H 8 [par, k, pk, hr]
def noteOf (fp pk ξ v text hr ψ : Nat) : Note Nat := ⟨pk, v, ψ, G H 11 [G H 9 [ξ, fp, v, G H 10 [text], hr], ψ]⟩
def cmOf (N : Note Nat) : Nat := (N.tri H).cm H
namespace Pay
variable (y : Pay)
def hr : Nat := G H 7 [G H 6 [y.ke], y.pk, y.at']
def fp : Nat := fpOf H par y.k y.pk (y.hr H)
def fpCalls : List Call := [(.memo, [6, y.ke]), (.memo, [7, G H 6 [y.ke], y.pk, y.at']), (.memo, [8, par, y.k, y.pk, y.hr H])]
def note (ψ : Nat) : Note Nat := noteOf H (y.fp H par) y.pk y.ξ y.v y.text (y.hr H) ψ
def enc (cm pl : Nat) : Nat × Nat := Q.enc y.ke (G H 12 [a.ovk H par, y.fp H par, cm, pl])
def entry (cm pl : Nat) : List Nat :=
  let c := y.enc H Q a par cm pl; let hc := G H 13 [c.1]; let μ := G H 14 [c.2, G H 6 [y.ke], hc]
  [c.1, y.k ^^^ pad H 0 0 [μ], pl ^^^ pad H 0 1 [μ], y.ξ ^^^ pad H 6 0 [μ, cm],
    μ ^^^ pad H 1 0 [a.ovk H par, hc], y.pk ^^^ pad H 7 0 [μ, cm], y.hr H ^^^ pad H 2 0 [a.ovk H par, hc, cm],
    y.v ^^^ pad H 3 0 [y.ξ, hc], y.k ^^^ pad H 3 1 [y.ξ, hc], pl ^^^ pad H 3 2 [y.ξ, hc], y.text ^^^ pad H 3 3 [y.ξ, hc]]
end Pay
variable (x : Eff Nat)
def parOf : Nat := x.memo.getD 0 0
/-- the whole entries after par and the record -/
def entries : List (List Nat) :=
  (List.range ((x.memo.length - 5) / 11)).map fun i => (x.memo.drop (5 + 11 * i)).take 11
/-- word n of (rcm*, w, k', v') -/
def record (n : Nat) : Nat := x.memo.getD (n + 1) 0 ^^^ pad H 4 n [parOf x, a.xk H (parOf x), x.a (x.c - 1)]
def rest (ψ : Nat) : Note Nat := let k := record H a x 2; let v := record H a x 3
  ⟨a.pk H k, v, ψ, G H 11 [G H 15 [parOf x, a.xk H (parOf x), k, v], ψ]⟩
abbrev Void (N : Note Nat) : Prop := N.pk = 0 ∧ N.v = 0
def first (ps : List Pay) (N : Note Nat) : Option Pay := ps.find? fun y => y.note H (parOf x) N.ψ = N
/-- the payee that the device displays for an output -/
def displayed (ps : List Pay) (N : Note Nat) : Option Pay :=
  if N = rest H a x N.ψ ∨ Void N then none else (first H x ps N).filter (!·.own)
def outsOf (R : Run Nat) : List (Note Nat × Nat) := (R.acts.zipIdx.filter (!·.1.spend)).map fun o => (o.1.N, o.2)
/-- the own notes that have value; the fee note counts with w - cap -/
def ownCount (R : Run Nat) (ps : List Pay) : Nat :=
  ((outsOf R).filter fun o => (displayed H a R.eff ps o.1).isNone ∧ o.1.v ≠ 0).length +
    (R.lastFee.filter fun f => f.w - f.cap ≠ 0).toList.length
abbrev D5 (r : Row) (R : Run Nat) (ps : List Pay) : Prop := let x := R.eff; let par := parOf x
  par ∈ r.vers ∧ x.memo.length = 5 + 11 * x.c ∧
  (∃ f ∈ R.lastFee, f.rcm = record H a x 0 ∧ f.w = record H a x 1 ∧ f.pk = a.pk H (record H a x 2)) ∧
  (∀ o ∈ outsOf R, o.1 = rest H a x o.1.ψ ∨ Void o.1 ∨ ∃ y ∈ first H x ps o.1,
    y.entry H Q a par (cmOf H o.1) o.2 ∈ entries x ∧ Q.wf y.ke ∧ OfVersion y.k par ∧ inner y.k = y.own ∧
    (y.own → y.pk = a.pk H y.k)) ∧
  ownCount H a R ps ≤ 4

variable (Y : Form)
/-- the end of In and Out -/
def finish (e : List Nat) (k hr μ : Nat) (p : Nat × Nat) : Option (Nat × Note Nat) :=
  let hc := G H 13 [e.getD 0 0]; let pk := e.getD 5 0 ^^^ pad H 7 0 [μ, p.1]; let ξ := e.getD 3 0 ^^^ pad H 6 0 [μ, p.1]
  let w := fun n => e.getD (7 + n) 0 ^^^ pad H 3 n [ξ, hc]
  let N := noteOf H (fpOf H par k pk hr) pk ξ (w 0) (w 3) hr p.2
  if pk = a.pk H k ∧ w 1 = k ∧ Y.pairs[w 2]?.map (·.1) = some p.1 ∧ cmOf H N = p.1 then some (k, N) else none
def scanIn (e : List Nat) (i : Nat) : Option (Nat × Note Nat) :=
  (Q.dec (a.pair H Q par i).2 (e.getD 0 0)).bind fun ss =>
    let μ := G H 14 [ss, G H 6 [(a.pair H Q par i).1], G H 13 [e.getD 0 0]]; let k := e.getD 1 0 ^^^ pad H 0 0 [μ]
    if inner k = false ∧ a.pick H par k = i then
      Y.pairs[e.getD 2 0 ^^^ pad H 0 1 [μ]]?.bind (finish H a par Y e k ((a.str H Q par k).hr H) μ) else none
def scanOut (e : List Nat) : Option (Nat × Note Nat) :=
  let hc := G H 13 [e.getD 0 0]; let μ := e.getD 4 0 ^^^ pad H 1 0 [a.ovk H par, hc]; let k := e.getD 1 0 ^^^ pad H 0 0 [μ]
  if inner k then Y.pairs[e.getD 2 0 ^^^ pad H 0 1 [μ]]?.bind fun p =>
    finish H a par Y e k (e.getD 6 0 ^^^ pad H 2 0 [a.ovk H par, hc, p.1]) μ p else none
def change : Note Nat := ⟨a.pk H (record H a Y.eff 2), record H a Y.eff 1 - Y.fee, Y.eff.a (Y.eff.c - 1), record H a Y.eff 0⟩
/-- Scan of a form by a reader that knows the versions vs -/
def scan (vs : List Nat) : List (Nat × Note Nat) := let par := parOf Y.eff
  if par ∈ vs then
    (entries Y.eff).flatMap (fun e =>
      (List.range 8).filterMap (scanIn H Q a par Y e) ++ (scanOut H a par Y e).toList) ++
    (((Y.cms, change H a Y) :: Y.pairs.map fun p => (p.1, rest H a Y.eff p.2)).filter fun p => cmOf H p.2 = p.1).map
      fun p => (record H a Y.eff 2, p.2)
  else []
end PrunedLedger.M

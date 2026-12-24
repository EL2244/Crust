import LedgerSpec.Statement
import LedgerSpec.TickHistory
/-! Delivery for the scanning wallet. LIMITS. A simplified layout: every field is a word, one
format, one length of text; shown indices lie below 2^128, change above. Coins, fillers, zeros, order of entries and the fee are free; the second worth is
the fee note's, not its cap (the folded record is not modelled). The KEM and the map from j to a key are ANY functions; that Decaps agrees on this ciphertext
is a premise. True of THIS reader only: a reader that tests more finds less, so added tests do NOT carry (one that caps the first worth is such; built tests that cap
only against a change kept). Drawn ties the halves of a key pair. Found is not credited (a floor and a test of history apply). Nothing is claimed of
secrecy, of a member's share in vr, or of telling payment from own change in what scan finds. built is run by the screening device or by honest host code.
OUTSIDE: joint presses, plans under a throw-away account, privacy, cost, archives of memos. -/
namespace PrimeDesign
structure Kem where (g : Nat) (ix : W → W → Nat) (gen : W → W × W) (enc : W → W → W × W) (dec : W → W → Option W)
variable (Q : Kem)
def F (k : W) (t : Nat) (x : List W := []) : Pg W := h .wf (k :: num t :: x)
/-- Key pair i (ek, dk) of an account; a payee line: string (j, pk, ek), coins, value, text; its entry and rcm. -/
def keys (a : Acct) (i : Nat) : Pg (W × W) := do pure (Q.gen (← F (← F a.vr 0) 1 [num i]))
structure Payee where (j pk ek r mu : W) (v : Nat) (text : W)
def Payee.entry (z : W) (y : Payee) : Pg (List W × W) := do
  let e := Q.enc y.ek y.mu; let k ← F e.2 2 [e.1, z]
  pure ([e.1, ← F k 12, y.j ^^^ (← F k 3), y.r ^^^ (← F k 4 [y.pk]), num y.v ^^^ (← F y.r 5), y.pk ^^^ (← F y.r 13), y.text ^^^ (← F y.r 6)],
    ← F y.r 7 [num y.v, y.text])
/-- The memo's words: length, z, two worths, version, mark, entries, whose count follows from the shape; other memos are not read. -/
def entries (x : Eff) : List (List W) := let m := pack x.memo; let n := max 1 (x.rks.length - if x.ins = [] then 5 else 4)
  if m.length = 6 + 7 * n ∧ m.getD 4 0 = 1 then (List.range n).map fun i => (m.drop (6 + 7 * i)).take 7 else []
def mark (a : Acct) (x : Eff) : Pg Bool := do let m := pack x.memo; pure (entries x ≠ [] ∧ m.getD 5 0 = (← F (← F a.vr 8) 14 [m.getD 1 0]))
/-- Note t of the record (0: change, 1: fee note; one index), but for psi. -/
def record (a : Acct) (x : Eff) (t : Nat) : Pg Note := do
  let m := pack x.memo; let ok ← F a.vr 8; let f := fun i => F ok i [m.getD 1 0, num t]
  pure ⟨(← a.addr ((← F ok 9 [m.getD 1 0]) ||| 2 ^ 255)).2.2, (m.getD (2 + t) 0 ^^^ (← f 10)).toNat, 0, ← f 11⟩
/-- Every new note with value is the record's, or is shown as paid and has its entry in the memo. -/
def built (G : Group) (x : Eff) (l : List Payee) : Pg Unit := do
  let es ← l.mapM (·.entry Q ((pack x.memo).getD 1 0)); let o ← record G.acct x 0; let f ← record G.acct x 1
  need ((← mark G.acct x) ∧ es.map (·.1) ⊆ entries x ∧ (∀ u ∈ l, u.j.toNat < 2 ^ 128) ∧ ∀ y ∈ G.items, let n := y.o.at 0
    (y.role = .fee → n = f) ∧ (y.role = .out → n.v = 0 ∨ n = o ∨ y.own = none ∧ n ∈ (l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩))
/-- What a reader with the account's export finds in one body of epoch y. -/
def scan (a : Acct) (b : Body) (y : Nat) : Pg (List Note) := do
  let x := b.eff; let ik ← F a.vr 0; let t ← x.txid
  let ins ← (entries x).mapM fun e => (List.range Q.g).mapM fun i => do (Q.dec (← keys Q a i).2 (e.getD 0 0)).toList.mapM fun K => do
    let w := (e.getD · 0); let k ← F K 2 [w 0, (pack x.memo).getD 1 0]; let j := w 2 ^^^ (← F k 3); let pk := (← a.addr j).2.2
    let r := w 3 ^^^ (← F k 4 [pk]); let v := w 4 ^^^ (← F r 5); let o := Note.mk pk v.toNat t (← F r 7 [v, w 6 ^^^ (← F r 6)])
    pure (if w 1 = (← F k 12) ∧ Q.ix ik j = i ∧ j.toNat < 2 ^ 128 ∧ w 5 ^^^ (← F r 13) = pk then [o] else [])
  let ch ← [y, y - 1].mapM (((← record a x 1).at t).change b.fee); let o := (← record a x 0).at t
  let l := ins.flatten.flatten.flatten ++ if (← mark a x) ∧ b.chg ∈ (← ch.mapM (·.cm)) then o :: ch else []
  pure (((l.zip (← l.mapM (·.cm))).filter (·.2 ∈ b.words)).map (·.1))
/-- Once mined, at any fee and by any prover, a WHOLE press's notes with value are found: kept ones by the payer; others by the payer, or they match
a line, and by EACH matching line its payee finds them. -/
def Found (hist : Cfg → Hist) : Prop := ∀ Q c E acc bs D N r, c.Ok → (world c (hist c) acc bs D N).run E = some r → Extracted r acc bs →
  let L := (world c (hist c) acc bs D N).log E
  Pair E L ∨ Slip L ∨ ∃ B, Funds c E L r B ∧ ∀ p ∈ r.shown, ∀ l, p.whole → (built Q p.grp p.eff l).run E = some () → ∀ g ∈ B, p.eff = g.b.eff →
    let Has := fun a o => ∃ s ∈ (scan Q a g.b (c.ep g.ht)).run E, o ∈ s
    Has p.grp.acct g.chg ∧ (∀ y ∈ p.grp.items, y.role = .out → y.own ≠ none → y.o.v = 0 ∨ Has p.grp.acct (y.o.at g.t)) ∧
    ∀ o ∈ g.made c, let Is := fun u : Payee => u ∈ l ∧ ((u.entry Q ((pack p.eff.memo).getD 1 0)).run E).map (u.pk, u.v, ·.2) = some (o.1.pk, o.1.v, o.1.rcm)
      (o.1.v = 0 ∨ Has p.grp.acct o.1 ∨ ∃ u, Is u) ∧ ∀ u, Is u →
      ∀ a q k, let i := Q.ix (E.H (.wf, [a.vr, 0])) u.j; i < Q.g → (a.addr u.j).run E = some q → q.2.2 = u.pk → (keys Q a i).run E = some k →
      Q.dec k.2 (Q.enc u.ek u.mu).1 = some (Q.enc u.ek u.mu).2 → Has a o.1
/-- What a reader finds was made there, at one of its addresses (perhaps listed twice: credit a cm once). -/
def Finds : Prop := ∀ Q c E L (g : Page) a y, Spelled E L (g.ok c) () → ∀ s ∈ (scan Q a g.b y).run E, Pair E (L ++ (scan Q a g.b y).log E) ∨ Slip L ∨
  ∀ o ∈ s, o ∈ (g.made c).map (·.1) ∧ ∃ j, ∃ q ∈ (a.addr j).run E, q.2.2 = o.pk
end PrimeDesign

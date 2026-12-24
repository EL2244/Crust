import LedgerSpec.SetNames
/-! Keys, notes, descriptors, roots. -/
namespace PrimeDesign
def MAX : Nat := 2100000000000000
def val (s : Str) : Nat := s.foldr (fun b r => b.toNat + 256 * r) 0
/-- Bytes as words: the length, then 32 bytes a word. -/
def pack (s : Str) : List W := num s.length :: (List.range ((s.length + 31) / 32)).map fun i => num (val ((s.drop (32 * i)).take 32))
structure Note where (pk : W) (v : Nat) (psi rcm : W) deriving DecidableEq
def Note.cm (o : Note) : Pg W := h .cm [o.rcm, o.pk, num o.v, o.psi]
/-- A new note's psi is the txid t of the transaction that makes it. -/
def Note.at (o : Note) (t : W) : Note := { o with psi := t }
def mkey (o : Note) (nk cm : W) : Pg W := h .mk [o.rcm, nk, cm]
def nf (mk : W) (e : Nat) : Pg W := h .nf [mk, num e]
/-- rk of a spend (au = the note's ak) and of an output. -/
def rkIn (theta cm ak : W) : Pg W := do h .rk [← h .sp [theta, cm], ak]
def rkOut (theta rcm pk : W) (v : Nat) (au : W) : Pg W := do h .rk [← h .ou [theta, rcm, pk, num v], au]
/-- An opening of an rk; an output's rk does not read psi. -/
structure Act where (spend : Bool) (o : Note) (theta au : W) deriving DecidableEq
def Act.rk (y : Act) : Pg W := do need (y.o.v ≤ MAX); if y.spend then do rkIn y.theta (← y.o.cm) y.au else rkOut y.theta y.o.rcm y.o.pk y.o.v y.au
/-- fcw of the fee note o (change may be folded into its worth); hidden: em, the last anchor epoch approved; fm, the fee's cap. -/
def Note.fcw (o : Note) (au : W) (em fm : Nat) : Pg W := do
  need (em < 2 ^ 64 ∧ fm ≤ o.v); h .fcw [← h .fm [num o.v, ← h .fb [o.pk, o.rcm], num em, num fm], au]
/-- The fee note after the fee; it hashes the anchor's epoch e. -/
def Note.change (o : Note) (fee e : Nat) : Pg Note := do pure { o with v := o.v - fee, rcm := ← h .cg [o.rcm, num e] }
/-- Provers turn a pair as they like; validators take it ascending. -/
def turn (b : Bool) (p : W × W) : W × W := if b then p.swap else p
def asc (p : W × W) : W × W := turn (p.2 < p.1) p
def dRoot (rk t : W) (p : W × W) : Pg W := h .dg [rk, t, p.1, p.2]
def fRoot (fcw : W) (fee : Nat) (chg : W) (vb : Int) (e : Nat) (t : W) : Pg W := h .fee [fcw, num fee, chg, .ofInt 256 vb, num e, t]
/-- An approved word: (true, fcw) or (false, rk). Its root under the sighash m; the approval list c grown from c0. -/
abbrev Link := Bool × W
def aRoot (m : W) (x : Link) : Pg W := h (if x.1 then .af else .au) [x.2, m]
def links (c0 : W) (l : List Link) : Pg W := l.foldlM (fun c x => h .c [c, num x.1.toNat, x.2]) c0
/-- The leaf of a key (for long keys a digest, which vf opens) and its upgrade word; 0 is an empty place. -/
def leaf (k : Str × W) : Pg W := h .kl (pack k.1 ++ [k.2])
/-- An account: scheme, t of up to 16 distinct keys (each with an upgrade word), viewing root. -/
structure Acct where (alg t : Nat) (ks : List (Str × W)) (vr : W) deriving DecidableEq
def Acct.avk (a : Acct) : Pg W := do
  need (a.alg < 256 ∧ 1 ≤ a.t ∧ a.t ≤ a.ks.length ∧ a.ks.length ≤ 16 ∧ (a.ks.map (·.1)).Nodup ∧ (a.ks.map (·.2)).Nodup ∧
    ∀ k ∈ a.ks, k.1.length = 32)
  h .pol [num a.alg, num a.t, ← tree .kn (fun l => pure (l.headD 0)) 1 4 (← a.ks.mapM leaf), ← h .hv [a.vr]]
/-- (ak, nk, pk) of the address with index i. -/
def Acct.addr (a : Acct) (i : W) : Pg (W × W × W) := do
  let ak ← h .ak [← a.avk, ← h .prf [a.vr, i, 0]]; let nk ← h .prf [a.vr, i, 1]
  pure (ak, nk, ← h .pk [ak, nk])
end PrimeDesign

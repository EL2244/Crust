import Validator.ValidatorParts.Sig
/-! What owners ask after a chain, when it must pass, what paying means; the host as it shows itself. -/
namespace ByteValidator
/-- Notes on account a, each with its word bl; payments (ow, v), the rest less fee to own; parts; anchor l; the places that sign;
salt starts the seeds of dummies (any value; kept secret, it keeps strangers from filing their names first);
fr g holds the free words of group g (blinds, keys, salts, masks, cap, lmax: any values). -/
structure Wish where
  (a : Acct) (ins : List (Note × Str)) (outs : List (Str × Nat)) (own : Str) (parts : List Str) (fee l : Nat) (seats : List Nat)
  (salt : Nat) (fr : Nat → Nat → Wd 32)
namespace Wish
variable (c : Cfg) (w : Wish) (ch : Chain)
def rest : Nat := (w.ins.map (·.1.v)).sum - (w.outs.map (·.2)).sum - w.fee
/-- z holds the keys of the seats. No name of a note is filed; the pool covers the notes (else Broken); numbers are in range;
32 actions and 2^16 bytes always fit, e may allow more. -/
def Guard (z : List Str) (e : Nat × Nat) : Prop := let n := w.parts.length; let C := (n + 1) / 2; let v := (w.ins.map (·.1.v)).sum
  let t := ch.len; let b := 11 + 129 * n + 32 * C + 420 * ((C + 7) / 8) + 180 * max w.a.t (min C (c.br t).rs) + (w.parts.flatten).length
  (w.a.Fits ∧ 0 < w.a.t ∧ w.seats.length = w.a.t ∧ z.length = w.a.t ∧ w.seats.Nodup ∧
    ∀ s ∈ w.seats.zip z, s.1 < 16 ∧ ∃ r, w.a.pl s.1 = .key (vk s.2) r) ∧
  ((w.ins.map (·.1)).Nodup ∧ ∀ i ∈ w.ins, i.1.Fits ∧ i.2.length = 32 ∧ i.1.ak = H {w.a with bl := i.2}.akc ∧
    (∃ u < w.l, i.1.cm c ∈ ch.born c u) ∧ ∀ f < 1024, i.1.nf c f ∉ ch.file c f) ∧
  (w.own.length = 64 ∧ (∀ o ∈ w.outs, o.1.length = 64) ∧ (∀ p ∈ w.parts, p.length < 2 ^ 19) ∧
    0 < w.fee ∧ (w.outs.map (·.2)).sum + w.fee ≤ v ∧ v < 2 ^ 51 ∧ v ≤ ch.pool c) ∧
  (n = 2 * C ∧ w.ins.length ≤ n ∧ w.outs.length < n ∧ w.a.t ≤ C ∧ n ≤ max 32 e.1 ∧ b ≤ max (2 ^ 16) e.2 ∧ (c.br t).price * b ≤ w.fee) ∧
  w.l ≤ t ∧ t < w.l + c.life ∧ t + c.delay < 2 ^ 25 ∧ c.era (t + c.delay) < 1023 ∧ c.ix w.l ≤ (c.br t).K
/-- ch' has one form more: it shows a name of each note, and makes change, then the payments. -/
def Paid (ch' : Chain) : Prop := ∃ x s, ch'.txs = ch.txs ++ [(x, s)] ∧ (∀ i ∈ w.ins, ∃ j, x.Shows c j i.1) ∧
  (x.fee, x.l, x.vbal, s.tp, s.parts) = (w.fee, w.l, 0, [], w.parts) ∧ ((w.own, w.rest) :: w.outs).zipIdx.map
    (fun (o, j) => (H (cmc c o.1 ((H (x.alc (j / 2))).take 32) (j % 2) o.2)).take 62) <+: x.cms
/-- The strings under the dummies' names that the host may try. -/
def Tried (s : Str) : Prop := let e := c.ix w.l; ∃ i ≤ (ch.file c e).length + (ch.file c (e + 1)).length + 2 * w.parts.length,
  ∃ f ∈ [e, e + 1], s ∈ [dmc c (le 32 (w.salt + i)) f, two 12 0 (H (dmc c (le 32 (w.salt + i)) f)) []]
end Wish
/-- What may be asked of the next block: a payment; or a mint or none. That it was done. -/
abbrev Ask := Wish ⊕ Option Mint
def Asks (c : Cfg) (ch : Chain) (z : List Str) (e : Nat × Nat) (w : Ask) : Prop := let t := ch.len; t < min (2 ^ 25) c.stop ∧
  w.elim (·.Guard c ch z e) fun o => ∀ m ∈ o, m.ow.length = 64 ∧ m.v < 2 ^ 51 ∧ m.v ≤ (c.br t).sub ∧ c.Open (c.br t) (t + c.delay + 1)
def Done (c : Cfg) (ch ch' : Chain) (w : Ask) : Prop := w.elim (·.Paid c ch ch') fun o => ch'.txs = ch.txs ∧
  ∀ m ∈ o, ∃ x ∈ ch'.mints, (x.t, x.ow, x.v) = (ch.len, m.ow, m.v)
/-- Compiled code: lim gives the actions and bytes that a lone form may have after ANY chain; pay reads chain and log, takes the first free
seeds, marks its nonce strings, asks one press a seat; close seals and gives the block. -/
structure Host (W : Warden) where
  (X : Type) (lim : Cfg → W.Files → Br → Nat × Nat) (pay : Cfg → W.Files → Log → List Str → Ask → Q (X × List (Req 1)))
  (close : X → List (List Str) → Q Str)
end ByteValidator

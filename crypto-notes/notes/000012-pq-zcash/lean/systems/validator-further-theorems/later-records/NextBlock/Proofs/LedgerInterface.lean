import NextBlock.Code.ChainLimits
import Acceptance.AcceptanceProofs.JoinWords
/-! What the ledger gives after any chain. -/
namespace ByteValidator
variable {X : Type} (c : Cfg) (nf : Nets X) (hm : Str) (d : Deal)
/-- Group g: the whole relation on explicit data; the shape. b is the branch, z the keys of the seats. -/
structure Deal.Has (b : ℕ) (z : List Str) (g : ℕ) : Prop where
  rel : RelFull c hm (d.x g) (d.O.po c d.ch hm g) (d.O.wit c d.ch g) (d.O.seat c d.ch g) (d.O.more c d.ch g)
  tie : Tie (fun _ => True) (d.x g) (portsOf (d.O.po c d.ch hm g)) ∧ d.O.po c d.ch hm g < 2 ^ 14464
  key : (d.O.seat c d.ch g).k = d.O.fr g 1 ∧ (d.O.seat c d.ch g).Y = vk (z.getD g (d.O.fr g 5))
  fit : let x := d.x g; (x.fill (zero 420) []).Fits ∧ x.g = g ∧ (x.n + 1) / 2 = d.O.C ∧ x.R = d.O.R c d.ch ∧ x.pid = c.pid ∧ x.br = b ∧ x.step < 2 ∧
    x.step < (nf.net.steps.getD b []).length ∧ x.K = ((nf.kit b).at x.step).tb.K ∧ x.recs.flatten.length < 2 ^ 32
  same : let x := d.x g; let u := d.x 0; x.pre = u.pre ∧ x.recs = u.recs ∧ x.nx = u.nx ∧ x.nr = u.nr ∧ x.m = u.m ∧ x.step = u.step
/-- On k, from V's state v, ledger and rules take the block with any stubs, approvals and seal; it parses to ch'. -/
def Deal.Block (v : VS) (b L : ℕ) (ch' : Chain) (k : Log) : Prop := ∀ (st as : ℕ → Str) (sl : Str), (∀ g < d.O.C, (st g).length = 420 ∧ st g = st (8 * (g / 8)) ∧
  (as g).length = if g < d.O.R c d.ch then 180 else 0) → sl.length ≤ L → d.ch.add c (d.blk st as sl) = some ch' ∧ ∃ s m q, v.s.step c nf.net k (d.blk st as sl) = some (s, q) ∧ q.br = b ∧
    more c nf.net (nf.kit b).rules k v.s s v.m (d.blk st as sl) q = .ok m ∧ q.ys.map (·.st) = [(List.range d.O.C).map fun g => (d.x g).fill (st g) (as g)] ∧
    (rlog q.cols).map (·.1) = some [(List.range d.O.C, sl)]
/-- Guard, on V's own limits. -/
def Wish.Gd (w : Wish) (ch : Chain) (z : List Str) (e : Lim) : Prop := let n := w.parts.length; let C := (n + 1) / 2; let v := (w.ins.map (·.1.v)).sum
  let t := ch.len; let b := 11 + 129 * n + 32 * C + 420 * ((C + 7) / 8) + 180 * max w.a.t (min C (c.br t).rs) + (w.parts.flatten).length
  (w.a.Fits ∧ 0 < w.a.t ∧ w.seats.length = w.a.t ∧ z.length = w.a.t ∧ w.seats.Nodup ∧
    ∀ s ∈ w.seats.zip z, s.1 < 16 ∧ ∃ r, w.a.pl s.1 = .key (vk s.2) r) ∧
  ((w.ins.map (·.1)).Nodup ∧ ∀ i ∈ w.ins, i.1.Fits ∧ i.2.length = 32 ∧ i.1.ak = H {w.a with bl := i.2}.akc ∧
    (∃ u < w.l, i.1.cm c ∈ ch.born c u) ∧ ∀ f < 1024, i.1.nf c f ∉ ch.file c f) ∧
  (w.own.length = 64 ∧ (∀ o ∈ w.outs, o.1.length = 64) ∧ (∀ p ∈ w.parts, p.length < 2 ^ 19) ∧
    0 < w.fee ∧ (w.outs.map (·.2)).sum + w.fee ≤ v ∧ v < 2 ^ 51 ∧ v ≤ ch.pool c) ∧
  (n = 2 * C ∧ w.ins.length ≤ n ∧ w.outs.length < n ∧ w.a.t ≤ C ∧ n ≤ e.n ∧ b ≤ e.bytes ∧ e.price * b ≤ w.fee) ∧
  w.l ≤ t ∧ t < w.l + c.life ∧ t + c.delay < 2 ^ 25 ∧ c.era (t + c.delay) < 1023 ∧ c.ix w.l ≤ e.K
def Wish.Lists (w : Wish) (ch : Chain) (s : Str) : Prop := ch.Pub c (w.ins.map (·.1)) s ∨ w.Tried c ch s
def LedAny : Prop := ∀ {X : Type} (M : Mods X) c nf hm g r bs v ch (w : Wish) z e L g0 ms, after M c nf g r bs = some v → parse c bs = some ch → limL c nf L (c.br ch.len) = some e →
  c.Sane ∧ ch.len < c.stop ∧ (c.word ch.len).length ≤ 33 → w.Gd c ch z e → ¬ Pair nmf (w.Lists c ch) → let b := c.no (c.br ch.len).bd
  (b ≤ nf.ks.length ∧ v.R.seals.length < 2 ^ 33 ∧ v.R.octets.length ≤ 2 ^ 40 ∧ v.R.apps.length ≤ 2 ^ 40) ∧ (deal c nf.net g bs w).Goes Sa (fun d h _ =>
    (d.ch = ch ∧ d.O.toWish = w ∧ w.a.t ≤ d.O.R c ch ∧ d.O.R c ch ≤ min d.O.C 16 ∧ d.O.C < 2048) ∧ (∀ g < d.O.C, d.Has c nf hm b z g) ∧
    ∃ ch', w.Paid c ch ch' ∧ ∀ k, h.Le k → d.Block c nf v b L ch' k) (2 ^ 30) g0 ms 0
/-- A block with no form: all of V takes it, on any larger log; the report stands. -/
def QuietAny : Prop := ∀ {X : Type} (M : Mods X) c nf g r bs v ch e L g0 ms o, after M c nf g r bs = some v → parse c bs = some ch → limL c nf L (c.br ch.len) = some e → 2 ^ 16 ≤ e.bytes →
  c.Sane → (c.word ch.len).length ≤ 33 → Asks c ch [] (0, 0) (.inr o) → (quietQ c nf.net g bs o).Goes Sa (fun y h _ => (∃ ch', ch.add c y = some ch' ∧ Done c ch ch' (.inr o)) ∧ ∀ k, h.Le k → ∃ v', v.step M c nf k y = .ok v' ∧ v'.R = v.R) (2 ^ 30) g0 ms 0
end ByteValidator

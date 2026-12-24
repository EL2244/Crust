import Validator.ValidatorParts.Main
/-! A wallet's data for the honest chain: a mint, empty blocks, a payment with change. -/
namespace ByteValidator
/-- The note of value v on account a (one seat, place ps, word Y) is minted in the first block and spent in block t on anchor l:
v1 to ow1, the fee, the change to ow0; s seeds the dummy, p0 and p1 are the parts, th, k, ke, nu the prover's words. -/
structure Wal where
  a : Acct
  (ps v v1 fee cap lmax l t : Nat)
  (Y uw nk rcm mr s ow0 ow1 p0 p1 th k ke nu : Str)
namespace Wal
variable (W : Wal) (c : Cfg)
def note : Note := ⟨H W.a.akc, W.nk, W.rcm, (H (bn (2 ^ 38) (le 8 0))).take 32, 0, W.v⟩
def mint : Mint := ⟨0, 0, H (W.note.owc c), W.v⟩
def plan : Plan := ⟨W.th ++ zero 8 ++ (le 2 (2 ^ W.ps) ++ le 2 0), W.ow0, zero 64, wd (W.note.cm c) 0, zero 64, H W.a.po, 2, 0, W.v - W.v1, W.cap, W.lmax⟩
def names (f : Nat) : List Str := [W.note.nf c f, name (H (dmc c W.s f))]
def form : Form := let a := name (H (W.plan c).B); let al := (H (bn (2 ^ 39) (H (bn 1 a)))).take 32; let e := c.ix W.l
  ⟨W.t, W.l, 2, W.fee, W.l % 2 ^ 15 + 2 ^ 15 * W.fee, 2, 0, 0, 0, [W.p0.length, W.p1.length], [a],
    [(H (cmc c W.ow0 al 0 (W.v - W.v1 - W.fee))).take 62, (H (cmc c W.ow1 al 1 W.v1)).take 62], W.names c e ++ if c.pb W.l then W.names c (e + 1) else []⟩
section
variable {X : Type} (fl : Nets X) (L fee l t n : Nat)
def Time : Prop := c.delay < l ∧ l ≤ t ∧ t < l + c.life ∧ t < l + 2 ^ 15 ∧ t + c.delay < 2 ^ 25 ∧ c.era (t + c.delay) < 1023
def NetOk : Prop := c.Ok ∧ c.b0.bd.length = 32 ∧ 0 < c.b0.rs ∧ ((fl.net.steps.getD 0 []).take 1).map (fun z => (z.1, z.2.length)) = [(fl.k0.tb.K, 32)] ∧
  c.ix l ≤ fl.k0.tb.K ∧ fl.k0.tb.K < 1023
/-- n bounds the bytes that the floor prices. -/
def Caps : Prop := let R := fun i => fl.k0.rules.r[i]!; let T := c.ix l
  t + 1 < 2 ^ 32 ∧ L < 2 ^ 27 ∧ 280 + n + L ≤ R 9 ∧ R 5 * n ≤ fee ∧ 2 < R 7 ∧ (0 < R 10 ∧ 0 < R 11 ∧ 0 < R 12 ∧ 0 < R 15) ∧
  R 21 + R 22 + R 24 + R 26 + R 28 + cd T (R 25) + cd T (R 29) ≤ R 14
instance : Decidable (Time c l t) := by unfold Time; infer_instance
instance : Decidable (NetOk c fl l) := by unfold NetOk; infer_instance
instance : Decidable (Caps c fl L fee l t n) := by unfold Caps; infer_instance
end
/-- Widths, ranges, times; the caps admit the chain with a seal of L bytes; the two filed names differ; all lies in the first branch. All but the account's shape is decidable. -/
structure Ok {X : Type} (fl : Nets X) (L : Nat) : Prop where
  acct : W.a.Fits ∧ W.a.t = 1 ∧ W.ps < 16 ∧ W.a.pl W.ps = .key W.Y W.uw
  len : [W.Y, W.nk, W.rcm, W.mr, W.s, W.ow0, W.ow1, W.th, W.k, W.ke, W.nu].map List.length = [48, 32, 32, 12, 32, 64, 64, 32, 32, 32, 32] ∧
    W.p0.length < 2 ^ 19 ∧ W.p1.length < 2 ^ 19
  val : W.v < 2 ^ 51 ∧ W.v ≤ c.b0.sub ∧ 0 < W.fee ∧ W.fee ≤ W.cap ∧ W.cap + W.v1 ≤ W.v ∧ W.l ≤ W.lmax ∧ W.lmax < 2 ^ 56
  time : Time c W.l W.t
  net : NetOk c fl W.l
  caps : Caps c fl L W.fee W.l W.t (899 + W.p0.length + W.p1.length)
  names : (W.names c (c.era W.t)).Nodup
  first : ∀ z ∈ c.brs, W.t < z.t0
end Wal
end ByteValidator

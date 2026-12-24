import Hiding.Code.BundleCloser
import NextBlock.Code.ChainLimits
/-! Cores, their statements, headers, names. -/
namespace ByteValidator
variable (c : Cfg) (fl : theN.Files) (g : Log) (bs : List Str) (ch : Chain)
/-- In format: V's reader gives the bytes back; ranges. -/
def Fmt (κ : Str) : Prop := let k := coreOf c (κ ++ zero 96)
  k.enc = κ ++ zero 96 ∧ 2 ≤ k.n ∧ k.n < 4096 ∧ k.R ≤ 16 ∧ k.l < 2 ^ 25 ∧ k.fee < 2 ^ 51 ∧ k.vbal.natAbs < 2 ^ 51
/-- A wallet's form with its signed data. -/
def Form.In (f : Form) (s : Signed) : Prop := s.Fits ∧ (s.n, s.ex, s.vbal, s.as, s.outs, s.net.take 32) = (f.n, f.ex, f.vbal, f.as, f.cms.tail, c.pid ++ [0]) ∧
  (2 ≤ f.n ∧ f.n < 4096 ∧ s.R ≤ 16 ∧ f.l < 2 ^ 25 ∧ f.fee < 2 ^ 51 ∧ f.vbal.natAbs < 2 ^ 51) ∧ (f.ex < 2 ^ 32 ∧ s.tp.length < 2 ^ 16) ∧
  f.cms.map List.length = .replicate f.n 62 ∧ f.nf.map List.length = .replicate (if c.pb f.l then 2 * f.n else f.n) 32
/-- mine's statements on the blocks below l, tests dropped, stubs blank; stubs cut from s: by form, one an octet, then R approvals. -/
def stm (κ : Str) : List Stmt := let net := (Raws.of fl).load.net; let k := coreOf c (κ ++ zero 96); let s := stateOf c net g (bs.take k.l)
  let a := s.anc.head!; let F := s.files[c.ix k.l]!; let k := {k with rt := a.1, zid := (zid g k.l a.2 F.fw).get!}
  (List.range ((k.n + 1) / 2)).map fun i => {k.st c net F (dig g 1 rNx k.enc).get! i with stub := zero 420}
def stubbed : List (List Stmt) → Str → List Stmt
  | [], _ => []
  | l :: L, s => let o := 420 * ((l.length + 7) / 8); let a := fun x : Stmt => if x.g < x.R then sl s (o + 180 * x.g) 180 else []
    l.map (fun x => {x with stub := sl s (420 * (x.g / 8)) 420, as := a x}) ++ stubbed L (s.drop (o + 180 * l.head!.R))
/-- The next block with columns u, its header made from V's state. -/
def redo (u : List Str) : Str := let net := (Raws.of fl).load.net; let s := stateOf c net g bs; let y := le 4 (s.len + 1)
  let s := (s.step c net g (zf 196 y ++ body u)).elim s (·.1); let a := s.anc.head!; let F := s.files[min (c.ix s.len) 1023]!
  SealLevels.fit 164 (y ++ tipOf c bs ++ a.1 ++ F.nr.1 ++ if s.len = c.stop then zero 32 else (zid g s.len a.2 F.fw).get!) ++ (hc 12 (u.zipIdx.flatMap fun z => hc z.2 z.1) ++ body u)
/-- No action shows a name of era x that an earlier one filed in x. -/
def Chain.Fresh := (ch.forms.flatMap (·.slots c)).Pairwise fun a b => ∀ y ∈ a.filed c, (c.era a.t, some y) ∉ [(b.e, b.nf0), (b.e + 1, b.nf1)]
/-- Asks lie in S, outputs in P. A call of role ρ, or one chained to an earlier one. -/
def Pg.Only {α : Type} (S : Pt → Prop) (P : α → Prop) : Pg 0 α → Prop
  | out o => P o
  | ask p k => S p ∧ ∀ a, (k a).Only S P
  | press .. => False
def Role (ρ : String) (p : Pt) : Prop := p[0]! = 4 ∧ (p[1]! % 2 = 1 → sl p 8 40 = role ρ)
end ByteValidator

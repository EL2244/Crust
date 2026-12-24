import WalletProgram.CallList
import LedgerRules.LaneDeviceAddresses
/-! Places, keys and messages of LawL on the net, over a clean list a. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe _root_.Lane
variable (S : Setup) (a : Cs)
/-- the clauses of Setup.Ok that the safety laws read (no header, room or opaque branch clause) -/
structure OkSetup : Prop where
  tab : S.T.ok ∧ S.T.rows.head? = some S.b0 ∧ S.rowFrom.length + 1 = S.T.rows.length ∧ S.rowFrom.Pairwise (· < ·) ∧ S.T.cap = 8
  par : ∀ b ∈ S.T.rows, b.par.Ok ∧ let f (P : ChainCircuits.Par) := (P.lgE, P.L, P.lag, P.dI, P.dH, P.MAX, P.pid, P.vt.on); f b.par = f S.b0.par ∧ b.par.vt.on = false ∧ b.par.own = false
  lane : S.c.off = 0 ∧ S.c.P.h = hB S.net.H (fun _ => true) ∧ S.c.up = W4.toNat ∧ S.c.dn = W4.ofNat
  num : S.o.num = numW ∧ S.o.lt = W4.lt
  size : S.c.P.num = id ∧ S.b0.d ≤ 6
/-- p is the policy of k; the lane text has the same t and n, and no time-locked leaf -/
structure KeyOk (k : Key) (p : Quo W4) : Prop where
  (pol : polQ S.o S.b0.d 1 p ⊆ a.D) (au : p.au S.o S.b0.d = k.au) (t : p.t.toNat = k.t)
  z : ∀ z ∈ k.z, z.th = k.t ∧ z.th' = 0 ∧ z.keys.length = p.ks.length ∧ z.keys ≠ [] ∧ z.keys.Nodup ∧ ∀ x ∈ z.less ++ z.keys, x < 2 ^ 256
def At (p : Quo W4) (k : Key) (j : Nat) (v : W4) : Prop := (∃ y ∈ p.ks[j]?, v = y.1) ∨ ∃ z ∈ k.z, ∃ u ∈ z.keys[j]?, v = .ofNat u
def MsgP (k : Key) (m x : W4) : Prop := (∃ y ∈ a.D, S.o.H y.1 y.2 = m) ∧ ∀ au q, Ran S.o S.b0.par a.D (au, q) → q.tau = none → q.msg S.o S.b0.par = m → au = k.au ∧ q.hd.m S.o S.b0.par = x
def MsgL (k : Key) (m x : W4) : Prop := let Q := (S.c.lim a.B).P; ∃ z ∈ k.z, ∃ (f : Eff Nat) (mu lam br e g : Nat), hMu Q f = some mu ∧ Q.h 16 [br, e, x.toNat] = some f.ctx ∧
  Q.h tMsg [mu, lam] = some g ∧ m = .ofNat g ∧ lam ∈ (view S.net S.o z k.vr).leaves.map (lw S.net)
def Msg (k : Key) (m x : W4) : Prop := MsgP S a k m x ∨ MsgL S a k m x
end LedgerRules.HushGames.OnceLinks

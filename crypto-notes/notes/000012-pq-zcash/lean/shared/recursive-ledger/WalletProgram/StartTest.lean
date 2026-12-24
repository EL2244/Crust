import WalletProgram.Instances
/-! The host's test at start: its dials lie where the games are proved. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
/-- the dials of one row; memo format 10 (the KEM on a bounded number of samples) is not among the formats this test admits -/
def rowOk (a : List String) : Bool := parts ((kv a "off").getD "") == [""] && kn a "ts" == 1 && kn a "hd" != 0 && kn a "two" 1 != 1 && kn a "age" == 0 && (parts ((kv a "vers").getD "2")).all (num · != 10)
def parOk (P : Par) : Bool := (0 < P.C ∧ P.C ≤ 60) ∧ P.L < P.E ∧ (P.lgE ≤ P.dH ∧ P.dH ≤ 62) ∧ ((P.maxN + 2) * P.MAX.toNat < 2 ^ 64 ∧ P.maxN < 2 ^ 16) ∧ (2 * P.maxN + 1 ≤ P.room ∧ P.room ≤ 2 ^ P.dI) ∧ 0 < P.lgE ∧ P.lag + 1 < P.E ∧ P.own = false
/-- as: what dial reads; bs: what confOf reads -/
def startOk (as bs : List String) (p : Nat) : Bool := let d := dial as; let c := confOf d bs p; let f (P : Par) := ([P.lgE, P.L, P.lag, P.dI, P.dH], [P.MAX, P.pid])
  decide (rowOk as ∧ rowOk (rowKeys as) ∧ parOk (d.sel false).P ∧ parOk (d.sel true).P ∧ d.eo = false ∧ d.ccs = [] ∧ d.builtLane.isSome ∧ d.P.dH - d.P.lgE ≤ 24 ∧ f (dial0 as).P = f (dial0 (rowKeys as)).P ∧ (dial0 (rowKeys as)).H.hs.start = d.H.hs.start) &&
  decide (kn bs "r" < 2 ^ 32 ∧ kn bs "dq" 4 ≤ 6 ∧ c.tb.ok ∧ c.tb.cap = 8 ∧ d.nb (d.sel false).P.branch = false)
/-- the standard dials, with L and the row's signer free -/
def stdL (as bs : List String) (p : Nat) : Bool := let d := dial0 as; let P := d.P; let c := confOf d bs p
  decide (([P.C, P.lgE, P.L, P.lag, P.dI, P.room, P.dH, P.maxN, P.D], [P.branch, P.pid, P.win], P.own) = ([4, 12, P.L, 511, 25, 65536, 32, 4095, 8], [1, 0, 2], false)) &&
  decide (kn as "up" = 0 ∧ kn as "lanes" 1 = 2 ∧ kn as "evmax" (2 ^ 21) = 2 ^ 21 ∧ d.he = false ∧ d.st.isSome ∧ c.tb.live ∧ (0 < c.m ∧ c.m ≤ 10 ^ 4) ∧ c.fin = 100 ∧ 0 < kn as "m" (kn as "C" 3) ∧ 1024 ≤ kn as "K" 32)
def stdRow (u : Signer) (v : List Nat) (as bs : List String) (p : Nat) : Bool := stdL as bs p && let c := confOf (dial0 as) bs p
  [c.life.g, c.life.deep, c.life.span, kn as "hd", kn as "m"] == [8, 10, 56, 13, 8] && c.tb.rows.all fun b => b.au == u && [b.r, b.tmax, b.d, b.nst, b.cap] == v && b.memo.map (·.1.s.ver) == [2]
/-- the recursive row with L free and the wallet's standard life; the spread row -/
def stdOk := stdRow .recSig [16, 16, 4, 32, 4095]
def stdA := stdRow .spread [2, 16, 4, 2, 1024]
end WalletNet.PlanLaws

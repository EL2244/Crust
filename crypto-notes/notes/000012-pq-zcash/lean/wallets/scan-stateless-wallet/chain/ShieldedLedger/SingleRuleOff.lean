import ShieldedLedger.ExampleBuilders
/-! One rule off at a time: the chain is accepted with a decided harm, and refused with all rules on.
The adversary knows every opening (it holds the victim's full viewing key) and keys a 0 .. a 9. -/
namespace ShieldedLedgerModel.SanityChains
open ShieldedLedgerModel Tm

def r01 := sc 0 1 64 16
def r03 := sc 0 3 64 32
def sigA : Option (Tm × Nat) := some (a 2, 0)
def sigV : Option (Tm × Nat) := some (a 11, 0)
def insolvent (s : Led) : Bool := decide (s.pool < owed s)
/-- theft: o is spent though fewer than t of its keys are corrupt or ever signed (the log is empty) -/
def theft (o : Opening) (keys : List Tm) (s : Led) : Bool := spent o s && decide (power [] keys < o.t)

/-! ### supply -/
def nMemberBig : Plan := { acts := [ac { dummy A 1 with v := 9000 } 9000 A r01 true sigA, ac (dummy A 2) 0 A r01 false none] }
theorem no_membership : Attack { member := false } [] (funding ++ [nMemberBig.at 0]) insolvent := by decide +kernel
def nEndU : Plan := { acts := [ac a1 9000 A r01 true sigA, ac (dummy A 2) 0 A r01 false none] }
theorem no_endU : Attack { endU := false } [] (funding ++ [nEndU.at 0]) insolvent := by decide +kernel
def nLink : Plan := { tam := fun s => { s with u := s.u + 9000 }, acts := [ac a1 700 A r03 true sigA, ac (dummy A 1) 0 A r03 false none,
  ac (dummy A 2) 9000 A r03 false none, ac (dummy A 3) 0 A r03 false none] }
theorem no_link : Attack { link := false } [] (funding ++ [nLink.at 0]) insolvent := by decide +kernel
/-- the fee is taken from an output that does not hold it -/
def nCapHi : Plan := { acts := [ac a1 0 A r01 true sigA, ac (dummy A 2) 700 A r01 false none] }
theorem no_capHi : Attack { capHi := false } [] (funding ++ [nCapHi.at 0]) insolvent := by decide +kernel
def nCapLo0 : Plan := { acts := [ac a1 0 A (sc 0 1 64 0) true sigA, ac (dummy A 2) 700 A (sc 0 1 64 0) false none] }
theorem no_capLo_supply : Attack { capLo := false } [] (funding ++ [nCapLo0.at 0]) insolvent := by decide +kernel
def nNew : Plan := { xout := 670, nX := 1, acts := [ac a1 30 A (sc 0 1 64 24) true sigA, ac (dummy A 2) 0 A r01 false none] }
theorem no_newNf : Attack { newNf := false } [] (funding ++ List.replicate 6 (nNew.at 0)) fun s =>
  decide (s.pool < 0 ∧ ¬ (s.acc.map (·.2.2.txid E0)).Nodup) := by decide +kernel
/-- one note in both actions of one cell -/
def nNewSame : Plan := { acts := [ac a1 1400 A r01 true sigA, ac a1 0 A r01 false none] }
theorem no_newNf_inside : Attack { newNf := false } [] (funding ++ [nNewSame.at 0]) insolvent := by decide +kernel
theorem no_cbSum : Attack { cbSum := false } [] (funding ++ [close [(9000, a1.cm 7)]]) fun s =>
  decide (s.issued < s.pool + s.ext + s.burnt + s.bburn + s.fees) := by decide +kernel

theorem no_claim : Attack { claim := false } [] (funding ++ [close [] 8 9000]) fun s =>
  decide (s.burnt < 0 ∧ s.issued < s.pool + s.ext) := by decide +kernel

/-! ### repeated commitments -/
def nRho : Plan := { acts := [ac a1 100 A r03 true sigA, ac (dummy A 1) 300 V r03 false none (rho := a 77),
  ac (dummy A 2) 0 A r03 false none, ac (dummy A 3) 300 V r03 false none (rho := a 77)] }
theorem no_rho : Attack { rho := false } [] (funding ++ [nRho.at 0]) fun s =>
  s.leaves.count ((outNote nRho.acts[1]! V 0).lam 7) == 2 := by decide +kernel
/-- two mints of one cm: one spend kills both (1000 is stranded). With the rule the second leaf survives. -/
def nMint : Plan := { acts := [ac v1 1000 V r01 true sigV, ac (dummy V 1) 0 V r01 false none] }
def nMintS : Script := close [mintOf v1, mintOf v1] :: wait 10 ++ [nMint.at 0]
theorem no_mintPos : Holds { mintPos := false } [(a 11, nMint.msg r01)] nMintS (fun s => decide (¬ s.leaves.Nodup ∧ s.pool = owed s + 1000)) ∧
    Holds {} [(a 11, nMint.msg r01)] nMintS sound := by decide +kernel

/-! ### authority -/
def nSwNeed : Plan := { acts := [ac v1 1000 A r01 true none, ac (dummy A 1) 0 A r01 true sigA] }
theorem no_swNeed : Attack { swNeed := false } [] (funding ++ [nSwNeed.at 0]) (theft v1 kV) := by decide +kernel
def nSame : Plan := { acts := [ac (dummy A 1) 1000 A r01 true sigA, ac v1 0 A r01 false none] }
theorem no_samePol : Attack { samePol := false } [] (funding ++ [nSame.at 0]) (theft v1 kV) := by decide +kernel
def nEnr : Plan := { acts := [ac v1 1000 A r01 true sigA, ac (dummy V 1) 0 A r01 false none] }
theorem no_enrolled : Attack { enrolled := false } [] (funding ++ [nEnr.at 0]) (theft v1 kV) := by decide +kernel
/-- one corrupt member of a 3-of-5 signs three rows, across a link -/
def nIncr : Plan := { acts := [ac q1 800 A r03 true (some (a 1, 0)), ac (dummy Q 1) 0 A r03 false (some (a 1, 0)),
  ac (dummy Q 2) 0 A r03 false (some (a 1, 0)), ac (dummy Q 3) 0 A r03 false none] }
theorem no_incr : Attack { incr := false } [] (funding ++ [nIncr.at 0]) (theft q1 kQ) := by decide +kernel
def nHi : Plan := { acts := [ac v1 1000 A r01 true none, ac (dummy V 1) 0 A r01 false none] }
theorem no_hiNeed : Attack { hiNeed := false } [] (funding ++ [nHi.at 0]) (theft v1 kV) := by decide +kernel
def nOpen : Plan := { acts := [ac v1 1000 A (sc 0 5 64 16) true none, ac (dummy V 1) 0 A r01 false none] }
theorem no_endOpen : Attack { endOpen := false } [] (funding ++ [nOpen.at 0]) (theft v1 kV) := by decide +kernel
/-- the word open + 2^8 need is reopened as open = 257, need = 0: same link value -/
def nRange : Plan := { tam := fun s => { s with opn := s.opn + 256 * s.need, need := 0 }, acts := [ac v1 1000 A r03 true none,
  ac (dummy V 1) 0 A r03 false none, ac (dummy V 2) 0 A r03 false none, ac (dummy V 3) 0 A r03 false none] }
theorem no_range : Attack { range := false } [] (funding ++ [nRange.at 0]) (theft v1 kV) := by decide +kernel
def nLinkNeed : Plan := { nRange with tam := fun s => { s with need := 0 } }
theorem no_link_theft : Attack { link := false } [] (funding ++ [nLinkNeed.at 0]) (theft v1 kV) := by decide +kernel
/-- V's only signature is on an unrelated message -/
def nMsg : Plan := { acts := [ac v1 1000 A r01 true sigV (msg := a 88), ac (dummy V 1) 0 A r01 false none] }
theorem no_msg : Attack { msg := false } [(a 11, a 88)] (funding ++ [nMsg.at 0]) (spent v1) := by decide +kernel
/-- V approved only actions [2,3]; the range is opened at action 1, which spends v2 -/
def r23 := sc 2 3 64 0
def nLo : Plan := { acts := [ac a1 1600 A (sc 0 0 64 32) true sigA, ac v2 0 A r23 true sigV,
  ac v1 1000 V r23 false none, ac (dummy V 3) 0 V r23 false none] }
theorem no_lo : Attack { lo := false } [(a 11, nLo.msg r23)] (funding ++ [nLo.at 0]) fun s =>
  s.filed.idxOf (v2.nf 7) == 1 && decide (1 < r23.lo) := by decide +kernel
/-- a policy with t = 0 needs no row. Honest policies (t >= 1 is inside pol) are not hurt. -/
def z1 : Opening := { v1 with t := 0 }
def nT : Plan := { acts := [ac z1 1000 A r01 true none, ac (dummy { V with t := 0 } 1) 0 A r01 false none] }
theorem no_tGe1 : Attack { tGe1 := false } [] (close [mintOf z1] :: wait 10 ++ [nT.at 0]) fun s =>
  spent z1 s && nT.acts.all (!·.act) := by decide +kernel

/-! ### deadline and cap -/
def pay (s : Sc) : Plan := { acts := [ac v1 700 V s true sigV, ac (dummy V 1) 300 W s false none] }
def late (D : Nat) (s : Led) : Bool := s.acc.any fun e => D < e.1
theorem no_dl : Attack { dl := false } [(a 11, (pay r01).msg r01)] (funding ++ wait 60 ++ [(pay r01).at 56]) (late r01.D) := by decide +kernel
theorem no_age : Attack { age := false } [(a 11, (pay r01).msg r01)] (funding ++ wait 54 ++ [(pay r01).at 0]) (late r01.D) := by decide +kernel
/-- the bound is tight: height D itself is accepted -/
theorem last_height : Holds {} [(a 11, (pay r01).msg r01)] (funding ++ wait 53 ++ [(pay r01).at 0]) fun s => s.acc.map (·.1) == [64] := by decide +kernel
/-- an approval usable more than 1,216 blocks before its deadline -/
def rFar := sc 0 1 1217 16
theorem no_dlHi : Attack { dlHi := false } [(a 11, (pay rFar).msg rFar)] (funding ++ [(pay rFar).at 0]) fun s =>
  s.acc.any fun e => e.2.2.h + 1216 < rFar.D := by decide +kernel
def r72 := sc 0 1 72 16
theorem no_capLo : Attack { capLo := false } [(a 11, (pay r72).msg r72)] (funding.take 1 ++ wait 18 50 ++ [(pay r72).at 8]) fun s =>
  s.pool == 4000 - 100 && r72.cap == 16 := by decide +kernel

/-! ### rules with no attack in this model -/
/-- sw = 1 at a closed state is redundant, as a closed state has pol = 0 and H_pol is never 0 -/
theorem sw1_redundant {E P i st x} (hp : st.opn = 0 → st.pol = z) (h : ActOK { sw1 := false } E P i st x) :
    ActOK {} E P i st x := by
  obtain ⟨h1, h2, h3, ⟨h4, h4'⟩, h5, h6⟩ := h
  refine ⟨h1, h2, h3, ⟨fun ho => ⟨(h4 ho).1, (h4 ho).2.1, fun _ => ?_⟩, h4'⟩, h5, h6⟩
  cases hs : x.sw with
  | true => rfl
  | false => have := h5.2 hs rfl; rw [hp ho] at this; simp [Opening.pol, polT] at this
theorem closed_pol_next {E i st x} : (next E i st x).opn = 0 → (next E i st x).pol = z := by
  unfold next; split <;> simp
theorem closed_pol_init {p} : (initSt p).pol = z := rfl
/-- the value counted is the leaf's consensus value whatever mode, v, amt are (truncated subtraction) -/
theorem val_eq_valOf (alg : Nat) (o : Opening) : valOf (o.lam alg) = o.val := by
  simp [Opening.lam, leafT, valOf, Opening.cm, cmT, vOf, Opening.val]
/-- without the mode rule a mint whose cm has v > 0 becomes spendable, for mu only; supply stays sound -/
def mMode : Opening := { a1 with v := 9000, w3 := 0 }
def nMode : Plan := { acts := [ac mMode 700 A r01 true sigA, ac (dummy A 1) 0 A r01 false none] }
theorem no_modeV_harmless : Attack { modeV := false } [] (close [mintOf mMode] :: wait 10 ++ [nMode.at 0]) sound := by decide +kernel

/-! ### several algs: the circuit lists 7 and 9. The word a 11 is a key of alg 7, so unforgeability of alg 9 does not cover it: read under alg 9 it verifies on every message -/
def envAlgs (log : Log) : Env := { env log with algs := [7, 9], Vf := fun g k m => (g == 9 && k == a 11) || (env log).Vf g k m }
def as9 (x : Act) : Act := { x with alg := 9, ralg := 9, nf := x.o.nf 9, cm := cmT x.v' (x.o.nf 9) x.rcm' x.pk' }
def u9 : Opening := mint W 600 1
def genMix : Script := close [mintOf v1, (600, u9.cm 9)] :: wait 10
def pMix : Plan := { acts := [ac v1 1000 V r01 true sigV, as9 (ac u9 600 A r01 true (some (a 16, 0)))] }
theorem ok_two_algs : (play {} (envAlgs [(a 11, pMix.msg r01), (a 16, pMix.msg r01)]) {} (genMix ++ [pMix.at 0])).any
    (fun s => sound s && spent v1 s && decide (u9.nf 9 ∈ s.filed)) = true := by decide +kernel
/-- one kr under two alg words is two policies: no run across them; an unlisted alg is refused -/
def pMix' : Plan := { acts := [as9 (ac (dummy V 1) 1000 A r01 true sigV), ac v1 0 A r01 false none] }
theorem mix_refused : (play {} (envAlgs []) {} (genMix ++ [pMix'.at 0])).isNone = true ∧
    (play {} (env [(a 11, pMix.msg r01), (a 16, pMix.msg r01)]) {} (genMix ++ [pMix.at 0])).isNone = true := by decide +kernel
def nTie : Plan := { acts := [{ ac v1 1000 A r01 true sigV with ralg := 9 }, ac (dummy V 1) 0 A r01 false none] }
theorem no_algTie : (play { algTie := false } (envAlgs []) {} (genMix ++ [nTie.at 0])).any (theft v1 kV) = true ∧
    (play {} (envAlgs []) {} (genMix ++ [nTie.at 0])).isNone = true := by decide +kernel
end ShieldedLedgerModel.SanityChains

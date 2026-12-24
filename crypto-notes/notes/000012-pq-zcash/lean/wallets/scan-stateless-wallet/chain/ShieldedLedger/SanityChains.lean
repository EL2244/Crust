import ShieldedLedger.ExampleBuilders
/-! Sanity chains (all rules on). -/
namespace ShieldedLedgerModel.SanityChains
open ShieldedLedgerModel Tm

def s01 := sc 0 1 64 16
/-- one cell: V pays W 300, change 700 less phi = 16 -/
def p1 : Plan := { acts := [ac v1 700 V s01 true (some (a 11, 0)), ac (dummy V 1) 300 W s01 false none] }
def l1 : Log := [(a 11, p1.msg s01)]
theorem ok_one_cell : Holds {} l1 (funding ++ [p1.at 0]) fun s => sound s && spent v1 s && s.pool == 3984 := by decide +kernel
/-- the same bytes without the signature are refused -/
theorem no_sig_refused : (play {} (env []) {} (funding ++ [p1.at 0])).isNone = true := by decide +kernel

/-- 3-of-5 run crossing a link; public value out (pub = 100 > 0, n_X = 1, phi = 40) -/
def s03 := sc 0 3 64 40
def p2 : Plan := { xout := 100, nX := 1, acts := [ac q1 400 Q s03 true (some (a 12, 1)), ac (dummy Q 1) 300 W s03 false none,
  ac (dummy Q 2) 0 Q s03 false (some (a 13, 2)), ac (dummy Q 3) 0 Q s03 false (some (a 15, 4))] }
def l2 : Log := [a 12, a 13, a 15].map (·, p2.msg s03)
theorem ok_quorum_link : Holds {} l2 (funding ++ [p2.at 0, close [] 8 8]) fun s => sound s && spent q1 s && s.pool == 3860 && s.burnt == 8 && s.bburn == 0 := by decide +kernel
theorem two_of_three_refused : (play {} (env (l2.take 2)) {} (funding ++ [p2.at 0])).isNone = true := by decide +kernel

/-- joint: range [0,1] switches policy V -> W inside; range [2,3] is A's; public value in (pub = -50 < 0) -/
def j0 := sc 0 1 64 45
def j1 := sc 2 3 1216 0
def pJoint : Plan := { xin := 50, nX := 1, acts := [ac v1 50 V j0 true (some (a 11, 0)), ac w1 0 W j0 true (some (a 16, 0)),
  ac a1 0 A j1 true none, ac (dummy A 1) 2300 Q j1 false (some (a 2, 0))] }
def lJoint : Log := [(a 11, pJoint.msg j0), (a 16, pJoint.msg j0)]
theorem ok_joint : Holds {} lJoint (funding ++ [pJoint.at 0]) fun s => sound s && spent v1 s && spent w1 s && spent a1 s && s.pool == 4010 := by decide +kernel

/-- re-spend of the fee-deducted output 0 of p1 (value 684) at anchor 16 -/
def c1 := outNote p1.acts[0]! V 16
def s01' := sc 0 1 80 16
def pClaim : Plan := { acts := [ac c1 84 V s01' true (some (a 11, 0)), ac v2 1500 W s01' false none] }
def lClaim : Log := l1 ++ [(a 11, pClaim.msg s01')]
theorem ok_respend : Holds {} lClaim (funding ++ [p1.at 0] ++ wait 16 ++ [pClaim.at 16]) fun s =>
  sound s && spent c1 s && spent v2 s && c1.val == 684 := by decide +kernel
/-- claiming the undeducted value (amt = 0) is refused -/
def pClaim' : Plan := { acts := [ac (outNote p1.acts[0]! V 0) 100 V s01' true (some (a 11, 0)), ac v2 1500 W s01' false none] }
theorem undeducted_refused : (play {} (env (l1 ++ [(a 11, pClaim'.msg s01')])) {} (funding ++ [p1.at 0] ++ wait 16 ++ [pClaim'.at 16])).isNone = true := by decide +kernel

/-- one signature, re-proved at a later anchor and a higher price under the signed cap and deadline -/
def s01r := sc 0 1 72 48
def lAnchor : Log := [(a 11, p1.msg s01r)]
def pAnchor : Plan := { acts := p1.acts.map fun x => { x with sc := s01r } }
theorem ok_anchor0 : Holds {} lAnchor (funding ++ [pAnchor.at 0]) fun s => sound s && s.pool == 3984 := by decide +kernel
theorem ok_reanchor : Holds {} lAnchor (funding.take 1 ++ wait 18 24 ++ [pAnchor.at 8]) fun s => sound s && s.pool == 3952 := by decide +kernel
/-- two mints with one cm are two leaves, both spendable -/
def v1' : Opening := { v1 with w3 := 1 }
def pTwin : Plan := { acts := [ac v1 2000 V s01 true (some (a 11, 0)), ac v1' 0 W s01 false none] }
theorem ok_equal_mints : Holds {} [(a 11, pTwin.msg s01)]
    (close [mintOf v1, mintOf v1] :: wait 10 ++ [fun _ _ => .transparent 30 20, pTwin.at 0, close]) fun s => sound s && s.pool == 1984 := by decide +kernel
end ShieldedLedgerModel.SanityChains

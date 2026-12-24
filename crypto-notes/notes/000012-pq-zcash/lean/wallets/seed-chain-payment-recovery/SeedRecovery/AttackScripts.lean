import SeedRecovery.DemoKit
/-! Attack scripts. Each is a function of the deleted tests; 1 pays, 2 is paid, 3 is a stranger (signs with no Check).
A script has the number of its test, by group: below 20 the device side, from 20 Accept, from 30 the note seed. 19 (a signature with no press) and 32 (no floor rows) drop a premise, not a test; test 22 (memo length) has no script. Other numbers run the control; when off holds 40 the toy Decaps errs. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List
/-- block 2: deposits of 1 (two notes) and of 3; the chain has 4 blocks -/
def pre (off : List Nat) : Option (Sc × Sl × Sl × Sl) := do
  let as := [askDeposit 1 11, askDeposit 1 12, askDeposit 3 13 false]
  let ([a, b, c], s) ← (Sc.idle {} 2).go off as | none
  pure (s.idle 1, chgOf (askDeposit 1 11) a, chgOf (askDeposit 1 12) b, chgOf (askDeposit 3 13) c)
def one (sd salt : Nat) (i x : Sl) (y : Option Py) (h till : Nat) : Ask := { sd, salt, cells := [([i, x], y)], h, till, press := sd != 3 }
def pay (off : List Nat) (sd salt : Nat) (i : Sl) (y : Py) (v : U) (h till : Nat) : Ask := one sd salt i (toP off sd y v) (some y) h till
def noCl : Cl Nat := ⟨([], []), ([], []), [], 0, 0, 0, [], 0, 0, [], 0, []⟩
/-- a thin line on a key that the payee never got -/
def junk (i : Sl) : Py := thinP 2 1 666 ⟨0, 0, 0, 9⟩ 2000 i 0 noCl
def nfI : Sl → Nat | .sp j n => HD.Nf (val o) ((key kD 1 j).mkk o P n) 0 | _ => 0
def fin (x : Option (List (Plan Nat) × Sc)) : Option Sc := x.map (·.2)
def script (k : Nat) (off : List Nat) : Option Sc := do
  let (s, i1, i2, i3) ← pre off; let f := fatP 2 1 0; let X := XD off
  -- block 4 as asked, then a thin payment from i2 at base 6
  let two (as : List Ask) (y : List (Plan Nat) → Sc → Option Py) (till := 10) (wait := 0) := do
    let (ps, s) ← s.go off as; let s := s.idle 1; fin (s.go off [pay off 1 30 i2 (← y ps s) 7 6 till] wait)
  let own := one 1 20 i1 void none 4 9
  let made (g : Cl Nat → Cl Nat) := two [own] fun _ s => do
    let n := X.note o (adr 2 1).pk (X.fp o (adr 2 1).pk (X.hr o (adr 2 1))) 666 5 9 (X.ht o [2000]); let c := ([(n.cm o, 5), (nfI i1, 0)], [])
    pure (thinP 2 1 666 n 2000 i1 0 (g { ← s.cl 4 0 0 0 6 with c1 := c, c2 := c }))
  let tru (v : U) (ch : Option Nat := none) (till := 10) (wait := 0) (y := f) := two [pay off 1 20 i1 y v 4 9]
    (fun ps s => do let n := outN (← ps[0]?); pure (thinP 2 1 (ch.getD (chP 1 y n)) n 1000 i1 0 (← s.cl 4 0 0 0 6))) till wait
  let plant (a : Ask) (g : Sc → Cl Nat → Option (Cl Nat) := fun _ c => some c) := two ([a] ++ if a.sd = 3 then [own] else [])
    fun ps s => do pure (thinP 2 1 666 (outN (← ps[0]?)) 2000 i1 0 (← g s (← s.cl 4 0 0 0 6)))
  match k with
  | 1 | 32 => -- the parent is mined on a fork only; 32: tau holds the fork's root, so only the floor rows stop it
    let ([p], a) ← s.go off [pay off 1 20 i1 f 9 4 9] | none
    let a := a.idle 1; let n := outN p
    fin (({ s.idle 2 with prs := a.prs } : Sc).go off [{ pay off 1 30 i2 (thinP 2 1 (chP 1 f n) n 1000 i1 0 (← a.cl 4 0 0 0 6)) 7 6 10 with dev := a.rt 6, tau := if k = 1 then none else a.rt 6 }])
  | 2 => fin (s.go off [{ pay off 1 20 i1 f 9 4 9 with fee := some ((adr 3 1).pk, 5) }])
  | 3 => fin (s.go off [{ pay off 1 20 i1 f 9 4 9 with em := fun _ m => m.set 2 0 }])
  | 4 => plant (one 1 20 i1 (toP off 1 (junk i1) 9) none 4 9)
  | 5 => fin (s.go off [one 1 20 i1 (.out fun psi => ⟨(adr 2 1).pk, psi, 5, 9⟩) (some f) 4 9])
  | 6 => -- a void as parent of a burn
    let z (y : Py) : Py := match y with | .thin _ a b c d => .thin 0 a b c d | y => y
    two [one 1 20 i1 (toP off 1 (z (junk i1)) 0) none 4 9] fun ps s => do pure (z (thinP 2 1 666 (← ((← ps[0]?).q.acts false)[0]?) 2000 i1 0 (← s.cl 4 0 0 0 6)))
  | 7 => fin (s.go off [pay off 1 20 i1 f 4 4 9])
  | 8 => fin (s.go off [pay off 1 20 i1 (fatP 2 1 2) 9 4 9])
  | 9 => fin (s.go off [pay off 1 20 i1 (junk i1) 9 4 8])
  | 10 => plant (one 3 21 i3 (toP off 3 (junk i1) 9) none 4 9)
  | 11 => plant (one 3 21 i3 (toP off 3 (junk i1) 9) none 4 9) fun s c => do pure { c with c2 := (← s.cl 4 1 0 0 6).c1 }
  | 12 => made id
  | 13 => made fun c => let w := mix DomainTagNumber.wtx (c.f ++ [Cl.rt o c.c1]); { c with nw := 1, nm := 0, nl := 0, p := [], hs := [blkRoot o [w] [] 0, 0] }
  | 14 => tru 9 none 12 5
  | 15 => fin (s.go off [pay off 1 20 i1 f 9 4 0])
  | 16 => fin (s.go off [{ sd := 1, salt := 20, cells := [([i1, toP off 1 f 9], some f), ([i2], none)], h := 4, till := 9 }])
  | 17 => two [own] fun _ s => do pure (thinP 2 1 666 ⟨0, 5, 0, 9⟩ 2000 i1 0 (← s.cl 4 0 0 0 6))
  | 18 => fin (s.go off [pay off 1 20 i1 f 9 0 9])
  | 19 => plant { one 1 20 i1 (toP off 1 (junk i1) 9) none 4 9 with press := false }   -- a signature made with no press
  | 20 => fin (s.go off [pay off 3 20 i3 f 4 4 9])
  | 21 => fin (s.go off [pay off 1 20 i1 f 9 4 9])
  | 23 => fin (s.go off [pay off 3 20 i3 (.fat { adr 2 1 with mac := 0 } 0 [1]) 9 4 9])
  | 24 => fin (s.go off [pay off 3 20 i3 (.fat (X.strOf o (X.ik o (vr 2)) 1 (adr 3 1).pk) 0 [1]) 9 4 9])
  | 25 => -- an opening and a thin cell in one block
    let a := pay off 1 20 i1 f 9 4 9; let n := outN (← s.plan off a).1
    fin (s.go off [a, pay off 3 21 i3 (thinP 2 1 (chP 1 f n) n 0 i3 0 noCl) 7 4 9])
  | 26 => fin (s.go off [{ one 3 20 i3 void none 4 9 with as := some 1 }])
  | 30 => tru 9 (some 666)
  | 31 => tru 9 (y := .fat { adr 3 1 with pk := (adr 2 1).pk } 0 [1000])
  | _ => tru 5 none 10 4   -- control: v = v0, mined at the end of the life
def ncr (off : List Nat) (s : Sc) : Nat := (Ver.crs (s.log' off 2)).length
end LedgerRules.Safe.Ex

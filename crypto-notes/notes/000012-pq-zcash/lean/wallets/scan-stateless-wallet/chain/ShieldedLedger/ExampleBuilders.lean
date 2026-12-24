import ShieldedLedger.CellModel
/-! Builders for the examples. Keys a 0 .. a 9 are the adversary's (Vf always true); other keys verify only on logged messages. -/
namespace ShieldedLedgerModel.SanityChains
open ShieldedLedgerModel Tm

abbrev Log := List (Tm × Tm)
def corrupt : Tm → Bool | a k => k < 10 | _ => false
def env (log : Log) : Env :=
  { algs := [7], branch := a 99, depth := 3, Vf := fun _ k m => corrupt k || decide ((k, m) ∈ log),
    subsidy := fun t => if t = 0 then 5000 else 0 }
def E0 := env []

/-- a script: each event may read the ledger -/
def play (R : Rules) (E : Env) (s : Led) : List (Rules → Led → Evt) → Option Led
  | [] => some s
  | f :: l => if StepOK R E s (f R s) then play R E (apply R E s (f R s)) l else none
theorem play_steps {R E} : ∀ (l) {s0 s s'}, Steps R E s0 s → play R E s l = some s' → Steps R E s0 s'
  | [], _, _, _, h, hr => by simp [play] at hr; exact hr ▸ h
  | f :: l, _, _, _, h, hr => by
    unfold play at hr; split at hr
    · exact play_steps l (.step _ h ‹_›) hr
    · cases hr
abbrev Script := List (Rules → Led → Evt)

/-- the script is a valid chain under R and its last state meets P -/
def Holds (R : Rules) (log : Log) (sc : Script) (P : Led → Bool) : Prop := (play R (env log) {} sc).any P = true
instance : Decidable (Holds R log sc P) := by unfold Holds; infer_instance
theorem Holds.reach {R log sc P} (h : Holds R log sc P) : ∃ s, Reach R (env log) s ∧ P s = true := by
  unfold Holds at h
  cases hp : play R (env log) {} sc with
  | none => simp [hp] at h
  | some s => exact ⟨s, play_steps sc (.refl _) hp, by simpa [hp] using h⟩
/-- accepted with harm under R, refused under all rules -/
def Attack (R : Rules) (log : Log) (sc : Script) (harm : Led → Bool) : Prop :=
  Holds R log sc harm ∧ (play {} (env log) {} sc).isNone = true
instance : Decidable (Attack R log sc P) := by unfold Attack; infer_instance

def close (mints : List (Nat × Tm) := []) (b : Nat := 8) (claim : Nat := 0) : Rules → Led → Evt := fun R s =>
  .close mints ((E0.subsidy s.ctx.length + s.fees - ((mints.map (·.1)).sum : Nat)).toNat + claim)
    (s.leaves ++ mintLeaves R s.ctx.length 0 mints) b claim
def wait (k : Nat) (b : Nat := 8) : Script := List.replicate k (close [] b)

/-- accounts: (t, keys, nk) -/
def acct (t : Nat) (keys : List Tm) (nk : Nat) : Opening := { t, kr := honestKr keys (fun i => a (200 + i)), nk := a nk, bl := a 50 }
def kV := [a 11]
def kQ := [a 1, a 12, a 13, a 14, a 15]      -- 3-of-5, one member corrupt
def V := acct 1 kV 31
def W := acct 1 [a 16] 34
def Q := acct 3 kQ 32
def A := acct 1 [a 2] 33
def mint (o : Opening) (mu j : Nat) : Opening := { o with rho := a (60 + j), rcm := a (70 + j), mode := 1, amt := mu, w3 := j }
def dummy (o : Opening) (k : Nat) : Opening := { o with rho := a (300 + k), rcm := a (400 + k) }
def v1 := mint V 1000 0
def v2 := mint V 900 1
def q1 := mint Q 800 2
def a1 := mint A 700 3
def w1 := mint W 600 4
def mintOf (o : Opening) : Nat × Tm := (o.amt, o.cm 7)
def funding : Script := close ([v1, v2, q1, a1, w1].map mintOf) :: wait 10

/-- action: input opening, output value and owner, scope, sw, row (key, index) or filler -/
def ac (o : Opening) (v' : Nat) (to : Opening) (sc : Sc) (sw : Bool) (row : Option (Tm × Nat)) (rho : Tm := z) (msg : Tm := z) : Act :=
  let r := if rho = z then o.nf 7 else rho
  { nf := o.nf 7, cm := cmT v' r (a 80) (to.pk 7), o, alg := 7, ralg := 7, v', rho' := r, rcm' := a 80, pk' := to.pk 7, sc, sw,
    act := row.isSome, ak := (row.getD (a 0, 0)).1, idx := (row.getD (a 0, 0)).2, msg }
/-- the note made by an action -/
def outNote (x : Act) (to : Opening) (amt : Nat) : Opening := { to with v := x.v', rho := x.rho', rcm := x.rcm', amt }

def cellsOf (tam : St → St) : Nat → St → List Act → List Cell
  | i, st, x :: y :: l =>
    let c : Cell := { a0 := x, a1 := y, stIn := st, saltIn := a (500 + i), saltOut := a (501 + i),
                      lkIn := if i = 0 then z else lkT (a (500 + i)) st }
    let o := c.out E0 i
    { c with lkOut := if l = [] then z else lkT (a (501 + i)) o } :: cellsOf tam (i+1) (tam o) l
  | _, _, _ => []

structure Plan where
  acts : List Act
  xin : Nat := 0
  xout : Nat := 0
  nX : Nat := 0
  tam : St → St := id      -- what a cheating prover does to the state between cells
def Plan.tx (p : Plan) (h : Nat) (l : List Act) : Tx :=
  { cells := cellsOf p.tam 0 (initSt ((p.xout : Int) - p.xin)) l, rest := a 90, xd := a 91, xin := p.xin, xout := p.xout, nX := p.nX, h }
def Plan.sh (p : Plan) : Tm := (p.tx 0 p.acts).sh E0
def Plan.msg (p : Plan) (sc : Sc) : Tm := msgT p.sh sc
def Plan.at (p : Plan) (h : Nat) : Rules → Led → Evt := fun _ s =>
  .tx (p.tx h (p.acts.map fun x => { x with pos := s.leaves.idxOf (x.o.lam x.alg), msg := if x.msg = z then p.msg x.sc else x.msg }))

def owed (s : Led) : Int := ((s.unspent.map valOf).sum : Nat)
def spent (o : Opening) (s : Led) : Bool := decide (o.nf 7 ∈ s.filed)
/-- number of keys that are corrupt or ever signed anything -/
def power (log : Log) (keys : List Tm) : Nat := (keys.filter fun k => corrupt k || log.any (·.1 = k)).length
def sound (s : Led) : Bool :=
  decide (s.pool = owed s ∧ s.pool + s.ext + s.burnt + s.bburn + s.fees = s.issued ∧ 0 ≤ s.burnt ∧ 0 ≤ s.bburn ∧ s.leaves.Nodup ∧ s.filed.Nodup)
def sc (lo hi D cap : Nat) : Sc := ⟨lo, hi, D, cap⟩
end ShieldedLedgerModel.SanityChains

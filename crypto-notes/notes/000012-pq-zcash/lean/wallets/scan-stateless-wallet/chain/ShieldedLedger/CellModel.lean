import ShieldedLedger.TermAlgebra
/-! The objects, the cell relation and consensus, on witnesses. `Rules` switches single rules off for the negative examples; theorems use `{}` (all on). -/
namespace ShieldedLedgerModel
open Tm

structure Rules where
  tGe1 : Bool := true     -- 1 <= t
  modeV : Bool := true    -- mode 0: amt <= v; mode 1: v = 0; mode is a bit
  member : Bool := true   -- membership: a leaf of nonzero value has a position in the note tree
  rho : Bool := true      -- rho = nf_a
  lo : Bool := true       -- lo = a
  sw1 : Bool := true      -- sw = 1 when closed
  dl : Bool := true       -- h + 64 <= D
  dlHi : Bool := true     -- D <= h + 64 + 1152
  capLo : Bool := true    -- phi <= cap
  capHi : Bool := true    -- cap <= v'
  swNeed : Bool := true   -- need = 0 at a switch
  samePol : Bool := true  -- pol_a = pol
  msg : Bool := true      -- msg' = H_msg(sh, sc)
  algTie : Bool := true   -- a counted row uses the verifier of alg_a
  enrolled : Bool := true -- leaf idx of kr_a
  incr : Bool := true     -- idx + 1 > last
  hiNeed : Bool := true   -- need = 0 at a = hi
  endU : Bool := true     -- at the end: u = 2^62
  endOpen : Bool := true  -- at the end: open = 0
  range : Bool := true    -- range checks on the opened link
  link : Bool := true     -- the link out of step i is the link into step i+1
  age : Bool := true      -- t - 64 <= h
  newNf : Bool := true    -- nullifiers are new
  mintPos : Bool := true  -- mint leaf carries (height, index)
  cbSum : Bool := true    -- coinbase sum
  claim : Bool := true    -- the burn is lowered to no less than half

structure Env where
  algs : List Nat          -- the algs the circuit lists
  branch : Tm
  depth : Nat
  Vf : Nat → Tm → Tm → Bool      -- "the prover holds a signature that verifies under (alg, ak) on msg"
  subsidy : Nat → Nat
  bmin : Nat := 8
  bX : Nat := 8
  chi : Nat := 2          -- burn rule parameter

/-! ## objects -/
def polT (alg t : Nat) (kr : Tm) : Tm := H .pol (n alg ∥ n t ∥ kr)
def owT (nk pol : Tm) : Tm := H .ow (nk ∥ pol)
def pkT (ow bl : Tm) : Tm := H .pk (ow ∥ bl)
def cmT (v : Nat) (rho rcm pk : Tm) : Tm := H .cm (n 0 ∥ n v ∥ rho ∥ rcm ∥ pk)
def leafT (cm : Tm) (mode amt w2 w3 : Nat) : Tm := H .leaf (cm ∥ n mode ∥ n amt ∥ n w2 ∥ n w3)
def nfT (nk rcm lam bl : Tm) : Tm := H .nf (nk ∥ rcm ∥ lam ∥ bl)
def emptyT : Tm := H .empty z

structure Sc where
  lo : Nat := 0
  hi : Nat := 0
  D : Nat := 0
  cap : Nat := 0
  deriving DecidableEq, Repr
def Sc.enc (s : Sc) : Tm := n (s.lo + 4096 * s.hi + 16777216 * s.D) ∥ n s.cap
abbrev Sc.ok (s : Sc) : Prop := s.lo < 4096 ∧ s.hi < 4096 ∧ s.D < 2^32 ∧ s.cap < 2^51
def msgT (sh : Tm) (s : Sc) : Tm := H .msg (sh ∥ s.enc)

structure St where
  u : Nat := 0
  opn : Nat := 0
  sc : Sc := {}
  pol : Tm := z
  need : Nat := 0
  last : Nat := 0
  deriving DecidableEq, Repr
def lkT (salt : Tm) (s : St) : Tm :=
  H .lk (salt ∥ n s.u ∥ s.sc.enc ∥ n (s.opn + 256 * s.need + 65536 * s.last) ∥ s.pol)
abbrev St.ok (s : St) : Prop := s.u < 2^63 ∧ s.opn < 2 ∧ s.sc.ok ∧ s.need < 256 ∧ s.last < 256

/-- leaf `idx` of a binary H_pn tree of depth d. In a free algebra a Merkle path exists iff this walk succeeds. -/
def keyAt : Nat → Nat → Tm → Option Tm
  | 0, idx, x => if idx = 0 then some x else none
  | d+1, idx, H (.pn l) (x ∥ y) =>
      if l = d then (if idx < 2^d then keyAt d idx x else keyAt d (idx - 2^d) y) else none
  | _+1, _, _ => none
def keyTree : Nat → (Nat → Tm) → Nat → Tm
  | 0, f, o => f o
  | d+1, f, o => H (.pn d) (keyTree d f o ∥ keyTree d f (o + 2^d))
/-- the honest kr: keys, then H_plf fillers -/
def honestKr (keys : List Tm) (fill : Nat → Tm) : Tm :=
  keyTree 4 (fun i => match keys[i]? with | some k => H .pl k | none => H .plf (fill i)) 0

/-- slot `pos` of a ternary note tree of depth d -/
def noteAt : Nat → Nat → Tm → Option Tm
  | 0, pos, x => if pos = 0 then some x else none
  | d+1, pos, H (.nt l) (x ∥ y ∥ w) =>
      if l = d then (if pos < 3^d then noteAt d pos x
        else if pos < 2 * 3^d then noteAt d (pos - 3^d) y else noteAt d (pos - 2 * 3^d) w) else none
  | _+1, _, _ => none
def noteTree : Nat → (Nat → Tm) → Nat → Tm
  | 0, f, o => f o
  | d+1, f, o => H (.nt d) (noteTree d f o ∥ noteTree d f (o + 3^d) ∥ noteTree d f (o + 2 * 3^d))

/-- an opening of a note -/
structure Opening where
  t : Nat := 1
  kr : Tm := z
  nk : Tm := z
  bl : Tm := z
  v : Nat := 0
  rho : Tm := z
  rcm : Tm := z
  mode : Nat := 0
  amt : Nat := 0
  w2 : Nat := 0
  w3 : Nat := 0
  deriving DecidableEq, Repr
def Opening.pol (alg : Nat) (o : Opening) : Tm := polT alg o.t o.kr
def Opening.pk (alg : Nat) (o : Opening) : Tm := pkT (owT o.nk (o.pol alg)) o.bl
def Opening.cm (alg : Nat) (o : Opening) : Tm := cmT o.v o.rho o.rcm (o.pk alg)
def Opening.lam (alg : Nat) (o : Opening) : Tm := leafT (o.cm alg) o.mode o.amt o.w2 o.w3
def Opening.nf (alg : Nat) (o : Opening) : Tm := nfT o.nk o.rcm (o.lam alg) o.bl
def Opening.val (o : Opening) : Nat := if o.mode = 0 then o.v - o.amt else o.amt

/-- an action: public (nf, cm) and its witness -/
structure Act where
  nf : Tm := z
  cm : Tm := z
  o : Opening := {}
  alg : Nat := 0     -- alg_a
  ralg : Nat := 0    -- the verifier run by the row
  pos : Nat := 0
  v' : Nat := 0
  rho' : Tm := z     -- read only when rule rho is off
  rcm' : Tm := z
  pk' : Tm := z
  sc : Sc := {}
  sw : Bool := false
  act : Bool := false
  ak : Tm := z
  msg : Tm := z
  idx : Nat := 0
  deriving DecidableEq, Repr
instance : Inhabited Act := ⟨{}⟩

/-- the part of x_i shared by all cells of a version -/
structure Pub where
  h : Nat
  phi : Nat
  pub : Int
  root : Tm
  sh : Tm

/-! ## the cell relation -/
def curSc (st : St) (x : Act) : Sc := if st.opn = 0 then x.sc else st.sc
def pol1 (_E : Env) (st : St) (x : Act) : Tm := if x.sw then x.o.pol x.alg else st.pol
def need1 (st : St) (x : Act) : Nat := if x.sw then x.o.t else st.need
def last1 (st : St) (x : Act) : Nat := if x.sw then 0 else st.last
def need2 (st : St) (x : Act) : Nat := if x.act then need1 st x - 1 else need1 st x
def last2 (st : St) (x : Act) : Nat := if x.act then x.idx + 1 else last1 st x

abbrev openingOK (R : Rules) (E : Env) (x : Act) : Prop :=
  (R.tGe1 → 1 ≤ x.o.t) ∧ x.o.t ≤ 15 ∧ (x.nf = x.o.nf x.alg ∧ x.alg ∈ E.algs) ∧ x.o.v < 2^51 ∧ x.o.amt < 2^51 ∧
  (R.modeV → (x.o.mode = 0 ∧ x.o.amt ≤ x.o.v) ∨ (x.o.mode = 1 ∧ x.o.v = 0))
abbrev memberOK (R : Rules) (E : Env) (P : Pub) (x : Act) : Prop :=
  R.member → x.o.val = 0 ∨ noteAt E.depth x.pos P.root = some (x.o.lam x.alg)
abbrev outputOK (R : Rules) (x : Act) : Prop :=
  x.cm = cmT x.v' (if R.rho then x.nf else x.rho') x.rcm' x.pk' ∧ x.v' < 2^51
abbrev scopeOK (R : Rules) (P : Pub) (a : Nat) (st : St) (x : Act) : Prop :=
  (st.opn = 0 → x.sc.ok ∧ (R.lo → x.sc.lo = a) ∧ (R.sw1 → x.sw = true)) ∧
  a ≤ (curSc st x).hi ∧ ((R.dl → P.h + 64 ≤ (curSc st x).D) ∧ (R.dlHi → (curSc st x).D ≤ P.h + 1216)) ∧
  (a = 0 → (R.capLo → P.phi ≤ (curSc st x).cap) ∧ (R.capHi → (curSc st x).cap ≤ x.v'))
abbrev policyOK (R : Rules) (_E : Env) (st : St) (x : Act) : Prop :=
  (x.sw = true → R.swNeed → st.need = 0) ∧ (x.sw = false → R.samePol → x.o.pol x.alg = st.pol)
abbrev Row (R : Rules) (E : Env) (x : Act) : Prop :=
  x.ralg ∈ E.algs ∧ E.Vf x.ralg x.ak x.msg = true ∧ (x.act = true → R.algTie → x.ralg = x.alg)
abbrev rowOK (R : Rules) (E : Env) (P : Pub) (st : St) (x : Act) : Prop :=
  Row R E x ∧ (x.act = true → 0 < need1 st x ∧ (R.msg → x.msg = msgT P.sh (curSc st x)) ∧
    (R.enrolled → keyAt 4 x.idx x.o.kr = some (H .pl x.ak)) ∧ (R.incr → last1 st x < x.idx + 1))
abbrev closeOK (R : Rules) (a : Nat) (st : St) (x : Act) : Prop :=
  a = (curSc st x).hi → R.hiNeed → need2 st x = 0
abbrev balanceOK (st : St) (x : Act) : Prop :=
  x.v' ≤ st.u + x.o.val ∧ st.u + x.o.val - x.v' < 2^63

def ActOK (R : Rules) (E : Env) (P : Pub) (a : Nat) (st : St) (x : Act) : Prop :=
  openingOK R E x ∧ memberOK R E P x ∧ outputOK R x ∧ scopeOK R P a st x ∧ policyOK R E st x ∧ rowOK R E P st x ∧ closeOK R a st x ∧ balanceOK st x
instance : Decidable (ActOK R E P i st x) :=
  have : Decidable (openingOK R E x) := inferInstance
  have : Decidable (memberOK R E P x) := inferInstance
  have : Decidable (outputOK R x) := inferInstance
  have : Decidable (scopeOK R P i st x) := inferInstance
  have : Decidable (policyOK R E st x) := inferInstance
  have : Decidable (rowOK R E P st x) := @instDecidableAnd _ _ inferInstance inferInstance
  have : Decidable (closeOK R i st x) := inferInstance
  have : Decidable (balanceOK st x) := inferInstance
  @instDecidableAnd _ _ ‹_› (@instDecidableAnd _ _ ‹_› (@instDecidableAnd _ _ ‹_› (@instDecidableAnd _ _ ‹_›
    (@instDecidableAnd _ _ ‹_› (@instDecidableAnd _ _ ‹_› (@instDecidableAnd _ _ ‹_› ‹_›))))))

def next (E : Env) (a : Nat) (st : St) (x : Act) : St :=
  if a = (curSc st x).hi then { u := st.u + x.o.val - x.v', need := need2 st x }
  else { u := st.u + x.o.val - x.v', opn := 1, sc := curSc st x, pol := pol1 E st x,
         need := need2 st x, last := last2 st x }

def initSt (pub : Int) : St := { u := (2^62 - pub).toNat }

structure Cell where
  a0 : Act
  a1 : Act
  lkIn : Tm := z
  lkOut : Tm := z
  stIn : St := {}       -- witness
  saltIn : Tm := z
  saltOut : Tm := z
  deriving DecidableEq, Repr

def Cell.mid (E : Env) (i : Nat) (c : Cell) : St := next E (2*i) c.stIn c.a0
def Cell.out (E : Env) (i : Nat) (c : Cell) : St := next E (2*i+1) (c.mid E i) c.a1

def CellOK (R : Rules) (E : Env) (P : Pub) (i m : Nat) (c : Cell) : Prop :=
  (i < m ∧ m ≤ 2048 ∧ P.h + 64 < 2^32 ∧ P.phi < 2^51 ∧ -2^51 < P.pub ∧ P.pub < 2^51) ∧
  (i = 0 → c.lkIn = z ∧ c.stIn = initSt P.pub) ∧
  (i ≠ 0 → c.lkIn = lkT c.saltIn c.stIn ∧ (R.range → c.stIn.ok)) ∧
  ActOK R E P (2*i) c.stIn c.a0 ∧ ActOK R E P (2*i+1) (c.mid E i) c.a1 ∧
  (i + 1 = m → (R.endU → (c.out E i).u = 2^62) ∧ (R.endOpen → (c.out E i).opn = 0) ∧ c.lkOut = z) ∧
  (i + 1 ≠ m → c.lkOut = lkT c.saltOut (c.out E i))
instance : Decidable (CellOK R E P i m c) := by unfold CellOK; infer_instance

/-- each cell has its own witness; only the link values join them -/
def CellsOK (R : Rules) (E : Env) (P : Pub) (m : Nat) : Nat → List Cell → Prop
  | _, [] => True
  | i, c :: l => CellOK R E P i m c ∧ (R.link → ∀ c' ∈ l.head?, c.lkOut = c'.lkIn) ∧ CellsOK R E P m (i+1) l
instance decCells : (i : Nat) → (l : List Cell) → Decidable (CellsOK R E P m i l)
  | _, [] => isTrue trivial
  | i, _ :: l => by unfold CellsOK; have := decCells (R := R) (E := E) (P := P) (m := m) (i+1) l; infer_instance

/-! ## consensus -/
structure Tx where
  cells : List Cell
  rest : Tm := z      -- digests of compact and rest
  xd : Tm := z
  xin : Nat := 0
  xout : Nat := 0
  nX : Nat := 0
  h : Nat := 0
  deriving DecidableEq, Repr

def actsOf (l : List Cell) : List Act := l.flatMap fun c => [c.a0, c.a1]
def Tx.acts (tx : Tx) : List Act := actsOf tx.cells
def Tx.nfs (tx : Tx) : List Tm := tx.acts.map (·.nf)
def Tx.cms (tx : Tx) : List Tm := tx.acts.map (·.cm)
def Tx.eff (E : Env) (tx : Tx) : Tm := E.branch ∥ enc tx.nfs ∥ enc tx.cms ∥ tx.rest ∥ tx.xd ∥ n tx.xout ∥ n tx.nX
def Tx.txid (E : Env) (tx : Tx) : Tm := H .txid (tx.eff E)
def Tx.sh (E : Env) (tx : Tx) : Tm := H .sh (tx.eff E ∥ n tx.xin)
def Tx.pub (tx : Tx) : Int := (tx.xout : Int) - tx.xin
def Tx.phi (E : Env) (tx : Tx) (b : Nat) : Nat := 2 * (tx.cells.length * b) + tx.nX * E.bX
def Tx.share (E : Env) (tx : Tx) : Nat := tx.cells.length * E.bmin + tx.nX * E.bX
def Tx.P (E : Env) (tx : Tx) (c : Tm × Nat) : Pub := ⟨tx.h, tx.phi E c.2, tx.pub, c.1, tx.sh E⟩
def outLeaves (phi : Nat) : List Tm → List Tm
  | [] => []
  | c :: l => leafT c 0 phi 0 0 :: l.map (leafT · 0 0 0 0)
def mintLeaves (R : Rules) (t : Nat) : Nat → List (Nat × Tm) → List Tm
  | _, [] => []
  | j, (mu, c) :: l => (if R.mintPos then leafT c 1 mu t j else leafT c 1 mu 0 0) :: mintLeaves R t (j+1) l

/-- ledger; the height of the open block is ctx.length. `acc` is a ghost log (height, ctx(h), tx). -/
structure Led where
  ctx : List (Tm × Nat) := []
  leaves : List Tm := []
  filed : List Tm := []
  pool : Int := 0
  ext : Int := 0        -- transparent value
  fees : Int := 0       -- miner's share in the open block
  burnt : Int := 0
  bburn : Int := 0      -- burn of the open block
  issued : Int := 0
  acc : List (Nat × (Tm × Nat) × Tx) := []

inductive Evt
  | tx (tx : Tx)                       -- m > 0
  | transparent (xin xout : Nat)       -- m = 0
  | close (mints : List (Nat × Tm)) (xout : Nat) (lay : List Tm) (b : Nat) (claim : Nat)
      -- coinbase, then ctx(t): any slot layout of the leaves, any price

def Led.c (s : Led) (h : Nat) : Tm × Nat := s.ctx.getD h (z, 0)

/-- everything except "nf is new". The test pool >= 0 is NOT assumed (it is proved). -/
def CoreOK (R : Rules) (E : Env) (s : Led) : Evt → Prop
  | .tx tx => tx.cells ≠ [] ∧ tx.h % 8 = 0 ∧ (R.age → s.ctx.length ≤ tx.h + 64) ∧ tx.h + 11 ≤ s.ctx.length ∧
      CellsOK R E (tx.P E (s.c tx.h)) tx.cells.length 0 tx.cells
  | .transparent xin xout => xout ≤ xin
  | .close mints xout lay b claim => mints.length ≤ 16 ∧ (∀ m ∈ mints, 0 < m.1 ∧ m.1 < 2^51) ∧
      E.bmin ≤ b ∧ (b < 2^36 ∧ (R.claim → 2 * claim ≤ s.bburn.toNat)) ∧
      (R.cbSum → (xout : Int) + ((mints.map (·.1)).sum : Nat) = E.subsidy s.ctx.length + s.fees + claim) ∧
      lay.length ≤ 3 ^ E.depth ∧
      (∀ x ∈ lay, x ∈ s.leaves ++ mintLeaves R s.ctx.length 0 mints ∨ x = emptyT) ∧
      (∀ x ∈ s.leaves ++ mintLeaves R s.ctx.length 0 mints, x ∈ lay)
instance : Decidable (CoreOK R E s e) := by cases e <;> (unfold CoreOK; infer_instance)

/-- fresh nullifiers with the native set -/
def Fresh (s : Led) : Evt → Prop
  | .tx tx => tx.nfs.Nodup ∧ ∀ x ∈ tx.nfs, x ≠ z ∧ x ∉ s.filed
  | _ => True
instance : Decidable (Fresh s e) := by cases e <;> (unfold Fresh; infer_instance)

def apply (R : Rules) (E : Env) (s : Led) : Evt → Led
  | .tx tx => let phi := tx.phi E (s.c tx.h).2
      { s with leaves := s.leaves ++ outLeaves phi tx.cms, filed := s.filed ++ tx.nfs,
               pool := s.pool - (tx.pub + phi), ext := s.ext + tx.pub,
               fees := s.fees + tx.share E, bburn := s.bburn + (phi - tx.share E : Int),
               acc := s.acc ++ [(s.ctx.length, s.c tx.h, tx)] }
  | .transparent xin xout => { s with ext := s.ext + xout - xin, fees := s.fees + xin - xout }
  | .close mints xout lay b claim =>
      { s with ctx := s.ctx ++ [(noteTree E.depth (lay.getD · emptyT) 0, b)],
               leaves := s.leaves ++ mintLeaves R s.ctx.length 0 mints,
               pool := s.pool + ((mints.map (·.1)).sum : Nat), ext := s.ext + xout, fees := 0,
               burnt := s.burnt + s.bburn - claim, bburn := 0,
               issued := s.issued + E.subsidy s.ctx.length }

abbrev StepOK (R : Rules) (E : Env) (s : Led) (e : Evt) : Prop := CoreOK R E s e ∧ (R.newNf → Fresh s e)

inductive Steps (R : Rules) (E : Env) : Led → Led → Prop
  | refl (s) : Steps R E s s
  | step {s s'} (e) : Steps R E s s' → StepOK R E s' e → Steps R E s (apply R E s' e)
abbrev Reach (R : Rules) (E : Env) (s : Led) : Prop := Steps R E {} s

/-- executable form, for examples -/
def run (R : Rules) (E : Env) (s : Led) : List Evt → Option Led
  | [] => some s
  | e :: l => if StepOK R E s e then run R E (apply R E s e) l else none
/-! ## vocabulary of the theorems -/
def vOf : Tm → Nat | H .cm (_ ∥ n v ∥ _) => v | _ => 0
/-- the value consensus gave a leaf -/
def valOf : Tm → Nat | H .leaf (c ∥ n mode ∥ n amt ∥ _) => if mode = 0 then vOf c - amt else amt | _ => 0
def lamOf : Tm → Tm | H .nf (_ ∥ _ ∥ lam ∥ _) => lam | _ => z
def Led.unspent (s : Led) : List Tm := s.leaves.filter fun l => l ∉ s.filed.map lamOf

/-- t rows with strictly increasing leaf indices of kr, each valid on m -/
def Quorum (E : Env) (g t : Nat) (kr m : Tm) : Prop :=
  ∃ ks : List (Nat × Tm), ks.length = t ∧ ks.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ k ∈ ks, keyAt 4 k.1 kr = some (H .pl k.2) ∧ E.Vf g k.2 m = true

/-- the tiling statement: sc a is the scope that action a runs under -/
structure Tiling (E : Env) (P : Pub) (acts : List Act) (sc : Nat → Sc) : Prop where
  ok : ∀ a, a < acts.length → (sc a).ok
  mem : ∀ a, a < acts.length → (sc a).lo ≤ a ∧ a ≤ (sc a).hi ∧ (sc a).hi < acts.length
  part : ∀ a b, a < acts.length → (sc a).lo ≤ b → b ≤ (sc a).hi → sc b = sc a
  dl : ∀ a, a < acts.length → P.h + 64 ≤ (sc a).D
  dlHi : ∀ a, a < acts.length → (sc a).D ≤ P.h + 1216
  fee : P.phi ≤ (sc 0).cap ∧ (sc 0).cap ≤ acts[0]!.v'
  quorum : ∀ a, a < acts.length → 1 ≤ acts[a]!.o.t ∧ Quorum E acts[a]!.alg acts[a]!.o.t acts[a]!.o.kr (msgT P.sh (sc a))

/-- what the ledger proofs use of one action -/
structure Local (E : Env) (P : Pub) (x : Act) : Prop where
  nf : x.nf = x.o.nf x.alg
  src : x.o.val = 0 ∨ noteAt E.depth x.pos P.root = some (x.o.lam x.alg)
  cm : x.cm = cmT x.v' x.nf x.rcm' x.pk'
  mode : (x.o.mode = 0 ∧ x.o.amt ≤ x.o.v) ∨ (x.o.mode = 1 ∧ x.o.v = 0)
  alg : x.alg ∈ E.algs

/-- the interface between the cell relation and consensus -/
structure TxFacts (E : Env) (P : Pub) (acts : List Act) : Prop where
  ne : acts ≠ []
  loc : ∀ x ∈ acts, Local E P x
  bal : (((acts.map (·.o.val)).sum : Nat) : Int) - ((acts.map (·.v')).sum : Nat) = P.pub
  tile : ∃ sc, Tiling E P acts sc
end ShieldedLedgerModel

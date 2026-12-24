import PrunedLedger.CoinPlans
import PrunedLedger.MemoScan
/-! Padded plans with their memo, sound tables, the sweep -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G' : Tokens) (Q : Kem)
/-- inputs, payees, a rest note (k, v); signers in any order; coins z, fillers -/
structure Order where
  (r : Row) (A : Roster) (sg : List Signer) (host : Signer) (li : Nat) (ins : List (Nat × Note Nat)) (ps : List Pay)
  (k v cap : Nat) (vb : Int) (id ex : Nat) (ext : List Nat) (eb par : Nat) (z fill : Nat → Nat → Nat)
namespace Order
variable (O : Order)
def a : Acct := ⟨O.A.avk H, O.A.vr⟩
def used : Nat := O.ins.length + O.ps.length + 1
def c : Nat := max O.ps.length (max ((O.used + O.r.C - 1) / O.r.C) ((O.A.thr + O.r.lam - 1) / O.r.lam))
def req : Req Nat := let pk := (O.a H).pk H O.k
  ⟨O.ins, O.ps.map (fun y => (y.pk, y.v)) ++ (pk, O.v) :: List.replicate (O.r.C * O.c - O.used) (0, 0), pk, O.cap, O.cap,
    O.vb, O.id, O.r.br :: O.ex :: O.ext, O.eb, []⟩
def ψ (n : Nat) : Nat := H .pad [rho H (O.A.keys H) (O.req H) O.z _root_.id, O.z 2 n]
def coins (role n : Nat) : Nat := if role ≠ 3 then O.z role n else match O.ps[n - O.ins.length]? with
  | some y => (y.note H O.par (O.ψ H n)).rcm
  | none => if n + 1 = O.used then G H 11 [G H 15 [O.par, (O.a H).xk H O.par, O.k, O.v], O.ψ H n] else O.z 3 n
def job0 (memo : List Nat) : Job :=
  ⟨O.r, O.A, O.sg.insertionSort (·.place ≤ ·.place), O.host, O.li, O.req H, O.coins H, memo⟩
/-- for each payee's output, at its place, the entry of the first payee that gives its note -/
def ents : List (List Nat) := (order H (O.A.keys H) (O.req H) O.z _root_.id).zipIdx.filterMap fun x =>
  if O.ins.length ≤ x.1.2 then O.ps[x.1.2 - O.ins.length]?.bind fun y => let N := y.note H O.par (O.ψ H x.1.2)
    (O.ps.find? fun y => y.note H O.par N.ψ = N).map (·.entry H Q (O.a H) O.par (cmOf H N) x.2) else none
def body : List (List Nat) := (O.ents H Q ++ (List.range (O.c - (O.ents H Q).length)).map
  fun i => (List.range 11).map (O.fill i)).insertionSort fun e e' => G H 13 [e.getD 0 0] ≤ G H 13 [e'.getD 0 0]
def job : Job := let m := fun n => pad H 4 n [O.par, (O.a H).xk H O.par, ((O.job0 H []).eff T H).a (O.c - 1)]
  O.job0 H ([O.par, O.z 7 2 ^^^ m 0, O.cap ^^^ m 1, O.k ^^^ m 2, O.v ^^^ m 3] ++ (O.body H Q).flatten)
structure Ok : Prop where
  row : O.r ∈ T.rows
  req : (O.req H).Ok (T.par O.r) H (O.A.keys H)
  thr : 1 ≤ O.A.thr ∧ O.A.thr ≤ O.r.tmax
  d3 : O.ex ≠ 0 ∨ O.eb < 2 ^ 64 - 1
  sg : O.sg.length = O.A.thr ∧ (O.sg.map (·.place)).Nodup ∧ O.A.pairs.length ≤ 16 ∧
    ∀ s ∈ O.sg, O.A.pairs[s.place]? = some (s.key H S)
  pads : ∀ i < O.r.C * O.c, ∀ i' < O.r.C * O.c, O.z 2 i = O.z 2 i' → i = i'
  strs : O.par ∈ O.r.vers ∧ ∀ y ∈ O.ps,
    Q.wf y.ke ∧ OfVersion y.k O.par ∧ inner y.k = y.own ∧ (y.own → y.pk = (O.a H).pk H y.k)
/-- the count of own notes is at most 4 -/
abbrev Few : Prop := ownCount H (O.a H) ((O.job T H Q).plan T H).run O.ps ≤ 4
/-- one input, all of it to the rest note, for block h -/
def sweep (h k : Nat) (N : Note Nat) : Order := { O with
  r := T.row h, ins := [(k, N)], ps := [], v := N.v, cap := 0, vb := 0, id := 0, ex := h, ext := [], eb := ep T.P h
  par := (T.row h).vers.headD 0 }
/-- thr fitted a row that has begun; thr members are at hand; the pad coins z 2 that a plan can use differ -/
def Enrolled (h : Nat) : Prop := (∃ r ∈ T.rows, r.first ≤ h ∧ O.A.thr ≤ r.tmax) ∧ 1 ≤ O.A.thr ∧
  (O.sg.length = O.A.thr ∧ (O.sg.map (·.place)).Nodup ∧ O.A.pairs.length ≤ 16 ∧
    ∀ s ∈ O.sg, O.A.pairs[s.place]? = some (s.key H S)) ∧
  ∀ i < (T.row h).nmax, ∀ i' < (T.row h).nmax, O.z 2 i = O.z 2 i' → i = i'
end Order
structure Table.Sound : Prop where
  rise : T.rows.Pairwise fun r r' => r.tmax ≤ r'.tmax
  row : ∀ r ∈ T.rows, 1 ≤ r.lam ∧ r.tmax ≤ r.lam * (r.nmax / r.C) ∧ (r.file ≠ .Sp → r.tmax = r.lam) ∧
    2 ≤ r.C * (r.nmax / r.C) ∧ r.vers ≠ []
/-- the signer that a seed gives -/
def seedSigner (kind lab : Nat) (x : Nat × Nat × Nat) : Signer :=
  ⟨x.1, sigKey H (H .acc [H .kid [x.2.1, 1], kind, lab]), H .prf [H .kid [x.2.1, 2], kind, lab], x.2.2⟩
end PrunedLedger.M

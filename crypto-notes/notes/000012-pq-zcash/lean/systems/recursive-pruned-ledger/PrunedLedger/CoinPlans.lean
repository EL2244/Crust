import PrunedLedger.LinkedSafeAccounts
/-! Plans of the recursive design, on a table z of coins (role, index). -/
namespace PrunedLedger.M
section
variable {W : Type} [NatCast W] (P : Params) (H : Hash W)
local notation:max "♯" n:max => ((n : Nat) : W)
def coin (_ : Hash W) (_ : Keys W) (_ : Req W) (z : Nat → Nat → W) (role i : Nat) : W := z role i
variable (K : Keys W) (q : Req W) (z : Nat → Nat → W) (dec : W → Nat)
def order : List (((Nat × Note W) ⊕ (W × Nat)) × Nat) :=
  (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx.insertionSort
    fun x y => dec (coin H K q z 0 x.2) ≤ dec (coin H K q z 0 y.2)
def ground : W := if q.id ≠ 0 then H .pub [q.id] else
  match (order H K q z dec).findSome? (·.1.getLeft?) with | some x => (x.2.tri H).cm H | none => ♯0
def clearAt : Nat := if q.id ≠ 0 then 0 else (order H K q z dec).findIdx (·.1.isLeft) / P.C
def rho : W := H .rho [coin H K q z 7 1, ground H K q z dec]
def pitems : List (Item W) := (order H K q z dec).map fun x =>
  let co := fun role => coin H K q z role x.2
  match x.1 with
  | .inl (k, N) => ⟨.spend (K.full H k N) (co 1), ⟨true, N, co 1⟩, K.β k⟩
  | .inr (pk, v) => ⟨.out (H .ak [K.avk, co 4]) v (co 1) (H .own [co 3, pk]) (co 2),
      ⟨false, ⟨pk, v, H .pad [rho H K q z dec, co 2], co 3⟩, co 1⟩, co 4⟩
def vacantβ (j : Nat) : List W :=
  (List.range (P.C - (chunk P (pitems H K q z dec) j).length)).map (coin H K q z 5)
def dcell (j : Nat) : DCell W :=
  let its := pitems H K q z dec
  { acts := (chunk P its j).map (·.d), β := (chunk P its j).map (·.β) ++ vacantβ P H K q z dec j
    ζ := coin H K q z 6 j, ρ := rho H K q z dec
    σ := ((dec (coin H K q z 7 0) - q.vb + ((its.take ((j + 1) * P.C)).map fun i : Item W => i.act.net).sum
          - if j + 1 = q.c P then q.w else 0) % 2 ^ 64).toNat
    o := (decide (j < clearAt P H K q z dec)).toNat, eb := q.eb
    fee := if j + 1 = q.c P then some ⟨q.pks, coin H K q z 7 2, q.w, q.cap⟩ else none }
def popen (j : Nat) : Opening W :=
  Run.opening P H ⟨K.avk, ⟨0, 0, 0, [], [], []⟩, 0, q.c P, []⟩ (dcell P H K q z dec j)
def pcell (j : Nat) : Cell W :=
  let clear := j = clearAt P H K q z dec
  let last := j + 1 = q.c P
  { prev := popen P H K q z dec ((j + q.c P - 1) % q.c P)
    γ := H .rng [coin H K q z 6 j, ♯0, q.c P], ρ := rho H K q z dec
    τ := if clear then coin H K q z 7 1 else ♯0, g := if clear then ground H K q z dec else ♯0
    acts := (chunk P (pitems H K q z dec) j).map (·.act)
    vacant := (vacantβ P H K q z dec j).map fun b => H .ak [K.avk, b]
    eb := q.eb, new := j = 0, clear := clear
    κs := if last then H .own [coin H K q z 7 2, q.pks] else ♯0
    w := if last then q.w else 0, cap := if last then q.cap else 0 }
def plan (memo : List Nat) : Plan W :=
  let js := List.range (q.c P)
  { ins := q.ins, cells := js.map (pcell P H K q z dec)
    run := ⟨K.avk, ⟨q.n, q.vb, q.id, q.ext, memo, js.map fun j => (popen P H K q z dec j).desc H⟩,
      0, q.c P, js.map (dcell P H K q z dec)⟩
    sw := fun sig => js.map fun j => ⟨K.avk, (pcell P H K q z dec j).γ,
      (popen P H K q z dec j).rest H, (dcell P H K q z dec j).β, 0, q.c P, sig⟩ }
end
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
/-- a signer of tokens that never refuses -/
def Tokens.Correct : Prop := ∀ η ask l, G.ver (H .ot [η, H .tk [ask]]) l (G.sign η ask l) = true
structure Signer where (place r ask η : Nat) deriving Inhabited
def Signer.key (s : Signer) : Nat × Nat := (S.pub s.r, H .tk [s.ask])
def Roster.keys (A : Roster) : Keys Nat :=
  ⟨A.avk H, H .key [A.vr, 3], fun k => H .key [A.vr, 1, k], fun k => H .key [A.vr, 2, k], fun _ => none⟩
/-- a request under row r: roster, signers by place, coins, memo; under Eo signer number li is linked, or ot blinds
the key of host if there is no such signer -/
structure Job where
  (r : Row) (A : Roster) (sg : List Signer) (host : Signer) (li : Nat) (q : Req Nat)
  (z : Nat → Nat → Nat) (memo : List Nat)
namespace Job
variable (J : Job)
def c : Nat := J.q.c (T.par J.r)
/-- the signer of slot number n -/
def who (n : Nat) : Signer := J.sg.getD (min n (J.A.thr - 1)) default
def cell (j : Nat) : List Signer := (List.range (if J.r.file = .Cy then J.A.thr else J.r.lam)).map fun i =>
  J.who (if J.r.lam < J.A.thr then J.r.lam * j + i else i)
def bd (j : Nat) : Nat := (J.who (J.r.lam * j + J.r.lam - 1)).place
def coins (role i : Nat) : Nat :=
  if role = 6 ∧ J.r.lam < J.A.thr then H .spr [J.z 6 i, i, J.bd i, J.r.lam] else J.z role i
def plan : Plan Nat := M.plan (T.par J.r) H (J.A.keys H) J.q (J.coins H) id J.memo
def eff : Eff Nat := (J.plan T H).run.eff
def slot (s : Signer) : Slot := ⟨S.pub s.r, H .tk [s.ask], sibs (H .mem) 4 (J.A.leaves H) s.place,
  S.sign s.r ((J.plan T H).run.msg H), s.η⟩
def au (j : Nat) : Au :=
  let P := T.par J.r; let K := J.A.keys H; let z := J.coins H; let p := (j + J.c T - 1) % J.c T
  let β := fun j => (dcell P H K J.q z id j).β; let rest := fun j => (popen P H K J.q z id j).rest H
  ⟨J.A.pol H, H .rng [z 6 j, 0, J.c T], rest j, β j, 0, J.c T, (J.cell j).map (J.slot T H S), J.z 6 j, J.bd j, z 6 j,
    J.z 6 p, J.bd p, z 6 p, (β p).headD 0, (β p).tail.map fun b => H .ak [K.avk, b], rest p⟩
/-- the evidence under Q, Sp and Cy -/
def sigs : Ev := ⟨(List.range (J.c T)).map (J.au T H S), []⟩
/-- the evidence under Eo: ot, one link for each cell, and the token under ot -/
def links : LinkedMode.Ev :=
  let s := (J.eff T H).s H 0; let o := J.sg.getD J.li J.host; let ot := H .ot [o.η, H .tk [o.ask]]
  ⟨ot, (List.range (J.c T)).map fun j => ⟨{ J.au T H S j with
    slots := J.sg.map fun y => { J.slot T H S y with sig := G.sign y.η y.ask s } }, ot, s, J.c T, J.li⟩, G.sign o.η o.ask s⟩
/-- under Eo the tokens in this job's evidence verify: no signer refuses the job's label -/
def Answered : Prop := J.r.file = .Eo → let s := (J.eff T H).s H 0
  ∀ y ∈ J.sg.getD J.li J.host :: J.sg, G.ver (H .ot [y.η, H .tk [y.ask]]) s (G.sign y.η y.ask s) = true
def ev : LinkedOwners.Ev := (J.sigs T H S, J.links T H S G)
/-- the request to signer number n -/
def press (n : Nat) : Press :=
  ⟨(J.plan T H).run, J.A.thr, (J.A.pol H).root, J.A.vr, (J.who n).key H S, 0⟩
def form (ch : Chain) (ℓ fee : Nat) : WForm := build (T.par J.r) H (J.plan T H) 0 (ch.take ℓ) fee
/-- what the evidence needs: the row, and thr signers at rising places -/
structure Fit : Prop where
  row : J.r ∈ T.rows
  br : J.q.ext.getD 0 0 = J.r.br
  thr : 1 ≤ J.A.thr ∧ J.A.thr ≤ J.r.tmax ∧ J.A.thr ≤ J.r.lam * J.c T
  narrow : J.r.file ≠ .Sp → J.A.thr ≤ J.r.lam
  sg : J.sg.length = J.A.thr ∧ J.sg.Pairwise (·.place < ·.place) ∧ J.A.pairs.length ≤ 16 ∧
    ∀ s ∈ J.sg, J.A.pairs[s.place]? = some (s.key H S)
structure Ok : Prop where
  row : J.r ∈ T.rows
  br : J.q.ext.getD 0 0 = J.r.br
  req : J.q.Ok (T.par J.r) H (J.A.keys H)
  full : J.q.n = J.r.C * J.c T
  thr : 1 ≤ J.A.thr ∧ J.A.thr ≤ J.r.tmax ∧ J.A.thr ≤ J.r.lam * J.c T
  narrow : J.r.file ≠ .Sp → J.A.thr ≤ J.r.lam
  d3 : J.q.ext.getD 1 0 ≠ 0 ∨ J.q.eb < 2 ^ 64 - 1
  sg : J.sg.length = J.A.thr ∧ J.sg.Pairwise (·.place < ·.place) ∧ J.A.pairs.length ≤ 16 ∧
    ∀ s ∈ J.sg, J.A.pairs[s.place]? = some (s.key H S)
  pads : ∀ i < J.q.n, ∀ i' < J.q.n, J.z 2 i = J.z 2 i' → i = i'
def ins : List (Full Nat) := J.q.ins.map fun x => (J.A.keys H).full H x.1 x.2
/-- due after the forms b of the block that follows ch -/
structure Due (ch : WChain) (b : List WForm) (ℓ fee : Nat) : Prop where
  n2 : ℓ ≤ ch.length ∧ ch.length < (ep T.P ℓ + 2) * T.P.E ∧ ep T.P ℓ ≤ J.q.eb ∧ fee ≤ J.q.cap
  n7 : J.r = T.row ch.length ∧ (J.q.ext.getD 1 0 = 0 ∨ ch.length ≤ J.q.ext.getD 1 0)
  ins : ∀ N ∈ J.ins H, Credited T.P H (ch ++ [b]).pub N ∧ Leaf (ch.pub.take ℓ) (N.cm H)
  id : Unused (ch ++ [b]).pub J.q.id
abbrev Young (ch : Chain) (ℓ : Nat) : Prop := ∀ c ∈ (J.plan T H).cells,
  (c.ins.map fun N => ep T.P ℓ - born (ch.take ℓ) (N.cm H) / T.P.E).sum ≤ J.r.K
def calls (ch : WChain) (b : List WForm) (ℓ fee : Nat) : List Call :=
  M.calls T H (ch ++ [b]) ++ formCalls T H (T.par J.r) (ch ++ [b]).pub (J.form T H ch.pub ℓ fee) ++
  (J.ins H).flatMap (·.calls H (epochs T.P (ch ++ [b])))
end Job
abbrev Sized (ch : Chain) : Prop := ch.length < 2 ^ T.P.d' ∧ ∀ b ∈ ch.zipIdx, (leaves b.1).length ≤ (T.row b.2).ν
/-- the form passes at its place: all cells at an_ℓ, with V8 if the inputs are young; the pool covers the block's mints and changes, so the counter passes without them -/
def Passes (J : Job) (ch : WChain) (b : List WForm) (ℓ fee : Nat) : Prop := let Y := J.form T H ch.pub ℓ fee
  Wd T H (ch ++ [b ++ [Y]]) ∧ N2 T.P ch.length Y.toForm ∧ Y.ins.Perm (J.ins H) ∧
  val (·.change.v) (b ++ [Y]) ≤ pool (ch ++ [b ++ [Y]]).pub ∧
  ∀ j < Y.eff.c, let x := Y.inst (T.par J.r) (an T H ch.pub ℓ) j
    VRest H (T.par J.r) x (Y.v j) (span T H (ancs T H ch.pub ℓ)) ∧ (J.Young T H ch.pub ℓ → V8 (T.par J.r) H x (Y.v j)) ∧
    ∀ N ∈ (Y.v j).ins, ∀ f < Y.e, N.nf H f ∉ 0 :: F T.P ch.pub f
end PrunedLedger.M

import PrunedLedger.Derivations
import PrunedLedger.LiftsAnchors
import PrunedLedger.PaddedPlans
import PrunedLedger.Pruning
/-! Named derivations: the programs behind completeness -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (dc : Nat) (r : Row) (ch : Chain)
def treeTk : Nat → List Nat → List Take
  | d + 1, x :: l => treeTk d ((x :: l).take (2 ^ d)) ++ treeTk d ((x :: l).drop (2 ^ d)) ++
      [.join true (tree (H .jn) d ((x :: l).take (2 ^ d))) (tree (H .jn) d ((x :: l).drop (2 ^ d)))]
  | _, _ => []
def chainTk (W : Nat) : List Nat → List Take | [] => [] | u :: l => .join false W u :: chainTk (H .ls [W, u]) l
def cutTk (W : Nat) : List Nat → List Take | [] => [] | u :: l => cutTk (H .ls [W, u]) l ++ [.split false W u]
def authTk (x : Eff Nat) (e : LinkedOwners.Ev) (j : Nat) : List Take := let a := e.1.a j; let t := (a.slots.map (·.place)).reverse
  match r.file with
  | .Eo => [.dl (x.a j) (LinkedMode.cc H e.2.ot (x.s H 0) x.c r.br) (e.2.k j), .dr (x.s H 0) e.2.ot e.2.tok]
  | .Cy => [.ok a.pol (a.msg H (x.tx H)) none a.slots 0 t, .si (x.a j) (x.tx H) j (x.prev j) a t]
  | _ => [.si (x.a j) (x.tx H) j (x.prev j) a []]
/-- the files fit their trees -/
def Fits (ch : Chain) : Prop := ch.length ≤ 2 ^ T.P.d' ∧ ∀ ℓ f, (F T.P (ch.take ℓ) f).length < 2 ^ T.P.d
def Cache.child (c : Cache) : Child := let ws := c.facts.map (·.word H)
  ⟨c.lo, c.an, tree (H .ct) dc ws, c.facts.zipIdx.map fun x => (x.1, sibs (H .ct) dc ws x.2)⟩
def held' (L : List (Nat × Nat)) (ℓ : Nat) : Cache :=
  ⟨an T H ch ℓ, an T H ch ℓ, L.map fun x => .un (min x.1 (ep T.P ℓ)) (ep T.P ℓ) x.2⟩
def sync (lo ℓ : Nat) (ls : List Lift) (fs : List (Fact × Nat × List (Nat × Read))) : CStep :=
  .read (an T H ch lo) (ep T.P ℓ) (rt T.P H (ch.take ℓ)) (hist T.P H (ch.take ℓ)) (span T H (ancs T H ch ℓ)) ls fs
/-- a cache for births and keys L: one sync and one update a height -/
def cacheD (L : List (Nat × Nat)) : Nat → List Step
  | 0 => [.cache (sync T H ch 0 0 [] (L.map fun x => (.un 0 0 x.2, 0, [])))]
  | ℓ + 1 => let e := ep T.P (ℓ + 1); let f := ep T.P ℓ
    let s := sync T H ch ℓ (ℓ + 1) [liftTo T H ch ℓ (ℓ + 1)] (L.map fun x => (.un (if e ≤ x.1 then e else f) e x.2, 0,
      if x.1 < e ∧ e = f + 1 then (readOf T.P H (ch.take (ℓ + 1)) (H .nf [x.2, f]) f).toList.map (H .nf [x.2, f], ·) else []))
    .cache (.update ((s.cache H).child H dc) ((held' T H ch L ℓ).child H dc) (an T H ch (ℓ + 1)) (held' T H ch L (ℓ + 1)).facts) ::
      .cache s :: cacheD L ℓ
/-- pay, or with cached a cache and val -/
def payD (cached : Bool) (ℓ : Nat) (Y : WForm) (j : Nat) : List Step :=
  let p := Step.pay (Y.inst (T.par r) (an T H ch ℓ) j) (Y.v j) (span T H (ancs T H ch ℓ))
  let L := (Y.v j).spends.map fun s => (s.2.birth T.P, s.1.mk' H)
  if cached then p (some ((held' T H ch L ℓ).child H dc, [])) :: cacheD T H dc ch L ℓ else [p none]
/-- the stamp of one form from its witnesses and evidence: the cells, then one mix -/
def der (cached : Bool) (ℓ : Nat) (Y : WForm) (e : LinkedOwners.Ev) : List Step := let js := List.range Y.eff.c
  let ws := words T H r (fun _ => e.2.ot) [Y.toForm]
  .node (an T H ch ℓ) (js.map fun j => (H .iv (Y.inst (T.par r) 0 j).body, an T H ch ℓ, []))
    (js.flatMap (authTk H r Y.eff e) ++ (treeTk H (Nat.clog 2 (2 * Y.eff.c)) (items T H r (fun _ => e.2.ot) Y.toForm) ++ chainTk H 0 ws)) (top H ws) ::
  js.flatMap (payD T H dc r ch cached ℓ Y)
/-- lift, cut and merge in one mix: from stamps (forms, anchor, lifts) to the stamp of l at a -/
def regroup (ot : Form → Nat) (src : List (List Form × Nat × List Lift)) (l : List Form) (a : Nat) : Step :=
  .node a (src.map fun s => (top H (words T H r ot s.1), s.2)) (src.flatMap (fun s =>
    if (words T H r ot s.1).length = 1 then [] else cutTk H 0 (words T H r ot s.1)) ++ chainTk H 0 (words T H r ot l)) (top H (words T H r ot l))
variable (S : Scheme Nat) (G : Tokens)
/-- ds is a derivation that outputs the root of l at a -/
abbrev Proves (ot : Form → Nat) (ds : List Step) (l : List Form) (a : Nat) : Prop :=
  Der T H S G dc r ds ∧ H .it [top H (words T H r ot l), a] ∈ ds.map (·.out H dc)
/-- the evidence passes the mode of r -/
def Passing (x : Eff Nat) (e : LinkedOwners.Ev) : Prop :=
  if r.file = .Eo then LinkedMode.Pass (T.par r) H G r.br x e.2 else Pass (T.par r) H S G r.file r.lam x e.1
end PrunedLedger.M
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (Q : Kem) (dc : Nat)
/-- the program der proves the stamp of the job's form, by pay steps or (cached) by val steps -/
def Job.Proved (J : Job) (cached : Bool) (ch : Chain) (ℓ fee : Nat) : Prop := let Y := J.form T H ch ℓ fee
  Proves T H dc J.r S G (fun _ => (J.links T H S G).ot) (der T H dc J.r ch cached ℓ Y (J.ev T H S G)) [Y.toForm] (an T H ch ℓ)
/-- one spend of a credited note, alone in the next block; mints are at most M -/
def SweepSpends (cached : Bool) (O : Order) (ch : WChain) (k : Nat) (N : Note Nat) : Prop :=
  let h := ch.length; let O' := O.sweep T h k N; let J := O'.job T H Q; let Y := J.form T H ch.pub h 0
  Wd T H ch → Sized T ch.pub → h + 1 < 2 ^ T.P.d' → (∀ x ∈ forms ch, x.2.eff.vb.natAbs ≤ T.P.M) →
  Accept T.P H (O.A.keys H) ch.pub k N → O.Enrolled T H S h → (if cached then (T.row h).C ≤ 2 ^ dc else
    ep T.P h ≤ born ch.pub (((O.A.keys H).full H k N).cm H) / T.P.E + (T.row h).K) →
  (∀ n, (J.press T H S n).Ok T H) ∧ D5 H Q (O.a H) (T.row h) (J.plan T H).run [] ∧
  LinkedOwners.Files T H S G Y.eff (J.ev T H S G) ∧ Y.ins = [(O.A.keys H).full H k N] ∧ Passes T H J ch [] h 0 ∧
  Sized T (WChain.pub (ch ++ [[Y]])) ∧ J.Proved T H S G dc cached ch.pub h 0
/-- the test of the pruned validator, with mints, on given stamps pf (forms, ot, steps) and words κ -/
def givenTest (pf : Nat → Form → List Form × (Form → Nat) × List Step) (κ : Nat → Form → Nat) : Test := fun h b as _ =>
  (∀ Y ∈ b, Y.eff.n = 0 → IsMint H Y (κ h Y)) ∧ ∀ x ∈ (b.filter (·.eff.n ≠ 0)).zip as,
    x.1 ∈ (pf h x.1).1 ∧ Proves T H dc (T.row h) S G (pf h x.1).2.1 (pf h x.1).2.2 (pf h x.1).1 x.2
def given (pf : Nat → Form → List Form × (Form → Nat) × List Step) (κ : Nat → Form → Nat) (ch : Chain) : DChain :=
  ⟨ch, ((forms ch).filter (·.2.eff.n ≠ 0)).map fun x => ⟨x.1, x.2.ℓ, (pf x.1 x.2).1, (pf x.1 x.2).2.1, (pf x.1 x.2).2.2⟩,
    (forms ch).map fun x => κ x.1 x.2⟩
end PrunedLedger.M

import PrunedLedger.BaseDesign
/-! The lists of calls. -/
namespace PrunedLedger
variable (P : Params) (H : Hash Nat)
def treeCalls (t : Tag) : Nat → List Nat → List Call
  | _, [] => []
  | 0, _ :: _ => []
  | d + 1, x :: l => (t, [tree (H t) d ((x :: l).take (2 ^ d)), tree (H t) d ((x :: l).drop (2 ^ d))]) ::
      (treeCalls t d ((x :: l).take (2 ^ d)) ++ treeCalls t d ((x :: l).drop (2 ^ d)))
def forestCalls (t : Tag) (ls : List (List Nat)) : List Call :=
  ls.flatMap (treeCalls H t P.d) ++ treeCalls H t P.d' (ls.map (tree (H t) P.d))
def climbCalls (t : Tag) : Nat → Path → List Call
  | _, [] => [] | x, s :: π => (t, side x s) :: climbCalls t (H t (side x s)) π
def anchorCalls (ch : Chain) : List Call :=
  (.an, [ep P ch.length, rt P H ch, hist P H ch]) :: forestCalls P H .nd (ch.map leaves) ++
  forestCalls P H .hn (files P H ch (ep P ch.length)) ++
  (List.range (ep P ch.length)).flatMap fun f => (gaps (F P ch f)).map fun g => (.gap, [g.1, g.2])
def Eff.calls (x : Eff Nat) : List Call := [(.tx, x.args), (.pub, [x.id])]
def Tri.calls (t : Tri Nat) : List Call := [(.cm, [t.κ, t.ψ, t.v])]
def Note.calls (N : Note Nat) : List Call := (.own, [N.rcm, N.pk]) :: (N.tri H).calls
/-- a full note, with nullifiers at the epochs fs -/
def Full.calls (N : Full Nat) (fs : List Nat) : List Call :=
  (.nk, [N.nk]) :: (.pk, [N.ak, H .nk [N.nk]]) :: (.mk, [N.nk, N.ak, N.rcm, N.ψ]) ::
    (N.note H).calls H ++ fs.map fun f => (.nf, [N.mk' H, f])
/-- the epochs up to the chain's last plus 1 -/
def epochs {α} (ch : List α) : List Nat := List.range ((ch.length - 1) / P.E + 2)
def Opening.calls (x : Opening Nat) : List Call :=
  [(.link, [x.B, x.ρ, x.σ, x.o, x.eb]), (.cell, [x.rk, x.rest H])]
def Act.calls (ρ : Nat) (fs : List Nat) : Act Nat → List Call
  | .spend N θ => (.sp, [θ, N.cm H]) :: N.calls H fs
  | .out _ v θ κ s => (.pad, [ρ, s]) :: (.out, [θ, Tri.cm H ⟨κ, H .pad [ρ, s], v⟩]) ::
      Tri.calls ⟨κ, H .pad [ρ, s], v⟩
def Evid.calls (N : Full Nat) (x : Evid) : List Call :=
  climbCalls H .nd (N.cm H) x.π ++ x.reads.flatMap fun r => (.nf, [N.mk' H, index P r.π]) ::
    (.gap, [r.lo, r.hi]) :: climbCalls H .hn (H .gap [r.lo, r.hi]) r.π
def Wit.calls (x : Inst) (w : Wit) : List Call :=
  [(.an, [x.e, w.rt, w.hist]), (.rk, w.γ :: w.aks), (.acts, w.bArgs P H x.last.isSome)] ++
  w.prev.calls H ++ (w.opening P H (x.first.getD 0) x.last.isSome).calls H ++
  (if w.clear then [(.rho, [w.τ, w.g])] else []) ++
  (match x.last with
    | some l => (.fee, [w.κs, w.w, w.cap]) :: Tri.calls ⟨w.κs, x.A, w.w - l.1⟩ | none => []) ++
  w.acts.flatMap (·.calls H w.ρ [x.e, x.e + 1]) ++ w.spends.flatMap fun s => s.2.calls P H s.1
def rkCalls (γ avk : Nat) (β : List Nat) : List Call :=
  (.rk, rkArgs H γ avk β) :: β.map fun b => (.ak, [avk, b])
def SWit.calls (tx : Nat) (s : SWit Nat) : List Call := rkCalls H s.γ s.avk s.β ++
  [(.cell, [H .rk (rkArgs H s.γ s.avk s.β), s.rest]), (.msg, [tx, s.lo, s.hi])]
/-- the validator's calls on a form and those that check V -/
def WForm.callsV (Y : WForm) : List Call :=
  Y.eff.calls ++ (List.range Y.eff.c).flatMap fun j => (Y.v j).calls P H (Y.inst P 0 j)
def WForm.callsS (Y : WForm) : List Call :=
  (List.range Y.eff.c).flatMap fun j => (Y.s j).calls H (Y.eff.tx H)
def WForm.calls (Y : WForm) : List Call := Y.callsV P H ++ Y.callsS H
def callsV (ch : WChain) : List Call :=
  (List.range (ch.length + 1)).flatMap (fun ℓ => anchorCalls P H (ch.pub.take ℓ)) ++
  (forms ch).flatMap (·.2.callsV P H)
def calls (ch : WChain) : List Call := callsV P H ch ++ (forms ch).flatMap (·.2.callsS H)
def Run.calls (R : Run Nat) : List Call :=
  [(.tx, R.eff.args), (.msg, [R.eff.tx H, R.lo, R.hi])] ++ R.cells.flatMap fun c =>
    (.rng, [c.ζ, R.lo, R.hi]) :: (.acts, c.bArgs P H) ::
    rkCalls H (H .rng [c.ζ, R.lo, R.hi]) R.avk c.β ++ (R.opening P H c).calls H ++
    (match c.fee with
      | some f => [(.own, [f.rcm, f.pk]), (.fee, [f.κ H, f.w, f.cap])] | none => []) ++
    c.acts.flatMap fun a => (if a.spend then .sp else .out, [a.θ, (a.N.tri H).cm H]) :: a.N.calls H
/-- the note (k, N) of a host -/
def Keys.calls (K : Keys Nat) (k : Nat) (N : Note Nat) (fs : List Nat) : List Call :=
  (.ak, [K.avk, K.β k]) :: N.calls H ++ (K.full H k N).calls H fs
/-- the coins that Plan draws -/
abbrev Req.Uses (q : Req Nat) (r i : Nat) : Prop := (r ≤ 1 ∧ i < q.n) ∨ (2 ≤ r ∧ r ≤ 4 ∧ q.ins.length ≤ i ∧ i < q.n) ∨
  (r = 5 ∧ i < q.c P * P.C - q.n) ∨ (r = 6 ∧ i < q.c P) ∨ (r = 7 ∧ i < 3)
/-- a plan: coins, ρ, outputs, inputs, its run, and the witnesses of the form built at (ℓ, fee) -/
def planCalls (K : Keys Nat) (q : Req Nat) (z : Nat) (memo : List Nat) (sig : Nat) (ch : Chain)
    (ℓ fee : Nat) : List Call :=
  (List.range 8).flatMap (fun r => ((List.range (q.n + P.C + 3)).filter (q.Uses P r)).map
    fun i => (.co, coinArgs K q z r i)) ++
  ([(.pub, [q.id]), (.rho, [coin H K q z 7 1, ground H K q z id])] ++ (K.bd (q.text.getD 0 0 :: q.ext)).toList.flatMap fun b =>
    (List.range (q.c P)).map fun j => (.spr, [coin H K q z 6 j, j, b.2.getD (b.1 * j + b.1 - 1) (b.2.getLastD 0), b.1])) ++
  (q.outs.zipIdx q.ins.length).flatMap (fun x => [(.ak, [K.avk, coin H K q z 4 x.2]),
    (.own, [coin H K q z 3 x.2, x.1.1]), (.pad, [rho H K q z id, coin H K q z 2 x.2])]) ++
  q.ins.flatMap (fun x => K.calls H x.1 x.2 (epochs P ch)) ++ (plan P H K q z id memo).run.calls P H ++
  (build P H (plan P H K q z id memo) sig (ch.take ℓ) fee).calls P H
/-- H' answers as H on D -/
def Agree (H H' : Hash Nat) (D : List Call) : Prop := ∀ c ∈ D, H' c.1 c.2 = H c.1 c.2
/-- clean on all calls (possible as words are naturals; a proof device only) -/
structure Inj : Prop where
  eq : ∀ {t t' a a'}, H t a = H t' a' ↔ t = t' ∧ a = a'
  ne : ∀ {t a}, H t a ≠ 0
end PrunedLedger

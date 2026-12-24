import Ledger.RingOnlyClaims
/-! Shares. The tag shr hashes a coin and a list of entries (lo, x, x'). -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 4000
variable (P : Params) (H : Hash Nat)
abbrev Ents := List (Nat × Nat × Nat)
def shArgs (o : Nat × Ents) : List Nat := o.1 :: o.2.flatMap fun e => [e.1, e.2.1, e.2.2]
def tot (f : Nat × Nat → Nat) (l : Ents) : Nat := (l.map (f ·.2)).sum
def atLo (f : Nat × Nat → Nat) (l : Ents) (lo : Nat) : Nat := tot f (l.filter (·.1 = lo))
/-- output p of cell j, under the descriptor: its opening x and the arguments bs of B -/
structure Line where (j p : Nat) (x : Opening Nat) (bs : List Nat) (N : Note Nat) (θ : Nat)
/-- a request: the run, the words that it opens, foreign outputs, a foreign fee note -/
structure Share where
  (R : Run Nat) (op : List (Nat × Ents)) (fo : List Line) (ff : Option (Opening Nat × List Nat × FeeNote Nat))
namespace Share
variable (s : Share)
def opens (w : Nat) : Option Ents := (s.op.find? fun o => H .shr (shArgs o) = w).map (·.2)
def list (w : Nat) : Ents := (s.opens H w).getD []
abbrev In (j : Nat) : Prop := s.R.lo ≤ j ∧ j < s.R.hi
/-- own outputs: place, note, θ -/
def own : List ((Nat × Nat) × Note Nat × Nat) := (s.R.cells.zipIdx s.R.lo).flatMap fun c =>
  (c.1.acts.zipIdx.filter (!·.1.spend)).map fun a => ((c.2, a.2), a.1.N, a.1.θ)
/-- all outputs displayed -/
def lines : List ((Nat × Nat) × Note Nat × Nat) := s.own ++ s.fo.map fun l => ((l.j, l.p), l.N, l.θ)
def pay (l : (Nat × Nat) × Note Nat × Nat) : Nat :=
  if s.In l.1.1 then l.2.1.v - tot (·.1) (s.list H l.2.2) else atLo (·.1) (s.list H l.2.2) s.R.lo
def payAt (k : Nat × Nat) : Nat := ((s.lines.filter (·.1 = k)).map (s.pay H)).sum
def fee : Option (FeeNote Nat) := s.R.lastFee.or (s.ff.map (·.2.2))
def feeList : Ents := (s.fee.map fun f => s.list H f.rcm).getD []
/-- the part of |vb| that the range pays -/
def part : Nat := if s.R.lastFee.isSome then s.R.eff.vb.natAbs - tot (·.2) (s.feeList H) else atLo (·.2) (s.feeList H) s.R.lo
def payVb : Int := s.R.eff.vb.sign * s.part H
abbrev Under (j : Nat) (x : Opening Nat) (bs : List Nat) : Prop :=
  j < s.R.eff.c ∧ ¬ s.In j ∧ x.desc H = s.R.eff.a j ∧ x.B = H .acts bs
abbrev Ok : Prop := s.R.D1 P H ∧
  (∀ l ∈ s.fo, s.Under H l.j l.x l.bs ∧ l.bs[l.p]? = some (alpha H false l.θ ((l.N.tri H).cm H))) ∧
  (s.fo.map fun l => (l.j, l.p)).Nodup ∧
  (∀ f ∈ s.ff, s.Under H (s.R.eff.c - 1) f.1 f.2.1 ∧ f.2.1.getLast? = some (H .fee [f.2.2.κ H, f.2.2.w, f.2.2.cap])) ∧
  (s.R.lo = 0 ∧ s.R.hi = s.R.eff.c ∨
    (∀ l ∈ s.own, (s.opens H l.2.2).isSome) ∧ ∀ f ∈ s.R.lastFee, (s.opens H f.rcm).isSome) ∧
  (∀ l ∈ s.lines, tot (·.1) (s.list H l.2.2) ≤ l.2.1.v) ∧
  (tot (·.1) (s.feeList H) = 0 ∧ tot (·.2) (s.feeList H) ≤ s.R.eff.vb.natAbs) ∧
  val (·.N.v) (s.R.acts.filter (·.spend)) = val (s.pay H) s.lines + (s.R.lastFee.map (·.w)).getD 0 + s.payVb H
def calls : List Call := s.R.calls P H ++ s.op.map (fun o => (.shr, shArgs o)) ++
  s.fo.flatMap (fun l => (.acts, l.bs) :: (.out, [l.θ, (l.N.tri H).cm H]) :: l.x.calls H ++ l.N.calls H) ++
  s.ff.toList.flatMap fun f => (.acts, f.2.1) :: (.own, [f.2.2.rcm, f.2.2.pk]) ::
    (.fee, [f.2.2.κ H, f.2.2.w, f.2.2.cap]) :: f.1.calls H
end Share
/-- the outputs of Y with their places -/
def places (Y : WForm) : List ((Nat × Nat) × Act Nat) := (List.range Y.eff.c).flatMap fun j =>
  ((Y.v j).acts.zipIdx.filter (!·.1.isSpend)).map fun a => ((j, a.2), a.1)
def SharesPay (an : Nat) (Y : WForm) (ss : List Share) : Prop :=
  let paid := (ss.map (·.payVb H)).sum
  let deposit_case := if Y.eff.vb < 0 then paid - Y.eff.vb else 0   -- that no run takes
  RingOnly.Ring P H an Y → (∀ s ∈ ss, s.Ok P H ∧ s.R.eff.tx H = Y.eff.tx H) →
  (ss.map fun s => (s.R.lo, s.R.hi)).Nodup →
  (∀ o ∈ places Y, (ss.map (·.payAt H o.1)).sum ≤ o.2.v) ∧ (min 0 Y.eff.vb ≤ paid ∧ paid ≤ max 0 Y.eff.vb) ∧
  val (·.2.v) ((places Y).filter fun o => ∀ s ∈ ss, o.1 ∉ s.lines.map (·.1)) +
      (if ∃ s ∈ ss, s.R.lastFee.isSome then 0 else Y.last.w) ≤
    val (·.v) (((List.range Y.eff.c).filter fun j => ∀ s ∈ ss, ¬ s.In j).flatMap fun j => (Y.v j).ins) + deposit_case ∧
  ((∃ s ∈ ss, s.payVb H = Y.eff.vb) → deposit_case = 0)
end PrunedLedger.M

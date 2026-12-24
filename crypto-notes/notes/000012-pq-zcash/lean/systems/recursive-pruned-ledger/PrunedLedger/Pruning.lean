import PrunedLedger.RecursiveDesign
import Ledger.PrunedValidator
/-! Pruning with rows and the fourth word -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat)
/-- any test of height, block, the anchors that its forms name, and the pool counter -/
abbrev Test := Nat → List Form → List Nat → Int → Prop
abbrev Entry (h : Nat) (Y : Form) : Prop :=
  (Y.eff.n = 0 ∧ Y.pairs = []) ∨ N1 (T.at h) Y ∧ N2 T.P h Y ∧ N3 Y ∧ N7 T h Y
def named (a : Nat → Nat) (b : List Form) : List Nat := (b.filter (·.eff.n ≠ 0)).map fun Y => a Y.ℓ
def Valid (t : Test) (ch : Chain) : Prop := ch.length < 2 ^ T.P.d' ∧ N4 T.P ch ∧ ∀ b ∈ ch.zipIdx,
  (leaves b.1).length ≤ (T.row b.2).ν ∧ (∀ Y ∈ b.1, Entry T b.2 Y) ∧ t b.2 b.1 (named (an T H ch) b.1) (pool (ch.take b.2))
/-- St, and: the root over the last epoch's anchors, frontier and number of this epoch's, the counter -/
structure StEpoch extends St where (sp : Nat) (fs : List Nat) (n : Nat) (pool : Int) deriving DecidableEq
def summary (ch : Chain) : StEpoch :=
  let h := ch.length; let e := ep T.P h; let as := ancs T H ch (h + 1)
  { PrunedLedger.summary T.P H ch with
    ans := ((List.range (h + 1)).filter fun ℓ => h / T.P.E ≤ ep T.P ℓ + 1).map fun ℓ => (ℓ, an T H ch ℓ)
    sp := if e = 0 then 0 else tree (H .spn) (T.lg + 1) (ofEp T as (e - 1))
    fs := front (H .spn) (T.lg + 2) (ofEp T as e), n := (ofEp T as e).length, pool := pool ch }
def check (t : Test) (s : StEpoch) (b : List Form) : Prop :=
  s.h + 1 < 2 ^ T.P.d' ∧ (leaves b).length ≤ (T.row s.h).ν ∧ (∀ Y ∈ b, Entry T s.h Y) ∧
  t s.h b (named (fun ℓ => (s.ans.lookup ℓ).getD 0) b) s.pool ∧
  run4 (s.h / T.P.E) s.F0 s.F1 (blockActs (s.h / T.P.E) b)
def step (s : StEpoch) (b : List Form) : StEpoch :=
  let s' := PrunedLedger.step T.P H s.toSt b; let e := ep T.P s'.h; let turn := e ≠ ep T.P s.h
  let cur := if s.n < 2 ^ (T.lg + 1) then froot (H .spn) s.n s.fs.tail else s.fs.headD 0
  let sp := if turn then cur else s.sp; let n := if turn then 0 else s.n
  let a := H .an [e, froot (H .nd) s'.h s'.fr, froot (H .hn) e s'.fh, H .spn [sp, if turn then 0 else cur]]
  { s' with
    ans := (s.ans ++ [(s'.h, a)]).filter fun x => s'.h / T.P.E ≤ ep T.P x.1 + 1
    sp := sp, fs := push (H .spn) a n (if turn then List.replicate (T.lg + 2) 0 else s.fs), n := n + 1
    pool := s.pool - (b.map fun Y => Y.eff.vb + (Y.fee : Int)).sum }
end PrunedLedger.M

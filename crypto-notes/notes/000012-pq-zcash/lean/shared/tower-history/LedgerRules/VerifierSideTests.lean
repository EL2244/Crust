import LedgerRules.HiddenChildArithmetic
import TowerProofs.ChildCommitShapes
/-! Boolean tests of the verifier's schedule of rounds. The theorems take their truth as a hypothesis; compiled code evaluates them outside the kernel. -/
namespace CompiledCircuits.HiddenChild
variable (t : MaskedVerifierText.Text)
def pl (s : MaskedVerifierText.Sp) : Bool := s.cm = 0 && s.ix.isEmpty
/-- the schedule of the front -/
def okS : Bool := let r := rounds t.sp []; let w := fun a n k => (sl r a n).all (k ≤ ·.1.length)
  (t.sp.take 6).all (fun s => !s.hi && pl s) && (sl t.sp 6 1).all (fun s => s.hi && pl s && s.b = t.mb) && (t.sp.drop 7).all (fun s => s.b ≠ t.mb && (s.hi || pl s)) && decide (7 ≤ t.sp.length ∧ 344 ≤ r.length ∧ t.mc = 247 ∧ t.mi = 6) &&
  (sl r 1 1).all (fun x => x.2.cm ≠ 0 && x.2.ix.isEmpty) && (sl r 2 342).all (pl ·.2) && w 2 26 6 && w 28 1 6 && w 329 15 6 && (List.range 12).all fun k => w (29 + 25 * k) 16 6 && w (29 + 25 * k + 16) 7 9 && w (29 + 25 * k + 23) 1 18 && w (29 + 25 * k + 24) 1 15
def pc : List Nat := (t.sp.take 7).flatMap fun s => List.range' (256 * s.b + 168) 8
namespace ChildOpening
open TowerProofs MaskedVerifierText
variable (S : Sh) (t : Text)
abbrev Ro := List Nat × MaskedVerifierText.Sp
def okR (g : Nat) (r : List Ro) : Bool := r.all fun r => r.2.cm = 0 && r.2.ix.isEmpty && r.2.g = g
def qx (x : MaskedVerifierText.Sp) : List (Qr × Nat × Nat × Nat) := x.ix.zipIdx.flatMap fun y => y.1.qs.zipIdx.map fun q => (q.1, y.2, q.2, y.1.qs.length)
def okQ (u : HiddenFolds.Sh) (l : Nat) (x : MaskedVerifierText.Sp) : Bool := decide (x.cm = 0 ∧ x.l = l ∧ x.g = u.g ∧ t.dp l = u.d ∧ S.lv[l]!.2.2.1 = u.d ∧ t.nw l = S.w l ∧ S.m l = u.m ∧ 0 < u.m ∧ t.jm ≤ u.d ∧ u.d ≤ 32 ∧ 4 ≤ u.t ∧ u.t * 2 ^ u.d ≤ 2 ^ 32 ∧ (qx x).length = u.t) &&
  (qx x).zipIdx.all fun (q, j) => q.1.j = j ∧ q.2.1 = j / (64 / u.d) ∧ q.2.2.1 = j % (64 / u.d) ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 * u.d ≤ 64 ∧ q.2.1 < 8 * x.sq.length ∧ q.2.1 < 64 ∧ ht q.1.gs = u.d ∧ q.1.os.length = t.jm ∧ S.w l ≤ q.1.cols.length
def okL : List HiddenFolds.Sh → HiddenFolds.Sh → Nat → List Ro → Bool
  | v :: h, u, l, a :: b :: r => decide (a.2.cm ≠ 0 ∧ v.R ≤ r.length ∧ u.m = v.m + v.R ∧ S.nr (l + 1) = v.nr ∧ S.w (l + 1) = 3 * v.nr ∧ 0 < v.nr ∧ v.nr ≤ 2 ^ v.R ∧ l + 1 < S.lv.length) && a.2.ix.isEmpty && okQ S t u l b.2 && okR v.wf (r.take v.R) && okL h v (l + 1) (r.drop v.R)
  | [], u, l, b :: r => decide (r.length = u.m ∧ S.lv.length = l + 1 ∧ S.k l = u.k ∧ u.k ≤ 2 ^ u.m) && okQ S t u l b.2 && okR 0 r
  | _, _, _, _ => false
/-- the shape of the rounds of the opening -/
def okO (h : List HiddenFolds.Sh) (u : HiddenFolds.Sh) (r : List Ro) : Bool := decide (u.R = 5 + lgc S.J ∧ u.m = S.LR + 5 ∧ u.R < r.length ∧ 0 < S.nr 0 ∧ S.nr 0 ≤ 2 ^ (u.R - 1) ∧ S.lv.tail.map (·.1) = h.map (·.R)) && (okR u.wr (r.take 1) && okR u.wf (r.tail.take u.R)) && okL S t h u 0 (r.drop (u.R + 1))
/-- HQ, given the test okH -/
def okH (chid : List Nat) (t : Text) : Bool := t.jm = 6 && okO (pinned chid) t [HiddenFolds.s1, HiddenFolds.s2] HiddenFolds.s0 ((rounds t.sp []).drop 344)
end ChildOpening
def okAll (chid : List Nat) : Bool := okS (text (pinned chid)) && ChildOpening.okH chid (text (pinned chid))
end CompiledCircuits.HiddenChild

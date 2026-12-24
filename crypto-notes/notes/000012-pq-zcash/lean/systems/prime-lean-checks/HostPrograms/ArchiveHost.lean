import HostPrograms.HistoryHostCommon
/-! Host code for the history whose positions are rebuilt from the archive and the anchors seen. -/
namespace PrimeDesign.FileHist
variable (c : Cfg)
/-- The last and the first anchor seen of epoch e. -/
def tip (r : List (Nat × W)) (e : Nat) : W := (r.lookup e).getD 0
def ent (r : List (Nat × W)) (e : Nat) : W := (r.reverse.lookup e).getD 0
/-- Stamps with the anchors before and after. -/
abbrev Mark := W × BuilderHist.Stp × W
def sts (e : Nat) : W → List BuilderHist.Stp → Pg (List Mark)
  | _, [] => pure []
  | a, x :: l => do let a' ← h .st [a, num e, x.1]; pure ((a, x, a') :: (← sts e a' l))
/-- Marks and positions of epoch e; blocks and anchors newest first. -/
def scan (e : Nat) (lo : W) : List (List BuilderHist.Stp) → List (Nat × W) → Pg (List Mark × List W)
  | [], _ => pure ([], [lo])
  | b :: B, r => do
    let r := if c.ep B.length < c.ep (B.length + 1) then r.tail else r
    let y ← scan e lo B r.tail
    if c.ep B.length = e ∧ b ≠ [] then do let M ← sts e (r.tail.headD (0, 0)).2 b; pure (y.1 ++ M, y.2 ++ M.map (·.2.2) ++ [(r.headD (0, 0)).2]) else pure y
variable (B : List (List BuilderHist.Stp)) (r : List (Nat × W))
def liftW (e : Nat) (a : W) : Pg Wt := do
  let Q := (← scan c e (ent r e) B.reverse r).2.dropLast; pure (.lift ⟨Q.idxOf a, ← SparseTrees.ssib .ys (Q.idxOf a) c.dj Q⟩)
def bornW (cm : W) (e : Nat) : Pg Wt := do
  let m ← get ((← scan c e (ent r e) B.reverse r).1.find? (cm ∈ ·.2.1.2)); let l := fill c m.2.1.2
  pure (.born m.1 (← BuilderHist.pth c cm (lg (l.length / c.ch)) l 0 []))
def gapW (l : List W) (P : W × W → Bool) (e : Nat) : Pg Wt := do
  let g ← get ((SparseTrees.gaps l).zipIdx.find? (P ·.1))
  let ls ← (SparseTrees.gaps l).mapM fun g => h .yl [g.1, g.2]
  pure (.gap e (tip r e) (ent r e) g.1.1 g.1.2 ⟨g.2, ← SparseTrees.ssib .yf g.2 (lg ((sorted l).length + 1)) ls⟩)
end FileHist
open FileHist in
def hostFile (c : Cfg) : HHost (histFile c) where
  now s := (List.headD s.seen (0, 0)).1
  tip s := tip s.seen
  lift B s e a b := if a = tip s.seen e then b else node c (fun _ _ => do pure (.lift (← liftW c B s.seen e a))) b .nil
  born B s := bornW c B s.seen
  absent B s _ x e := ⟨.nil, fun _ => gapW s.seen ((BuilderHist.eps c B e).flatMap (·.2)) (fun g => g.1 < swap x ∧ swap x < g.2) e⟩
  member B s _ x e := ⟨.nil, fun _ => gapW s.seen ((BuilderHist.eps c B e).flatMap (·.2)) (fun g => swap x = g.1) e⟩
end PrimeDesign

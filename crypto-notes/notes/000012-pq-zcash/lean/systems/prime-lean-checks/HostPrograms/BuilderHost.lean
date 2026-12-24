import HostPrograms.HistoryHostCommon
import LedgerSpec.BuilderHistory
/-! Host code for the history with stretches one stamp long: each stamp routed along the bits of the tested word, merged in balanced order, stored. -/
namespace PrimeDesign.BuilderHist
variable (c : Cfg)
abbrev Bd (c : Cfg) := Bld (histBuilder c)
def prev (s : St) (e : Nat) : W := if e = 0 then 0 else tip s (e - 1)
def marks (e : Nat) : W → List Stp → Pg (List (W × Stp))
  | _, [] => pure []
  | a, x :: l => do let a' ← h .st [a, num e, x.1]; pure ((a, x) :: (← marks e a' l))
def hn (w : Pg Wt) (l r : Bd c) : Bd c := node c (fun _ _ => do pure (.hist (← w))) l r
def ups (e : Nat) (b : Bd c) (M : List (W × Stp)) : Bd c :=
  M.foldl (fun b m => node c (fun _ _ => pure (.lift (.lift none))) b (hn c (pure (.stretchStart m.1 e m.2.1)) .nil .nil)) b
def scan (B : List (List Stp)) (s : St) (e : Nat) : Pg (W × List (W × Stp)) := do
  let a ← h .ep [prev s e, num e]; pure (a, ← marks e a (eps c B e))
variable (R x : W)
def side (d b : Nat) (l : List W) : List W := l.filter fun u => spell (c.cls R u) d 1 = b
def keep (l : List W) : Nat → List W | 0 => l | d + 1 => side c R d ((c.cls R x).getLsbD d).toNat (keep l d)
def route (b : Bd c) (l : List W) : Nat → Bd c
  | 0 => b
  | d + 1 => let k := keep c R x l d; let l0 := side c R d 0 k; let l1 := side c R d 1 k
    hn c (pure (.choose ((c.cls R x).getLsbD d))) (hn c (do
      pure (.halve 0 (.list .tg (fill c k)) (← nm c .tg l0) (← nm c .tg l1) (fill c l0) (fill c l1))) (route b l d) .nil) .nil
def bal {α β : Type} (one : List α → β) (two : β → β → β) : Nat → List α → β
  | 0, l => one l
  | d + 1, l => if l.length ≤ 2 ^ d then bal one two d l else two (bal one two d (l.take (2 ^ d))) (bal one two d (l.drop (2 ^ d)))
def net (e : Nat) (a : W) : Nat → List (W × Stp) → Bd c := bal (fun M => route c R x
  (hn c (pure (match M with | [] => .emptyRoute a e R | m :: _ => .stampRoute m.1 e m.2.1 R)) .nil .nil) (wds M) 32) (hn c (pure .routedJoin))
def opn : Nat → List (W × Stp) → Op := bal (fun M => .list .tg (fill c (keep c R x (wds M) 32))) .join
def cellOf (l : List W) (j : Nat) : List W :=
  let k := l.filter fun u => spell (c.cls R u) 32 c.cb = j; k ++ .replicate (c.ch * 2 ^ c.cd - k.length) 0
def cellsOf (l : List W) : List (List W) := (List.range (2 ^ c.cb)).map (cellOf c R l)
def crowd (B : List (List Stp)) (e : Nat) : List W := keep c R x ((eps c B e).flatMap (·.2)) 32
def bank (B : List (List Stp)) (s : St) (e : Nat) : Bd c := do
  let y ← scan c B s e; let cs := cellsOf c R (crowd c R x B e)
  hn c (do pure (.store 0 (prev s e) (opn c R x c.dj y.2) (← (Op.cells cs).name c) cs)) (net c R x e y.1 c.dj y.2) .nil
def ups' (l : List W) : Pg (List W) := sibs .bn (fun l => chunks c c.cd l.flatten) 1 (spell (c.cls R x) 32 c.cb) c.cb (cellsOf c R l)
end BuilderHist
open BuilderHist in
def hostBuilder (c : Cfg) : HHost (histBuilder c) where
  now s := (List.headD s.2 (0, 0)).1
  tip := tip
  lift B s e a b := do ups c e b ((← scan c B s e).2.dropWhile (·.1 ≠ a))
  born B s cm e := do
    let m ← get ((← scan c B s e).2.find? (cm ∈ ·.2.2)); let l := fill c m.2.2
    pure (.born m.1 (← pth c cm (lg (l.length / c.ch)) l 0 []))
  absent B s R x e := ⟨bank c R x B s e, fun _ => do
    let l := crowd c R x B e; pure (.cell (cellOf c R l (spell (c.cls R x) 32 c.cb)) (← ups' c R x l))⟩
  member B s R x e := ⟨bank c R x B s e, fun _ => do
    let l := crowd c R x B e; let j := spell (c.cls R x) 32 c.cb; pure (.mem (← pth c x c.cd (cellOf c R l j) j (← ups' c R x l)))⟩
end PrimeDesign

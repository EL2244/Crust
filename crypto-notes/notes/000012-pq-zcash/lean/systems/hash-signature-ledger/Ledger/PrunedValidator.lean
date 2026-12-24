import PrunedLedger.BaseDesign
/-! The pruned validator -/
namespace PrunedLedger
variable (P : Params) (H : Hash Nat)
section frontier
variable (h : List Nat → Nat)
/-- one word a level, top first: the root of a full left half, or 0 -/
def front : Nat → List Nat → List Nat
  | 0, _ => []
  | d + 1, l => if l.length < 2 ^ d then 0 :: front d l
      else tree h d (l.take (2 ^ d)) :: front d (l.drop (2 ^ d))
/-- the root from the frontier of n members -/
def froot : Nat → List Nat → Nat
  | _, [] => 0
  | n, a :: fr => if n = 0 then 0 else if n < 2 ^ fr.length then h [froot n fr, 0]
      else h [a, froot (n - 2 ^ fr.length) fr]
/-- the root after a member x that fills the tree -/
def close (x : Nat) : List Nat → Nat | [] => x | a :: fr => h [a, close x fr]
def push (x : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | n, a :: fr => if n + 1 < 2 ^ fr.length then 0 :: push x n fr
      else if n + 1 = 2 ^ fr.length then close h x fr :: List.replicate fr.length 0
      else a :: push x (n - 2 ^ fr.length) fr
end frontier
/-- before block h of epoch y: F_{y-1}, F_y, pairs (ℓ, an_ℓ) with ep ℓ ≥ y-1, two frontiers -/
structure St where (h : Nat) (F0 F1 : List Nat) (ans : List (Nat × Nat)) (fr fh : List Nat)
  deriving DecidableEq
def summary (ch : Chain) : St :=
  let y := ch.length / P.E
  ⟨ch.length, if y = 0 then [] else F P ch (y - 1), F P ch y,
    ((List.range (ch.length + 1)).filter fun ℓ => y ≤ ep P ℓ + 1).map fun ℓ => (ℓ, anchor P H (ch.take ℓ)),
    front (H .nd) P.d' ((ch.map leaves).map (tree (H .nd) P.d)),
    front (H .hn) P.d' ((files P H ch (ep P ch.length)).map (tree (H .hn) P.d))⟩
def blockActs (y : Nat) (b : List Form) : List Shown := b.flatMap fun Y => Y.pairs.map fun p => ⟨y, Y.e, p⟩
/-- N4 action by action on two sets -/
def run4 (y : Nat) (F0 : List Nat) : List Nat → List Shown → Bool
  | _, [] => true
  | F1, a :: as =>
    let set := fun f => if f = y then F1 else if f + 1 = y then F0 else []
    a.tg.1 ∉ set a.e && a.tg.2 ∉ set (a.e + 1) && run4 y F0 (F1 ++ [a.filed.2]) as
abbrev check (pv : Inst → Prop) (ps : Nat × Nat × Nat → Prop) (s : St) (b : List Form) : Prop :=
  s.h + 1 < 2 ^ P.d' ∧ (leaves b).length ≤ P.ν ∧
  (∀ Y ∈ b, N1 P Y ∧ N2 P s.h Y ∧ N3 Y ∧ ∃ a ∈ s.ans, a.1 = Y.ℓ ∧ N5 P H pv ps a.2 Y) ∧
  run4 (s.h / P.E) s.F0 s.F1 (blockActs (s.h / P.E) b)
def step (s : St) (b : List Form) : St :=
  let F1 := s.F1 ++ (blockActs (s.h / P.E) b).map (·.filed.2)
  let e := ep P (s.h + 1)
  let fr := push (H .nd) (tree (H .nd) P.d (leaves b)) s.h s.fr
  let fh := if e = ep P s.h then s.fh else push (H .hn) (tree (H .hn) P.d (file H s.F0)) (ep P s.h) s.fh
  let an := H .an [e, froot (H .nd) (s.h + 1) fr, froot (H .hn) e fh]
  let turn := (s.h + 1) / P.E ≠ s.h / P.E
  ⟨s.h + 1, if turn then F1 else s.F0, if turn then [] else F1,
    (s.ans ++ [(s.h + 1, an)]).filter fun a => (s.h + 1) / P.E ≤ ep P a.1 + 1, fr, fh⟩
end PrunedLedger

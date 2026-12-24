import Vrf.Vole.Statement.Protocol
/-! # Seed trees

The slim proof grows one correlated tree for each group (proofs.md, section 6). The proof of section 1 grows one tree, as FAEST does. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget
variable {Z Salt : Type} {V : Z → Type}

/-- The slim form: a leaf is the head of its own string, and labels are cut to the head. -/
@[reducible] def Gadget.lean (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
    [Inhabited Com] (dm ln : ℕ) : Shape :=
  { G with Head, Tail, Pad, Com, dm, ln, Seed := Bits Head, Label := Head, head := id, cut := .funLeft F2 F2 .inl }
/-- The form of section 1: every bit is corrected, and labels are whole strings. -/
@[reducible] def Gadget.whole (G : Gadget) (Tail Pad Seed Com : Type) [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
    [Inhabited Seed] [Inhabited Com] (dm ln : ℕ) : Shape :=
  { G with Head := Empty, Tail, Pad, Seed, Com, dm, ln, Label := Tail, head := fun _ => 0, cut := .funLeft F2 F2 .inr }

/-! ## Correlated trees -/
section LeanForm
variable {H : Type} (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H))
/-- A node s has the children T(s) and T(s) + s. The node `skip` is not expanded. -/
def split (n : ℕ) (skip : Option (Idx n)) (x : Idx n → Bits H) : Prog Z V (Idx (n + 1) → Bits H) := do
  let a ← all fun p => if some p = skip then pure 0 else T n p (x p)
  pure fun j => a (Fin.init j) + j (Fin.last _) • x (Fin.init j)
/-- The nodes after n + 1 turns. The top two are a and a + δ. -/
def growTree (a δ : Bits H) : (n : ℕ) → Prog Z V (Idx n → Bits H)
  | 0 => pure fun j => a + j 0 • δ
  | n + 1 => growTree a δ n >>= split T n none
/-- The siblings of the path to a node, from the top down, and that node. -/
def revealTree (a δ : Bits H) : (n : ℕ) → Idx n → Prog Z V ((Fin (n + 1) → Bits H) × Bits H)
  | 0, j => pure (fun _ => a + (j 0 + 1) • δ, a + j 0 • δ)
  | n + 1, j => do
    let (sib, s) ← revealTree a δ n (Fin.init j)
    let l ← T n (Fin.init j) s
    pure (Fin.snoc sib (l + (j (Fin.last _) + 1) • s), l + j (Fin.last _) • s)
/-- All nodes of a level but the hidden one, from the siblings. -/
def regrowTree : (n : ℕ) → (hid : Idx n) → (Fin (n + 1) → Bits H) → Prog Z V (Idx n → Bits H)
  | 0, hid, sib => pure fun j => if j = hid then 0 else sib 0
  | n + 1, hid, sib => do
    let y ← regrowTree n (Fin.init hid) (Fin.init sib) >>= split T n (some (Fin.init hid))
    pure fun j => if j = hid then 0 else if Fin.init j = Fin.init hid then sib (Fin.last _) else y j
end LeanForm
variable (G : Gadget) {Head Tail Pad Seed Com : Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] {dm ln : ℕ}
/-- One correlated tree for each group. An opening has b seeds. -/
def leanTrees (T : Salt → Fin G.τ → (n : ℕ) → Idx n → Bits Head → Prog Z V (Bits Head)) :
    Trees (G.lean Head Tail Pad Com dm ln) V Salt where
  Tops := Fin G.τ → Bits Head
  Open := G.Pos → Bits Head
  grow σ a δ := allD fun i => growTree (T σ i) (a i) δ (G.n i)
  reveal σ a δ c := (fun o => some fun p => (o p.1).1 p.2) <$> allD fun i => revealTree (T σ i) (a i) δ (G.n i) (part c i)
  regrow σ c o := some <$> allD fun i => regrowTree (T σ i) (G.n i) (part c i) fun t => o ⟨i, t⟩

/-! ## One tree for all groups -/
/-- A binary tree whose inner nodes have addresses in P and whose leaves have names in ι. -/
inductive Tr (P ι : Type) | leaf (x : ι) | node (p : P) (l r : Tr P ι)
namespace Tr
variable {P ι : Type}
def leaves : Tr P ι → List ι | leaf x => [x] | node _ l r => l.leaves ++ r.leaves
def nodes : Tr P ι → List P | leaf _ => [] | node p l r => p :: l.nodes ++ r.nodes
/-- In the two halves of a tree, each name stands at one leaf, and no address is used twice. -/
def Formed (t : Tr P ι × Tr P ι) : Prop :=
  (t.1.leaves ++ t.2.leaves).Nodup ∧ (∀ x, x ∈ t.1.leaves ++ t.2.leaves) ∧ (t.1.nodes ++ t.2.nodes).Nodup
variable (X : P → Seed → Prog Z V (Seed × Seed))
def grow : Tr P ι → Seed → Prog Z V (List (ι × Seed))
  | leaf x, s => pure [(x, s)]
  | node p l r, s => do let y ← X p s; pure ((← l.grow y.1) ++ (← r.grow y.2))
/-- The seeds of the largest subtrees with no hidden leaf, from left to right. -/
def reveal (hid : ι → Prop) : Tr P ι → Seed → Prog Z V (List Seed)
  | leaf x, s => pure (if hid x then [] else [s])
  | node p l r, s => if ∀ x ∈ (node p l r).leaves, ¬ hid x then pure [s] else do
    let y ← X p s; pure ((← l.reveal hid y.1) ++ (← r.reveal hid y.2))
/-- Reads seeds from the list, and returns the leaves with what is left of the list. -/
def regrow (hid : ι → Prop) : Tr P ι → List Seed → Prog Z V (Option (List (ι × Seed) × List Seed))
  | leaf x, o => pure (if hid x then some ([], o) else o.head?.map fun s => ([(x, s)], o.tail))
  | node p l r, o => if ∀ x ∈ (node p l r).leaves, ¬ hid x then
      o.head?.elim (pure none) fun s => (fun y => some (y, o.tail)) <$> (node p l r).grow X s else do
    let some (a, o) ← l.regrow hid o | pure none
    let some (b, o) ← r.regrow hid o | pure none
    pure (some (a ++ b, o))
end Tr
/-- The number of seeds in an opening. -/
def Tr.count {P ι : Type} (hid : ι → Prop) : Tr P ι → ℕ
  | .leaf x => if hid x then 0 else 1
  | .node p l r => if ∀ x ∈ (Tr.node p l r).leaves, ¬ hid x then 1 else l.count hid + r.count hid
/-- One tree, grown from the two children of its root. An opening has at most `cap` seeds. -/
def wholeTree {P : Type} (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ)
    (X : Salt → P → Seed → Prog Z V (Seed × Seed)) : Trees (G.whole Tail Pad Seed Com dm ln) V Salt :=
  let read (l : List ((Σ i, Idx (G.n i)) × Seed)) : G.Leaves Seed := fun i j => (l.lookup ⟨i, j⟩).getD default
  let hid (c : G.Chal) (x : Σ i, Idx (G.n i)) : Prop := x.2 = part c x.1
  { Tops := Seed × Seed
    Open := List Seed
    grow σ a _ := do pure (read ((← t.1.grow (X σ) a.1) ++ (← t.2.grow (X σ) a.2)))
    reveal σ a _ c := if cap < t.1.count (hid c) + t.2.count (hid c) then pure none else do
      pure (some ((← t.1.reveal (X σ) (hid c) a.1) ++ (← t.2.reveal (X σ) (hid c) a.2)))
    regrow σ c o := if cap < o.length then pure none else do
      let some (a, o) ← t.1.regrow (X σ) (hid c) o | pure none
      let some (b, o) ← t.2.regrow (X σ) (hid c) o | pure none
      pure (if o = [] then some (read (a ++ b)) else none) }
end Vrf.Vole

import Vrf.Hash.Secrecy.Statement.Forward
import Vrf.Hash.Graph.Statement.Game
/-! # The chain tree and the Merkle table as hash graphs, and the layouts of slots on chains -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset
variable {X Msg ι : Type}

/-- link c j is x(c, j), fork l i is the tree's node at level l + 1 and index i, and sub l k is a seed at depth l + 1. -/
inductive Site | seed | salt | link (c j : ℕ) | fork (l i : ℕ) | sub (l k : ℕ)
/-- The seed at depth l with the number k in a tree of seeds. The root has the number 1, and k has the parent k / 2. -/
@[simp] def seedAt : (l k : ℕ) → Site | 0, _ => .seed | l + 1, k => .sub l k
/-- The tree's node at level l and index i. Level 0 holds the heads. -/
def level : (l i : ℕ) → Site | 0, i => .link i 0 | l + 1, i => .fork l i
/-- A 16-byte node, held in 32 bytes. -/
def pad (x : Half) : Node := Fin.append x (0 : Half)

/-- Chains of length L under a tree. With salted, a head also reads the salt. The top of chain c comes from the seed 2^d + c
at depth d, which is the one seed if d = 0. -/
def dag (L : ℕ) (salted : Bool) (point : Site → List Node → X) (read : Site → Node → Node) (d := 0) :
    Dag Site Node fun _ : X => Node where
  hashed v := v ≠ .seed
  inputs
    | .seed => [] | .salt => [.seed] | .fork l i => [level l (2 * i), level l (2 * i + 1)]
    | .link c j => if j < L then .link c (j + 1) :: if salted ∧ j = 0 then [.salt] else [] else [seedAt d (2 ^ d + c)]
    | .sub l k => [seedAt l (k / 2)]
  point := point
  read v _ := read v
  rank | .seed => 0 | .salt => 1 | .link _ j => d + 1 + (L - j) | .fork l _ => d + L + 2 + l | .sub l _ => l + 1
  below := by
    cases d <;> rintro (_ | _ | ⟨c, j⟩ | ⟨_ | l, i⟩ | ⟨_ | l, k⟩) u hu <;> simp only [level, seedAt] at hu <;> (try split_ifs at hu) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> (try rcases hu with rfl | rfl) <;> simp <;> omega
/-- P trees of height h over P·2^h chains. The key is the P roots and the nodes of extra. Slot (c, j) is position
(c, j + 1). -/
def forest (D : Dag Site Node fun _ : X => Node) (extra : Finset Site) (P h L : ℕ) :
    HashGraph Site Node (Fin (P * 2 ^ h) × Fin L) fun _ : X => Node where
  toDag := D
  pub := (range P).image (level h) ∪ extra
  proof p := insert (.link p.1 (p.2 + 1)) ((range h).image fun l => level l ((p.1 / 2 ^ l) ^^^ 1))
  redo p := (range (p.2 + 1)).image (.link p.1) ∪ (range h).image fun l => .fork l (p.1 / 2 ^ (l + 1))
  reads p := {.link p.1 (p.2 + 1)}
/-- Chain trees, with the hash inputs of ChainTree, and those of Secrecy.Forward in a seed tree of depth d. -/
def chains (e : Point Node Node Msg ↪ X) (P h L : ℕ) (d := 0) :=
  forest (dag L false (fun v l => e (match v with
    | .link c j => if j < L then .step (l.getD 0 0) else .secret (l.getD 0 0) (ix c)
    | .fork .. => .parent (l.getD 0 0) (l.getD 1 0) | .sub _ k => .secret (l.getD 0 0) (ix (k % 2))
    | _ => .salt (l.getD 0 0))) (fun _ => id) d) ∅ P h L
/-- Merkle tables, with the hash inputs of Table. The salt and the secrets are 16-byte nodes. -/
def tables (e : Point Table.Key Half Msg ↪ X) (P h : ℕ) :=
  forest (dag 1 true (fun v l => e (match v with
    | .link c j => if j = 0 then .leaf (cut 16 (l.getD 1 0)) (ix c) (cut 16 (l.getD 0 0)) else .secret (l.getD 0 0) (ix c)
    | .fork .. => .parent (l.getD 0 0) (l.getD 1 0) | _ => .salt (l.getD 0 0)))
    fun v y => if v = .salt ∨ ∃ c, v = .link c 1 then pad (cut 16 y) else y) {.salt} P h 1
/-- An opening may expose its own position and the earlier ones of its chain. -/
def chained {C L : ℕ} (a b : Fin C × Fin L) : Prop := a.1 = b.1 ∧ a.2 ≤ b.2
/-- The state at slot t of the layout with L consecutive slots on each chain: the tops of the chains not yet erased, and the
tree's nodes below the key. The seed is erased. -/
def erased (P h L t : ℕ) : Finset Site :=
  ((range (P * 2 ^ h)).filter (t / L ≤ ·)).image (.link · L) ∪ (range h ×ˢ range (P * 2 ^ h)).image fun x => level x.1 x.2
/-- What the owner of Secrecy.Forward holds after n ticks: its seeds that are not erased, and all paths. -/
def kept (s : ChainTree.Shape) (n : ℕ) : Finset Site :=
  ((Secrecy.Forward.depths s n).map fun l => seedAt l (Secrecy.Forward.first s n l)).toFinset ∪
    (range s.h ×ˢ range (2 ^ s.h)).image fun x => level x.1 ((x.2 / 2 ^ x.1) ^^^ 1)

/-- A root and a proof (x, path) for position (c, j + 1), read as values of nodes. -/
def rootView (h : ℕ) (r : Node) : View Site Node := fun v => if v = level h 0 then some r else none
def pathView (c j : ℕ) (x : Node) (path : List Node) : View Site Node := fun v =>
  ((.link c (j + 1), x) :: path.mapIdx fun l y => (level l ((c / 2 ^ l) ^^^ 1), y)).lookup v
def tableView (h : ℕ) (k : Table.Key) : View Site Node := fun v => if v = .salt then some (pad k.salt) else rootView h k.root v
/-- A slot of one tree as a position. -/
def pos {h L : ℕ} (p : Fin (1 * 2 ^ h) × Fin L) : Fin (2 ^ h) × Fin L := (p.1.cast (one_mul _), p.2)

/-- All that follows from the nodes in A by hashing along the graph, with no bound on the work. -/
inductive Dag.Known {V Val Q : Type} {R : Q → Type} (D : Dag V Val R) (A : Set V) : V → Prop
  | held {v} : v ∈ A → Known D A v
  | hash {v} : D.hashed v → (∀ u ∈ D.inputs v, Known D A u) → Known D A v

/-! ## Orders and layouts -/
/-- No set of more than W slots has none that may expose another. -/
def WidthLe (may : ι → ι → Prop) (W : ℕ) : Prop := ∀ A : Finset ι, IsAntichain may (A : Set ι) → A.card ≤ W
/-- The width is W. -/
def Width (may : ι → ι → Prop) (W : ℕ) : Prop := WidthLe may W ∧ ∃ A : Finset ι, IsAntichain may (A : Set ι) ∧ A.card = W
/-- f gives each slot its own position on one of C chains of length L, and an opening exposes only what may allows. -/
def Lays (may : ι → ι → Prop) {C L : ℕ} (f : ι → Fin C × Fin L) : Prop :=
  Function.Injective f ∧ ∀ a b, chained (f a) (f b) → may a b
/-- Any order within w consecutive slots. -/
def window {N : ℕ} (w : ℕ) (i j : Fin N) : Prop := i = j ∨ i.1 + w ≤ j.1
/-- In order within each run of w slots, and in any order across runs. -/
def runs {N : ℕ} (w : ℕ) (i j : Fin N) : Prop := i.1 / w = j.1 / w ∧ i ≤ j
/-- The game of the order may on a chain tree laid out by f. A proof at a position without a slot opens everything. -/
abbrev laid (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (may : ι → ι → Prop) (f : ι → s.Pos) :
    (ChainTree.scheme e s).Users := { n, shows := fun x y => ∀ a b, f a = y.1 → f b = x.1 → may a b, corrupt := false }
end Vrf.Hash.Graph

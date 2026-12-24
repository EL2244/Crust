import Deniable.Copath
import Deniable.Counter
import Deniable.Primitives

/-!
# The tree of pads (Section 5.4)

The pads are the leaves of a pseudorandom tree of depth `n²`, and the position of a leaf is cut into `n` blocks of `n` bits.
Two facts are proved. Everything to the right of a leaf can be computed from its right co-path (`nextBlock_eq`). And Bob's
program for the pads looks like one forged from the position, the right co-path and a uniform pad (`program_alike_forged`).
-/

noncomputable section
namespace Deniable
open Complexity Cryptography Filter Shared

abbrev Block (n : ℕ) : Type := Str n
abbrev Leaf (n : ℕ) : Type := Fin n → Block n
abbrev Copath (n : ℕ) : Type := Fin (n * n) → Seed n

/-- A node of the tree, with its seed and its right co-path. -/
abbrev Node (n : ℕ) : Type := {p : List (Block n) // p.length ≤ n} × Seed n × Copath n

variable {n : ℕ}

/-- The bits of a sequence of blocks. -/
def path (p : List (Block n)) : List F2 := p.flatMap fun t => List.ofFn t

@[simp] theorem path_nil : path ([] : List (Block n)) = [] := rfl
@[simp] theorem path_cons (t : Block n) (p : List (Block n)) : path (t :: p) = List.ofFn t ++ path p := rfl
@[simp] theorem path_append (p q : List (Block n)) : path (p ++ q) = path p ++ path q := List.flatMap_append

theorem length_path (p : List (Block n)) : (path p).length = p.length * n := by simp [path]

/-- A node has at most `n` blocks. -/
def cut (p : List (Block n)) : {p : List (Block n) // p.length ≤ n} := ⟨p.take n, p.length_take_le n⟩

/-- The root of the tree whose key is `k`. -/
def root (k : Seed n) : Node n := (cut [], k, 0)

instance : Nonempty (Node n) := ⟨root 0⟩

/-- The node `p` of a tree whose seeds are given by `seed`. -/
def nodeOf (seed : List F2 → Seed n) (p : List (Block n)) : Node n :=
  (cut p, seed (path p), merge (path p) 0 (siblings seed (path p)))

/-- The generators `G` and `G_ℓ`. -/
structure Generators (ℓ : Length) where
  G : Generator Tag
  stretch : Generator fun n => Str (ℓ n)

namespace Generators
variable {ℓ : Length} (T : Generators ℓ)

/-- The seed `k_p`. -/
def seed (k : Seed n) (p : List F2) : Seed n := ggm (fun s => T.G s) k p

/-- The constrained key `V_k(p)`. -/
def node (k : Seed n) (p : List (Block n)) : Node n := nodeOf (T.seed k) p

/-- The right co-path `R_k(x)`. -/
def right (k : Seed n) (x : Leaf n) : Copath n := (T.node k (List.ofFn x)).2.2

/-- The pad `F_k(x)`. -/
def pad (k : Seed n) (x : Leaf n) : Str (ℓ n) := T.stretch (T.seed k (path (List.ofFn x)))

/-- `Extend` walks down one block from a node. -/
def extend : Node n → Block n → Node n
  | (p, s, R), t =>
    let below := nodeOf (fun q => T.seed s (q.drop (path p.1).length)) (p.1 ++ [t])
    (below.1, below.2.1, fun j => if j.val < (path p.1).length then R j else below.2.2 j)

/-- `NextBlock` finds the node that follows the block `i` of `x`, from the right co-path of `x`. -/
def nextBlock (x : Leaf n) (R : Copath n) (i : Fin n) : Node n :=
  nodeOf (derive (fun s => T.G s) (path (List.ofFn x)) R) ((List.ofFn x).take i ++ [addOne (x i)])

/-- The last function `f_n` turns a leaf into its position, its right co-path and its pad. -/
def finish : Node n → Leaf n × Copath n × Str (ℓ n)
  | (p, s, R) => (fun i => p.1.getD i 0, R, T.stretch s)

/-- The programs `P[k]` and `P[x, L, R, y]`. The second has `L` and `R` merged into one table. -/
def lookup : Seed n ⊕ Leaf n × Copath n × Str (ℓ n) → Leaf n → Str (ℓ n)
  | .inl k, x' => T.pad k x'
  | .inr (x, S, y), x' =>
    if path (List.ofFn x') = path (List.ofFn x) then y
    else T.stretch (derive (fun s => T.G s) (path (List.ofFn x)) S (path (List.ofFn x')))

/-- **Lemma 5.5 (i).** -/
theorem extend_node (k : Seed n) {p : List (Block n)} (short : p.length ≤ n) (t : Block n) :
    T.extend (T.node k p) t = T.node k (p ++ [t]) := by
  simp only [extend, node, nodeOf, cut, List.take_of_length_le short, path_append, seed, ← ggm_append, List.drop_left,
    Prod.mk.injEq, true_and]
  funext j
  split_ifs with lt
  · simp [merge, siblings, siblingAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
  · simp [merge, siblings, siblingAt, List.take_append, List.take_of_length_le (not_lt.1 lt), seed]

/-- **Lemma 5.5 (ii).** The next block lies to the right of `x`, and so does all of its right co-path. -/
theorem nextBlock_eq (k : Seed n) (x : Leaf n) {i : Fin n} (ne : x i ≠ 1) :
    T.nextBlock x (T.right k x) i = T.node k ((List.ofFn x).take i ++ [addOne (x i)]) := by
  have known {q} (h : Branches 0 (path (List.ofFn x)) q) :
      derive (fun s => T.G s) (path (List.ofFn x)) (T.right k x) q = T.seed k q :=
    derive_eq (by simp [length_path]) h fun _ left => ite_eq_left left
  have toTheRight : Branches 0 (path (List.ofFn x)) (path ((List.ofFn x).take i ++ [addOne (x i)])) := by
    obtain ⟨front, a, before, after⟩ := exists_carry_bits ne
    have split : List.ofFn x = (List.ofFn x).take i ++ x i :: (List.ofFn x).drop (i + 1) := by
      have := List.take_append_drop i (List.ofFn x)
      rwa [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn, eq_comm] at this
    refine ⟨path ((List.ofFn x).take i) ++ front, ?_, by simp [after]⟩
    conv_rhs => rw [split]
    simp [before]
  refine Prod.ext rfl (Prod.ext (known toTheRight) (funext fun j => ?_))
  exact ite_congr rfl (fun left => known (toTheRight.siblingAt left)) fun _ => rfl

theorem finish_node (k : Seed n) (x : Leaf n) : T.finish (T.node k (List.ofFn x)) = (x, T.right k x, T.pad k x) :=
  Prod.ext (funext fun i => by simp [finish, node, nodeOf, cut]) rfl

/-- The key punctured at `x`, with the pad at `x`, gives all the pads. -/
theorem lookup_punctured (k : Seed n) (x x' : Leaf n) :
    T.lookup (.inl k) x' = T.lookup (.inr (x, siblings (T.seed k) (path (List.ofFn x)), T.pad k x)) x' := by
  simp only [lookup, pad]
  split_ifs with same
  · rw [same]
  · obtain ⟨b, branches⟩ := exists_branches (by simp [length_path]) same
    exact congrArg _ (derive_eq (by simp [length_path]) branches fun _ _ => rfl).symm

/-- The punctured key and the seed at `x` look uniform. -/
theorem punctured_alike_unif (x : ∀ n, Leaf n) :
    (fun n => law fun k : Seed n => ((siblings (T.seed k) (path (List.ofFn (x n))) : Copath n), T.seed k (path (List.ofFn (x n))))) ≋
      fun n => unif (Copath n × Seed n) := by
  obtain ⟨c, hc, circ⟩ := Efficient.polySize (f := fun n (s : Seed n) => T.G s) (by efficient)
  have depth : PolyBounded fun n => n * n := .mul .id .id
  exact .of_indistinguishable <| T.G.secure.indistinguishable.reduce (depth.succ.mul (depth.mul hc)) (depth.succ.mul depth) <|
    .of_forall fun n _ _ h => pseudorandom_siblings (by simp [length_path]) h (circ n)

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem cut_time {p : ∀ a, List (Block (n a))} (hn : PTime e n) (hp : PTime e p) : PTime e fun a => cut (p a) :=
  show PTime e fun a => (p a).take (n a) by ptime

@[ptime] theorem ggm_time {k : ∀ a, Seed (n a)} {p : α → List F2} (hn : PTime e n) (hk : PTime e k) (hp : PTime e p) :
    PTime e fun a => ggm (fun s => T.G s) (k a) (p a) :=
  ptime_ggm (G := fun n (s : Seed n) => T.G s) (by efficient) hn hk hp

@[ptime] theorem extend_time {V : ∀ a, Node (n a)} {t : ∀ a, Block (n a)} (hn : PTime e n) (hV : PTime e V) (ht : PTime e t) :
    PTime e fun a => T.extend (V a) (t a) := by
  simp only [extend, nodeOf, merge, siblings, siblingAt, seed, path, Pi.zero_apply]
  ptime

@[ptime] theorem nextBlock_time {x : ∀ a, Leaf (n a)} {R : ∀ a, Copath (n a)} {i : ∀ a, Fin (n a)} (hn : PTime e n)
    (hx : PTime e x) (hR : PTime e R) (hi : PTime e i) : PTime e fun a => T.nextBlock (x a) (R a) (i a) := by
  unfold nextBlock nodeOf merge siblings siblingAt derive path addOne
  ptime

end Generators

/-! ## Bob's program, real and forged -/

/-- The generators, and an obfuscator for Bob's programs. -/
structure PadTree (ℓ : Length) extends Generators ℓ where
  {size : Length}
  iO : Obfuscator (fun {n} => toGenerators.lookup (n := n)) size

theorem Assumptions.padTree (h : Assumptions) (ℓ : Length) : Nonempty (PadTree ℓ) := by
  have T : Generators ℓ := ⟨(h.generator _).some, (h.generator _).some⟩
  obtain ⟨_, ⟨iO⟩⟩ := h.obfuscator (fun {n} => T.lookup (n := n)) (writable fun _ => 0) (writable fun _ => 0)
  exact ⟨T, iO⟩

/-- A uniform right co-path for the leaf `x`. -/
def randomRight (x : Leaf n) : Law (Copath n) := law fun S => merge (path (List.ofFn x)) 0 S

namespace PadTree
variable {ℓ : Length} (T : PadTree ℓ)

/-- The program that Bob is dealt. -/
def program (k : Seed n) : Law (Str (T.size n)) := T.iO.obfuscate (.inl k)

/-- The program that Bob shows when he lies. It uses `R` to the right of `x`, the pad `y` at `x`, and fresh seeds to the left. -/
def forge (x : Leaf n) (R : Copath n) (y : Str (ℓ n)) : Law (Str (T.size n)) := do
  let L ← unif (Copath n)
  T.iO.obfuscate (.inr (x, merge (path (List.ofFn x)) L R, y))

theorem run_forge {x : Leaf n} {R y D} (mem : D ∈ (T.forge x R y).support) : T.iO.run (D, x) = y :=
  let ⟨_, _, mem⟩ := Law.mem_support_bind.1 mem
  (T.iO.correct mem x).trans (ite_eq_left rfl)

/-- **Lemma 5.4.** -/
theorem program_alike_forged (x : ∀ n, Leaf n) :
    (fun n => do
      let k ← unif (Seed n)
      let D ← T.program k
      pure (D, T.right k (x n), T.pad k (x n))) ≋
    (fun n => do
      let R ← randomRight (x n)
      let y ← unif (Str (ℓ n))
      let D ← T.forge (x n) R y
      pure (D, R, y)) := by
  let game (n) (S : Copath n) (y : Str (ℓ n)) : Law _ := do
    let D ← T.iO.obfuscate (.inr (x n, S, y))
    pure (D, merge (path (List.ofFn (x n))) 0 S, y)
  calc _
    _ ≋ (fun n => do let k ← unif (Seed n); game n (siblings (T.seed k) (path (List.ofFn (x n)))) (T.pad k (x n))) :=
      .fix fun k _ => (T.iO.hides _ _ (.of_forall fun n => T.lookup_punctured (k n) (x n))).replace (by advice [k, x])
    _ ≋ (fun n => do let S ← unif (Copath n); let s ← unif (Seed n); game n S (T.stretch s)) :=
      (T.punctured_alike_unif x).reduce (fun n p => game n p.1 (T.stretch p.2)) (by advice [x])
        (fun _ => rfl) fun n => by rw [unif_prod]; rfl
    _ ≋ (fun n => do let S ← unif (Copath n); let y ← unif (Str (ℓ n)); game n S y) :=
      .fix fun S _ => T.stretch.secure.replace (by advice [S, x])
    _ ≋ _ := .of_eq fun n => by
      rw [law_merge (path (List.ofFn (x n))) (K := Seed n)]
      reorder [game, randomRight, forge, merge_merge]

end PadTree
end Deniable

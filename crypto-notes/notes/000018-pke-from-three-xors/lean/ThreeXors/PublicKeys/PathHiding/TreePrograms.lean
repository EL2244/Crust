import Foundations.Bits.Strings
import Foundations.Prob.Tree
import Foundations.Extra

/-! # Tree programs and their encodings

Definitions 14.8 and 14.9. A tree program (`Program`) reads its input one bit at a time, so its states form a binary
tree. An encoding of the state at the root lets anyone read the output at every leaf. It is path hiding
(`Encoding.Hiding`) if it conceals any change that is confined to the states on one path.

This folder proves Theorem 14.10, which the paper cites from note 000033: a compressing obfuscator gives path-hiding
encodings. `NodeProgramAndEncoding` has the construction and the plan of its proof, and `PathHidingFromObfuscator` has
the result. -/

open scoped Classical

noncomputable section

namespace Pke.Path

variable {St Out R E : Type} {d : ℕ}

/-- The sibling of the node that the path to `z` reaches after `i + 1` steps. It is the word z₀ … z_{i-1} followed by
the complement of z_i. -/
def leave (z : V d) (i : Fin d) : List F2 := (List.ofFn z).take i ++ [z i + 1]

/-- The word `p` branches off the path to `z`: it begins with one of the siblings. -/
def Leaves (p : List F2) (z : V d) : Prop := ∃ i q, p = leave z i ++ q

/-- A sibling branches off the path. -/
theorem leaves_leave (z : V d) (i : Fin d) : Leaves (leave z i) z := ⟨i, [], (List.append_nil _).symm⟩

/-- Every other leaf branches off the path to `z`. -/
theorem leaves_ofFn {z z' : V d} (ne : z' ≠ z) : Leaves (List.ofFn z') z := by
  induction d with
  | zero => exact absurd (Subsingleton.elim _ _) ne
  | succ d ih =>
    by_cases head : z' 0 = z 0
    · obtain ⟨i, q, e⟩ := ih (z := Fin.tail z) (z' := Fin.tail z') fun e => ne (funext (Fin.cases head (congrFun e)))
      refine ⟨i.succ, q, ?_⟩
      rw [List.ofFn_succ, head, leave, List.ofFn_succ]
      exact congrArg (z 0 :: ·) e
    · refine ⟨0, List.ofFn (Fin.tail z'), ?_⟩
      rw [List.ofFn_succ, ← F2.add_one_eq_of_ne head]
      rfl

/-- Definition 14.8, a tree program: `next` gives the states of the two children of a node, and `out` gives the output
at a leaf. -/
structure Program (St Out : Type) : Type where
  next : St → F2 → St
  out : St → Out

namespace Program
variable (P : Program St Out)

/-- The state a[p] at the node `p`, when the root has the state `a`. -/
def node (a : St) (p : List F2) : St := treeLeaf P.next a p

/-- The output val(a, z) at the leaf `z`. -/
def value (a : St) (z : V d) : Out := P.out (P.node a (List.ofFn z))

/-- The co-path: the states at the siblings of the nodes on the path to `z`. -/
def leaving (a : St) (z : V d) : Fin d → St := fun i => P.node a (leave z i)

/-- Two roots agree off the path to `z` if they have the same output at `z` and the same co-path. -/
def AgreeOff (a a' : St) (z : V d) : Prop := P.value a z = P.value a' z ∧ P.leaving a z = P.leaving a' z

theorem node_append (a : St) (p q : List F2) : P.node a (p ++ q) = P.node (P.node a p) q := List.foldl_append ..

variable {P}

/-- A co-path consists of the other child of the root and the co-path below the child on the path. -/
theorem leaving_cons (a : St) (b : F2) (z : V d) :
    P.leaving a (Fin.cons b z : V (d + 1)) = Fin.cons (P.next a (b + 1)) (P.leaving (P.next a b) z) :=
  funext fun i => Fin.cases rfl (fun _ => by simp [leaving, leave, node, treeLeaf]) i

theorem value_cons (a : St) (b : F2) (z : V d) : P.value a (Fin.cons b z : V (d + 1)) = P.value (P.next a b) z := by
  simp [value, node, treeLeaf]

end Program

/-- Definition 14.9, an encoding of a tree program of depth `d`: `enc` encodes the state at the root with coins in `R`,
and `read` computes the output at a leaf from the encoding. -/
structure Encoding (St Out R E : Type) (d : ℕ) : Type where
  enc : St → R → E
  read : E → V d → Out

namespace Encoding
variable [Finite R] [Nonempty R] (B : Encoding St Out R E d) (P : Program St Out)

/-- For all but a fraction `δ` of the coins, every leaf is read correctly. -/
def Correct (δ : ℝ) : Prop := ∀ a, ((unif R).pr fun ρ => ∃ z, B.read (B.enc a ρ) z ≠ P.value a z) ≤ δ

/-- Path hiding: roots that agree off the path to some leaf have indistinguishable encodings. -/
def Hiding [Bits E] (s : ℕ) (ε : ℝ) : Prop := ∀ a a' (z : V d), P.AgreeOff a a' z → law (B.enc a) ≈[s, ε] law (B.enc a')

end Encoding

/-- An encoding together with a simulator, which is given only a leaf, its co-path and the output at the leaf. -/
structure Simulated (St Out R E : Type) (d : ℕ) : Type extends Encoding St Out R E d where
  sim : V d → (Fin d → St) → Out → R → E

/-- For every leaf, the simulation from its co-path and its output is indistinguishable from the encoding. -/
def Simulated.Faithful [Finite R] [Nonempty R] [Bits E] (B : Simulated St Out R E d) (P : Program St Out) (s : ℕ)
    (ε : ℝ) : Prop :=
  ∀ a z, law (B.enc a) ≈[s, ε] law (B.sim z (P.leaving a z) (P.value a z))

end Pke.Path

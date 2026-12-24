import SatTimeSpace.LocalReduction.PathsAsRecords.ProgramTable
/-!
# A path as a derivation in preorder

A path of `t` steps has a derivation with at most 2 t nodes. In preorder, the first premise of a node
is the next node, and the second comes after the derivation of the first.
-/
namespace SatTimeSpace.Records
open scoped BinaryTree

/-- The claim that a program leads from an input to an output, and the size of its derivation. -/
structure Node where
  code : Code
  input : Tree
  output : Tree
  size : ℕ

/-- A node follows from its first and second premise. Those that it does not need are arbitrary. -/
inductive Follows : Node → Node → Node → Prop where
  | nil {c X a b} : kind c = 0 ∨ kind c = 4 → Follows ⟨c, X, .nil, 1⟩ a b
  | id {c X a b} : kind c = 1 → Follows ⟨c, X, X, 1⟩ a b
  | hd {c X a b} : kind c = 2 → Follows ⟨c, X, X.left, 1⟩ a b
  | tl {c X a b} : kind c = 3 → Follows ⟨c, X, X.right, 1⟩ a b
  | cons {c X Y Z m n} : kind c = 5 ∨ kind c = 4 →
      Follows ⟨c, X, Y △ Z, m + n + 1⟩ ⟨left c, X, Y, n⟩ ⟨right c, X, Z, m⟩
  | comp {c X Y Z m n} : kind c = 6 →
      Follows ⟨c, X, Z, m + n + 1⟩ ⟨right c, X, Y, n⟩ ⟨left c, Y, Z, m⟩
  | caseNil {c X Y n b} : kind c = 7 → X.left = .nil → Follows ⟨c, X, Y, n + 1⟩ ⟨left c, X, Y, n⟩ b
  | casePair {c X Y n b} : kind c = 7 → X.left ≠ .nil → Follows ⟨c, X, Y, n + 1⟩ ⟨right c, X, Y, n⟩ b

def padding : Node := ⟨.nil, .nil, .nil, 1⟩

/-- The sequence `D` consists of derivations about parts of the program, which end by position `n`,
and of padding. -/
def InPreorder (IsPart : Code → Prop) (D : ℕ → Node) (n : ℕ) : Prop :=
  ∀ u, D u = padding ∨ (Follows (D u) (D (u + 1)) (D (u + 1 + (D (u + 1)).size)) ∧
    IsPart (D u).code ∧ u + (D u).size ≤ n)

variable {IsPart : Code → Prop} {c c₁ c₂ : Code} {X Y X₁ Y₁ X₂ Y₂ : Tree} {b b₁ b₂ : ℕ}

theorem InPreorder.cons {D : ℕ → Node} {n : ℕ} {j : Node} (h : InPreorder IsPart D n)
    (follows : Follows j (D 0) (D (D 0).size)) (part : IsPart j.code) (size : j.size ≤ n + 1) :
    InPreorder IsPart (Stream'.cons j D) (n + 1)
  | 0 => .inr ⟨by rw [Nat.add_comm (0 + 1)]; exact follows, part, by rwa [Nat.zero_add]⟩
  | u + 1 => (h u).imp_right fun ⟨follows, part, size⟩ =>
    ⟨by rw [Nat.add_right_comm (u + 1) 1 (Node.size _)]; exact follows, part,
      by show u + 1 + (D u).size ≤ _; omega⟩

/-- A derivation of the claim, with at most `b` nodes, can be put in front of any such sequence. -/
def Derivation (IsPart : Code → Prop) (c : Code) (X Y : Tree) (b : ℕ) : Prop :=
  ∀ D length, InPreorder IsPart D length → ∃ D' n, n ≤ b ∧ InPreorder IsPart D' (length + n) ∧
    D' 0 = ⟨c, X, Y, n⟩ ∧ ∀ i, D' (i + n) = D i

namespace Derivation

theorem leaf (part : IsPart c) (size : 1 ≤ b) (follows : ∀ {j j'}, Follows ⟨c, X, Y, 1⟩ j j') :
    Derivation IsPart c X Y b := fun D _ h =>
  ⟨Stream'.cons ⟨c, X, Y, 1⟩ D, 1, size, h.cons follows part le_add_self, rfl, fun _ => rfl⟩

theorem one (part : IsPart c) (first : Derivation IsPart c₁ X₁ Y₁ b₁) (size : b₁ + 1 ≤ b)
    (follows : ∀ {n j}, Follows ⟨c, X, Y, n + 1⟩ ⟨c₁, X₁, Y₁, n⟩ j) :
    Derivation IsPart c X Y b := by
  intro D _ h
  obtain ⟨D₁, n, _, h₁, top, rest⟩ := first D _ h
  exact ⟨Stream'.cons ⟨c, X, Y, n + 1⟩ D₁, n + 1, by omega,
    h₁.cons (by rw [top]; exact follows) part (Nat.succ_le_succ (Nat.le_add_left ..)), rfl, rest⟩

theorem two (part : IsPart c) (first : Derivation IsPart c₁ X₁ Y₁ b₁)
    (second : Derivation IsPart c₂ X₂ Y₂ b₂) (size : b₁ + b₂ + 1 ≤ b)
    (follows : ∀ {n m}, Follows ⟨c, X, Y, m + n + 1⟩ ⟨c₁, X₁, Y₁, n⟩ ⟨c₂, X₂, Y₂, m⟩) :
    Derivation IsPart c X Y b := by
  intro D _ h
  obtain ⟨D₂, m, _, h₂, top₂, rest₂⟩ := second D _ h
  obtain ⟨D₁, n, _, h₁, top₁, rest₁⟩ := first D₂ _ h₂
  rw [Nat.add_assoc] at h₁
  rw [← rest₁ 0, Nat.zero_add] at top₂
  refine ⟨Stream'.cons ⟨c, X, Y, m + n + 1⟩ D₁, m + n + 1, by omega,
    h₁.cons (by rw [top₁, top₂]; exact follows) part (Nat.succ_le_succ (Nat.le_add_left ..)), rfl,
    fun i => ?_⟩
  show D₁ (i + (m + n)) = D i
  rw [← Nat.add_assoc, rest₁, rest₂]

theorem guess (part : IsPart .any) : ∀ Y b, 2 * Y.numNodes + 1 ≤ b → Derivation IsPart .any X Y b
  | .nil, _, size => leaf part size (.nil (.inr rfl))
  | .node _ Y Z, _, size => two part (guess part Y _ le_rfl) (guess part Z _ le_rfl)
      (by simp only [BinaryTree.numNodes] at size; omega) (Follows.cons (c := .any) (.inr rfl))

theorem of_eval (closed : ∀ {c}, IsPart c → IsPart (left c) ∧ IsPart (right c)) {t : ℕ}
    (h : Eval c X Y t) (part : IsPart c) : Derivation IsPart c X Y (2 * t) := by
  induction h with
  | nil => exact leaf part (by omega) (.nil (.inl rfl))
  | id => exact leaf part (by omega) (.id rfl)
  | hd => exact leaf part (by omega) (.hd rfl)
  | tl => exact leaf part (by omega) (.tl rfl)
  | any => exact guess part _ _ (by omega)
  | cons _ _ ih₁ ih₂ =>
    exact two part (ih₁ (closed part).1) (ih₂ (closed part).2) (by omega) (.cons (.inl rfl))
  | comp _ _ ih₁ ih₂ =>
    exact two part (ih₁ (closed part).2) (ih₂ (closed part).1) (by omega) (.comp rfl)
  | case0 nil _ ih => exact one part (ih (closed part).1) (by omega) (.caseNil rfl nil)
  | case1 pair _ ih => exact one part (ih (closed part).2) (by omega) (.casePair rfl pair)
  | @loop0 _ X nil =>
    have exit : Derivation IsPart .id X X 1 := leaf (closed part).1 (by omega) (.id rfl)
    exact one part exit (by omega) (.caseNil rfl nil)
  | @loop1 f X _ Z s t pair _ _ ih₁ ih₂ =>
    have again : Derivation IsPart (.comp (.loop f) f) X Z (2 * s + 2 * t + 1) :=
      two (closed part).2 (ih₁ (closed (closed part).2).2) (ih₂ part) (by omega) (.comp rfl)
    exact one part again (by omega) (.casePair rfl pair)

end Derivation
end SatTimeSpace.Records

import Mathlib
import Shared.ProofSystems.Frege.DerivedRules
/-!
# A few rules for reasoning about equivalences

To reduce the depth of a Frege proof, we replace each line by an equivalent shallow formula. The new proof has to know about
these equivalences, and derives them with the rules in this file.
-/
namespace CircuitBounds.Barrier
open ProofSystems Frege
variable {V W : Type} {A B : Formula V} {H i j h h' c n : ℕ}

/-! ## Connectives -/

inductive Binary | and | or | imp

def Binary.apply : Binary → Formula V → Formula V → Formula V
  | .and, A, B => A.and B
  | .or, A, B => A.or B
  | .imp, A, B => A.imp B

@[simp] theorem Binary.size_apply (op : Binary) : (op.apply A B).size = A.size + B.size + 1 := by cases op <;> rfl

@[simp] theorem Binary.subst_apply (op : Binary) (σ : V → Formula W) :
    (op.apply A B).subst σ = op.apply (A.subst σ) (B.subst σ) := by cases op <;> rfl

theorem formula_induction {motive : Formula V → Prop} (var : ∀ v, motive (.var v)) (const : ∀ b, motive (.const b))
    (not : ∀ A, motive A → motive A.not) (binary : ∀ (op : Binary) A B, motive A → motive B → motive (op.apply A B))
    (A : Formula V) : motive A :=
  A.rec var const not (binary .and) (binary .or) (binary .imp)

/-- A connective with a hole for one argument. -/
inductive Context (V : Type)
  | not
  | left (op : Binary) (other : Formula V)
  | right (op : Binary) (other : Formula V)

def Context.fill : Context V → Formula V → Formula V
  | .not, A => A.not
  | .left op other, A => op.apply A other
  | .right op other, A => op.apply other A

theorem Context.eval_fill (κ : Context V) (x : V → Bool) : ∃ g : Bool → Bool, ∀ A, (κ.fill A).eval x = g (A.eval x) :=
  ⟨fun b => (κ.fill (.const b)).eval x, fun _ => by rcases κ with _ | ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;> rfl⟩

def iff (A B : Formula V) : Formula V := (A.imp B).and (B.imp A)

scoped infix:50 " ⇔ " => iff

theorem eval_iff (x : V → Bool) : (A ⇔ B).eval x = true ↔ A.eval x = B.eval x := by grind [iff, Formula.eval]

/-! ## Small formulas -/

/-- The formula has depth at most `j` and size less than `2 ^ (H j)`. -/
structure Small (H j : ℕ) (A : Formula V) : Prop where
  depth_le : A.depth ≤ j
  size_lt : A.size < (2 ^ H) ^ j

namespace Small

theorem two_le (small : Small H j A) : 2 ≤ 2 ^ H := by
  obtain rfl | pos := H.eq_zero_or_pos
  · exact absurd (A.size_pos.trans_le (Nat.le_of_lt_succ (small.size_lt.trans_eq (Nat.one_pow j)))) (lt_irrefl 0)
  · exact Nat.le_self_pow pos.ne' 2

theorem mono (small : Small H i A) (le : i ≤ j := by omega) : Small H j A :=
  ⟨small.depth_le.trans le, small.size_lt.trans_le (Nat.pow_le_pow_right H.two_pow_pos le)⟩

theorem of_size_le (pos : 0 < H) (le : A.size ≤ j) : Small H j A := by
  refine ⟨le_trans ?_ le, (le.trans_lt j.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (Nat.le_self_pow pos.ne' 2) j)⟩
  clear le
  induction A <;> grind [Formula.depth, Formula.size]

theorem apply (op : Binary) (left : Small H j A) (right : Small H j B) : Small H (j + 1) (op.apply A B) := by
  have := Nat.mul_le_mul_left ((2 ^ H) ^ j) left.two_le
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro left right
  exact ⟨by cases op <;> grind [Binary.apply, Formula.depth], by rw [op.size_apply, Nat.pow_succ]; omega⟩

theorem not (small : Small H j A) : Small H (j + 1) A.not :=
  ⟨Nat.le_succ_of_le small.depth_le, lt_of_le_of_lt (by simp [Formula.size]) (small.apply .or small).size_lt⟩

theorem iff (left : Small H j A) (right : Small H j B) : Small H (j + 2) (A ⇔ B) :=
  (left.apply .imp right).apply .and (right.apply .imp left)

theorem subst {σ : V → Formula W} (small : Small H i A) (each : ∀ v, Small H j (σ v)) : Small H (i + j) (A.subst σ) := by
  have pos : 0 < (2 ^ H) ^ j := Nat.pow_pos H.two_pow_pos
  refine ⟨(Formula.depth_subst_le (fun v => (each v).depth_le) A).trans (Nat.add_le_add_right small.depth_le j), ?_⟩
  rw [Nat.pow_add]
  exact (Formula.size_subst_le pos (fun v => (each v).size_lt.le) A).trans_lt (Nat.mul_lt_mul_of_pos_right small.size_lt pos)

theorem of_not (small : Small H j A.not) : Small H j A := ⟨small.depth_le, Nat.lt_of_succ_lt small.size_lt⟩

theorem of_apply {op : Binary} (small : Small H j (op.apply A B)) : Small H j A ∧ Small H j B := by
  obtain ⟨depth, size⟩ := small
  have : A.depth ≤ j ∧ B.depth ≤ j := by cases op <;> grind [Binary.apply, Formula.depth]
  rw [op.size_apply] at size
  exact ⟨⟨this.1, by omega⟩, this.2, by omega⟩

end Small

/-! ## The rules -/

inductive Step : List (Formula V) → Formula V → Prop
  | refl (X : Formula V) : Step [] (X ⇔ X)
  | forward (X Y : Formula V) : Step [X ⇔ Y, X] Y
  | backward (X Y : Formula V) : Step [X ⇔ Y, Y] X
  | replace (κ : Context V) (X Y Z : Formula V) : Step [X ⇔ κ.fill Y, Y ⇔ Z] (X ⇔ κ.fill Z)
  | distribute (Q X X' Y Y' : Formula V) : Step [X ⇔ Q.and Y, X' ⇔ Q.and Y'] (X.or X' ⇔ Q.and (Y.or Y'))
  /-- "If `Q` then 1 else 0" is `Q`. -/
  | ask (Q X : Formula V) : Step [Q ⇔ X] ((Q.and (.const true)).or (Q.not.and (.const false)) ⇔ X)
  /-- A connective can be taken out of both branches of "if `Q` then `U` else `U'`". -/
  | branches (κ : Context V) (Q X X' U U' Y Y' Z Z' : Formula V) :
    Step [X ⇔ Q.and U, X' ⇔ Q.not.and U', Y ⇔ Q.and Z, Y' ⇔ Q.not.and Z', U ⇔ κ.fill Z, U' ⇔ κ.fill Z']
      (X.or X' ⇔ κ.fill (Y.or Y'))

variable {premises Γ : List (Formula V)} {P : Formula V → Prop}

theorem Step.sound (step : Step premises A) : Entails premises A := by
  intro x
  cases step <;> simp only [List.forall_mem_cons, eval_iff]
  case replace κ _ _ _ => obtain ⟨g, value⟩ := κ.eval_fill x; grind
  case branches κ Q _ _ _ _ _ _ _ _ =>
    obtain ⟨g, value⟩ := κ.eval_fill x
    cases answer : Q.eval x <;> simp +contextual [value, Formula.eval, answer]
  all_goals grind [Formula.eval]

def Step.rule {premises : List (Formula ℕ)} {A : Formula ℕ} (step : Step premises A) : Rule := ⟨premises, A, step.sound⟩

/-- Up to substitution there are seven contexts. -/
def contexts : List (Context ℕ) := .not :: [Binary.and, .or, .imp].flatMap fun op => [.left op (.var 0), .right op (.var 0)]

open Formula (var) in
/-- The steps as a Frege system. -/
def rules : System :=
  [(Step.refl (var 0)).rule, (Step.forward (var 0) (var 1)).rule, (Step.backward (var 0) (var 1)).rule,
    (Step.distribute (var 0) (var 1) (var 2) (var 3) (var 4)).rule, (Step.ask (var 0) (var 1)).rule] ++
  contexts.flatMap fun κ => [(Step.replace κ (var 1) (var 2) (var 3)).rule,
    (Step.branches κ (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)).rule]

theorem Context.exists_scheme (κ : Context V) : ∃ scheme ∈ contexts, ∃ other, ∀ (rest : List (Formula V)) (X : Formula ℕ),
    (scheme.fill X).subst ((other :: rest).getD · other) = κ.fill (X.subst ((other :: rest).getD · other)) := by
  rcases κ with _ | ⟨op, other⟩ | ⟨op, other⟩
  · exact ⟨.not, .head _, .const true, fun _ _ => rfl⟩
  · exact ⟨.left op (.var 0), by cases op <;> simp [contexts], other, fun _ _ => op.subst_apply _⟩
  · exact ⟨.right op (.var 0), by cases op <;> simp [contexts], other, fun _ _ => op.subst_apply _⟩

theorem subst_iff (σ : V → Formula W) : (A ⇔ B).subst σ = (A.subst σ ⇔ B.subst σ) := rfl

/-- Each step is an instance of one of the finitely many rules. -/
theorem Step.derives (step : Step premises A) (allowed : P A) : rules.Derives P premises A 1 := by
  suffices ∃ r ∈ rules, ∃ first rest, r.premises.map (.subst ((first :: rest).getD · first)) = premises ∧
      r.conclusion.subst ((first :: rest).getD · first) = A by
    obtain ⟨r, mem, _, _, rfl, rfl⟩ := this
    exact .rule r _ mem allowed
  cases step with
  | refl X => exact ⟨_, .head _, X, [], rfl, rfl⟩
  | forward X => exact ⟨_, .tail _ (.head _), X, [A], rfl, rfl⟩
  | backward _ Y => exact ⟨_, .tail _ (.tail _ (.head _)), A, [Y], rfl, rfl⟩
  | distribute Q X X' Y Y' => exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), Q, [X, X', Y, Y'], rfl, rfl⟩
  | ask Q X => exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), Q, [X], rfl, rfl⟩
  | replace κ X Y Z =>
    obtain ⟨scheme, mem, other, fills⟩ := κ.exists_scheme
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap_of_mem mem (.head _)), other, [X, Y, Z], ?_⟩
    simp only [Step.rule, List.map, subst_iff, fills]
    exact ⟨rfl, rfl⟩
  | branches κ Q X X' U U' Y Y' Z Z' =>
    obtain ⟨scheme, mem, other, fills⟩ := κ.exists_scheme
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap_of_mem mem (.tail _ (.head _))), other,
      [Q, X, X', U, U', Y, Y', Z, Z'], ?_⟩
    simp only [Step.rule, List.map, subst_iff, fills]
    exact ⟨rfl, rfl⟩

/-! ## Counting lines -/

/-- Derive the premises one after another, and then the conclusion. -/
theorem derives_of_premises {F : System} (last : F.Derives P premises A n) (each : ∀ B ∈ premises, F.Derives P Γ B c) :
    F.Derives P Γ A (premises.length * c + n) := by
  replace last := last.weaken (List.subset_append_left premises Γ)
  induction premises generalizing n with
  | nil => simpa using last
  | cons B rest ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.1 each
    exact (ih others ((first.weaken (List.subset_append_right rest Γ)).cut last)).le (by rw [List.length_cons]; linarith)

/-- The rules prove `A` in at most `8 ^ h` small lines. Think of `h` as the height of the proof. -/
def Proves (H j h : ℕ) (A : Formula V) : Prop := rules.Derives (Small H j) [] A (8 ^ h)

theorem Proves.mono (proves : Proves H i h A) (wider : i ≤ j := by omega) (higher : h ≤ h' := by omega) : Proves H j h' A :=
  (System.Derives.mono proves fun _ small => small.mono wider).le (Nat.pow_le_pow_right (by omega) higher)

theorem Proves.refl (small : Small H j A) : Proves H (j + 2) h (A ⇔ A) :=
  ((Step.refl A).derives (small.iff small)).le (Nat.pow_pos (by omega))

theorem Step.proves (step : Step premises A) (small : Small H j A) (each : ∀ B ∈ premises, Proves H j h B) :
    Proves H j (h + 1) A := by
  have few : premises.length * 8 ^ h ≤ 7 * 8 ^ h := Nat.mul_le_mul_right _ (by cases step <;> simp)
  have : 0 < 8 ^ h := Nat.pow_pos (by omega)
  exact (derives_of_premises (step.derives small) each).le (by omega)

end CircuitBounds.Barrier

import QuantumIdealCipher.TestCircuits.Operators

/-! # Following a circuit on a pattern of outcomes

A pattern says which tests the input passes. It determines the whole execution, because a later test can be pulled back
through the matrices applied so far. The tests that pass along the way span a smaller pattern with the same execution.
We call this smaller pattern the *transcript*, since it plays that part in Stage 2 of the paper's proof. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix
variable {C W V : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V]

instance : Fintype TestKind := ⟨{.equality, .uniformity}, fun kind => by cases kind <;> simp⟩

def TestKind.other : TestKind → TestKind
  | .equality => .uniformity
  | .uniformity => .equality

/-- For each kind, the subspace of the tests that pass. -/
abbrev Pattern (W : Type) : Type := TestKind → Submodule F2 (Form W)

/-- The tests that pass commute with one another. These are the patterns of symbolic states. -/
def Pattern.Commuting (y : Pattern W) : Prop := y .equality ≤ (y .uniformity).perp

omit [DecidableEq W] in
theorem Pattern.Commuting.mono {y y' : Pattern W} (h : y'.Commuting) (le : y ≤ y') : y.Commuting :=
  (le _).trans (le_trans h (Submodule.perp_anti (le _)))

/-! ## Pulling a test back through a matrix -/

/-- How a matrix acts on the words in the basis of one kind of test. In the Hadamard basis it acts as its inverse
transpose. -/
def TestKind.matrix : TestKind → (Matrix W W F2)ˣ → (Matrix W W F2)ˣ
  | .equality, M => M
  | .uniformity, M =>
    { val := M⁻¹.valᵀ
      inv := M.valᵀ
      val_inv := by rw [← transpose_mul, M.mul_inv, transpose_one]
      inv_val := by rw [← transpose_mul, M.inv_mul, transpose_one] }

theorem TestKind.matrix_mul (M N : (Matrix W W F2)ˣ) :
    ∀ kind : TestKind, kind.matrix (M * N) = kind.matrix M * kind.matrix N
  | .equality => rfl
  | .uniformity => Units.ext (transpose_mul N⁻¹.val M⁻¹.val)

theorem TestKind.matrix_one : ∀ kind : TestKind, kind.matrix (1 : (Matrix W W F2)ˣ) = 1
  | .equality => rfl
  | .uniformity => Units.ext transpose_one

/-- The test on the input that amounts to the test `a` after the matrix `M`. -/
def pullBack (kind : TestKind) (M : (Matrix W W F2)ˣ) (a : Form W) : Form W := a ᵥ* (kind.matrix M).val

theorem passes_act (K : Submodule F2 V) (kind : TestKind) (M : (Matrix W W F2)ˣ) (x : W → V) (a : Form W) :
    Passes K kind (act M x) a ↔ Passes K kind x (pullBack kind M a) := by
  cases kind
  · simp only [Passes, combine_act, pullBack, TestKind.matrix]
  · have back : pullBack .uniformity M a = act M⁻¹ a := vecMul_transpose _ _
    refine exists_congr fun f => and_congr_right' ?_
    rw [back, ← funext_iff (f := fun i => f (act M x i)), map_act, ← funext_iff (f := fun i => f (x i))]
    exact ⟨fun h => by rw [← h, act_inv_act], fun h => by rw [h, act_act_inv]⟩

/-! ## The tree of a step -/

/-- The tree of a step. That of a linear step is a leaf. -/
def Step.tree (c : C) : Step C W → DecisionTree (Form W) (Equiv.Perm C)
  | .linear π _ => .leaf π
  | .test _ tree _ => tree c

theorem Step.next_eq (S : Step C W) (passes : TestKind → Form W → Prop) (c : C) :
    S.next passes c = (S.tree c).leafAt (passes S.kind) c := by
  cases S <;> rfl

theorem Step.depth_tree (c : C) : ∀ S : Step C W, (S.tree c).depth = S.depth S.kind c
  | .linear _ _ => rfl
  | .test _ _ _ => (ite_eq_left rfl).symm

/-! ## Executions -/

/-- Where an execution stands. -/
structure Execution (C W : Type) [Fintype W] [DecidableEq W] where
  control : C
  /-- The product of the matrices applied so far. -/
  matrix : (Matrix W W F2)ˣ
  /-- The transcript: the span of the tests that have passed, as tests on the input. -/
  passed : Pattern W

namespace Execution
variable (t : Execution C W) (S : Step C W) {passes passes' : Form W → Prop}

/-- The tree of the next step, with its tests pulled back to the input. -/
def tree : DecisionTree (Form W) (Equiv.Perm C) := (S.tree t.control).relabel (pullBack S.kind t.matrix) id

/-- The transcript after the next step. -/
def learn (passes : Form W → Prop) : Pattern W :=
  Function.update t.passed S.kind (t.passed S.kind ⊔ .span F2 {a | a ∈ (t.tree S).testsMade passes ∧ passes a})

/-- The next step, on an input with the pattern `y`. -/
def step (y : Pattern W) : Execution C W :=
  ⟨(t.tree S).leafAt (· ∈ y S.kind) t.control, S.matrix t.control * t.matrix, t.learn S (· ∈ y S.kind)⟩

theorem learn_le {y : Pattern W} :
    t.learn S passes ≤ y ↔ t.passed ≤ y ∧ ∀ a ∈ (t.tree S).testsMade passes, passes a → a ∈ y S.kind := by
  constructor
  · intro h
    have own := h S.kind
    rw [learn, Function.update_self, sup_le_iff, Submodule.span_le] at own
    refine ⟨fun kind => ?_, fun a made passed => own.2 ⟨made, passed⟩⟩
    rcases eq_or_ne kind S.kind with rfl | other
    · exact own.1
    · simpa only [learn, Function.update_of_ne other] using h kind
  · rintro ⟨old, new⟩ kind
    rcases eq_or_ne kind S.kind with rfl | other
    · rw [learn, Function.update_self]
      exact sup_le (old _) (Submodule.span_le.2 fun a ⟨made, passed⟩ => new a made passed)
    · rw [learn, Function.update_of_ne other]
      exact old kind

theorem le_learn : t.passed ≤ t.learn S passes := ((t.learn_le S).1 le_rfl).1

theorem learn_other : t.learn S passes S.kind.other = t.passed S.kind.other :=
  Function.update_of_ne (by cases S.kind <;> simp [TestKind.other]) _ _

theorem learn_congr (h : ∀ a ∈ (t.tree S).testsMade passes, passes' a ↔ passes a) :
    t.learn S passes' = t.learn S passes := by
  have same : {a | a ∈ (t.tree S).testsMade passes' ∧ passes' a} =
      {a | a ∈ (t.tree S).testsMade passes ∧ passes a} := by
    rw [(testsMade_congr h).1]
    exact Set.ext fun a => and_congr_right (h a)
  rw [learn, same, learn]

end Execution

namespace TestCircuit
variable (T : TestCircuit C W) (c : C)

/-- The execution from the control value `c`, on an input with the pattern `y`. -/
def follow (y : Pattern W) : Execution C W := T.foldl (fun t S => t.step S y) ⟨c, 1, fun _ => ⊥⟩

theorem follow_snoc (S : Step C W) (y : Pattern W) : follow (T ++ [S]) c y = (T.follow c y).step S y :=
  List.foldl_append

theorem passed_snoc (S : Step C W) (y : Pattern W) :
    (follow (T ++ [S]) c y).passed = (T.follow c y).learn S (· ∈ y S.kind) :=
  congrArg Execution.passed (T.follow_snoc c S y)

theorem passed_le (y : Pattern W) : (T.follow c y).passed ≤ y := by
  induction T using List.reverseRecOn with
  | nil => exact fun _ => bot_le
  | append_singleton T S ih =>
    rw [passed_snoc, Execution.learn_le]
    exact ⟨ih, fun _ _ passed => passed⟩

/-- A smaller pattern that still passes the tests that passed has the same execution. -/
theorem follow_of_le {y y' : Pattern W} (lower : (T.follow c y).passed ≤ y') (upper : y' ≤ y) :
    T.follow c y' = T.follow c y := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T S ih =>
    rw [passed_snoc, Execution.learn_le] at lower
    obtain ⟨old, new⟩ := lower
    have agree : ∀ a ∈ ((follow T c y).tree S).testsMade (· ∈ y S.kind), a ∈ y' S.kind ↔ a ∈ y S.kind :=
      fun a made => ⟨fun passed => upper _ passed, new a made⟩
    rw [follow_snoc, follow_snoc, ih old, Execution.step, Execution.step, (testsMade_congr agree).2,
      Execution.learn_congr _ _ agree]

/-- The transcript determines the execution. -/
theorem follow_passed (y : Pattern W) : T.follow c (T.follow c y).passed = T.follow c y :=
  T.follow_of_le c le_rfl (T.passed_le c y)

/-- It also determines its own beginning. The input `o` has the transcript `y` if and only if it has the beginning of
`y` before the last step, and that step leads on to `y`. -/
theorem passed_snoc_eq_iff (S : Step C W) (o y : Pattern W) :
    (follow (T ++ [S]) c o).passed = y ↔
      (T.follow c (T.follow c y).passed).learn S (· ∈ o S.kind) = y ∧
        (T.follow c o).passed = (T.follow c y).passed := by
  constructor
  · intro transcript
    have upper : y ≤ o := transcript ▸ passed_le _ c o
    rw [passed_snoc] at transcript
    rw [follow_passed, T.follow_of_le c ((Execution.le_learn _ S).trans transcript.le) upper]
    exact ⟨transcript, rfl⟩
  · rintro ⟨last, beginning⟩
    rwa [← beginning, follow_passed, ← passed_snoc] at last

/-- A symbolic execution follows the pattern of its input. -/
theorem run_eq_follow {K : Submodule F2 V} {x : W → V} {y : Pattern W} (h : ∀ kind a, Passes K kind x a ↔ a ∈ y kind) :
    T.run K (c, x) = ((T.follow c y).control, act (T.follow c y).matrix x) := by
  induction T using List.reverseRecOn with
  | nil => simp [follow]
  | append_singleton T S ih =>
    simp [follow_snoc, ih, Step.run_eq, Execution.step, Execution.tree, Step.next_eq, act_mul, ← h, ← passes_act]

end TestCircuit
end QuantumIdealCipher

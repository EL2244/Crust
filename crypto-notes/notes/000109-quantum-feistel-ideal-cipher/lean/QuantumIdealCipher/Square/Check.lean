import QuantumIdealCipher.Square.Memory
import QuantumIdealCipher.Square.Recognizing

/-! # Checking that the memory holds a real database

The guard `check` is the paper's Procedure 13.1. One batch of equality tests checks that the work space is zero and that
the real table holds a small good database. One batch of uniformity tests checks that the spare words are fresh and that
no entry is useless. The next file shows that this is all that the guard accepts. -/

noncomputable section
namespace QuantumIdealCipher.Joint
open Classical
variable {net : Network} {J : Joint net} {t : ℕ} {V I : Type} [Fintype I] [AddCommGroup V] [Module F2 V]
  {K : Submodule F2 V}

/-! ## One batch of tests -/

/-- Flips the record of one criterion. -/
def Control.pass (criterion : Criterion) : Equiv.Perm J.Control :=
  Function.Involutive.toPerm (fun c => { c with passed := fun k => xor (c.passed k) (k = criterion) }) fun c => by simp

theorem Control.pass_apply (criterion : Criterion) (c : J.Control) :
    pass criterion c = { c with passed := fun k => xor (c.passed k) (k = criterion) } := rfl

theorem Control.pass_symm (criterion : Criterion) : (pass criterion : Equiv.Perm J.Control).symm = pass criterion := rfl

/-- The control value, with the guards' records erased. -/
abbrev Control.unchecked (c : J.Control) : J.Control := { c with passed := fun _ => false }

/-- The control value, with one more finding on record. -/
abbrev Control.record (c : J.Control) (criterion : Criterion) (finding : Prop) : J.Control :=
  { c with passed := fun k => xor (c.passed k) (k = criterion ∧ finding) }

section
variable (criterion : Criterion) (kind : TestKind) (test : J.Control → I → Form J.Register)
  (ok : J.Control → (I → Prop) → Prop)

/-- Makes a batch of tests, and records under `criterion` whether their outcomes are `ok`. -/
def checkStep : Step J.Control J.Register :=
  .batch kind (fun _ => .univ) (fun c => test c.unchecked)
    (fun c outcomes => if ok c.unchecked (outcomes ·) then Control.pass criterion else 1)
    fun c outcomes => by split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem next_checkStep (passes : TestKind → Form J.Register → Prop) (c : J.Control) :
    (checkStep criterion kind test ok).next passes c =
      if ok c.unchecked fun i => passes kind (test c.unchecked i) then Control.pass criterion c else c := by
  simp only [checkStep, Step.batch, Step.next, leafAt_testAll, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq]
  split_ifs <;> rfl

theorem checkStep_moves (c : J.Control) (words : J.Register → Option V) :
    TestCircuit.Moves [checkStep criterion kind test ok] K (c, words)
      (c.record criterion (ok c.unchecked fun i => (knowledge K words).Passes kind (test c.unchecked i)), words) := by
  refine Prod.ext ((next_checkStep criterion kind test ok (knowledge K words).Passes c).trans ?_) rfl
  split_ifs with fine <;> simp [Sketch.known, Control.record, fine, Control.pass_apply]

theorem checkStep_preserves {A : Set J.Control} (h : ∀ c ∈ A, Control.pass criterion c ∈ A) :
    TestCircuit.Preserves [checkStep criterion kind test ok] A := by
  intro S mem c hc passes
  rw [List.mem_singleton.1 mem, next_checkStep]
  split_ifs
  · exact h c hc
  · exact hc

theorem checkStep_cost (kind' : TestKind) :
    TestCircuit.cost [checkStep criterion kind test ok] kind' ≤ √(Fintype.card I) := by
  refine TestCircuit.cost_singleton_le fun c => ?_
  rw [checkStep, Step.depth_batch]
  split_ifs <;> simp

end

/-! ## The guard -/

variable (J) in
/-- The equality tests: each word by itself, and each sum of at most four words of the real table's entries. -/
abbrev EqualityTest : Type := J.Register ⊕ (Fin 4 → Option (Cells net.roundShape J.cells))

def equalityTest (c : J.Control) : J.EqualityTest → Form J.Register :=
  Sum.elim .reg (fourSum fun w => if c.real.1.1 w.1 = none then 0 else .reg (.real w))

/-- The equality tests have the outcomes that they would have on a proper real database. -/
structure LooksReal (t : ℕ) (c : J.Control) (zero : J.EqualityTest → Prop) : Prop where
  rests : c.Rests
  blank : ∀ w, ¬c.Stored w → ¬c.Fresh w → zero (.inl w)
  proper : LooksProper t c.real.1 fun q => zero (.inr q)

/-- The uniformity tests have the outcomes that they would have on a reduced database. -/
structure LooksReduced (c : J.Control) (uniform : J.Register → Prop) : Prop where
  fresh : ∀ w, c.Fresh w → uniform w
  useful : ∀ i, c.real.1.1 i ≠ none → ∀ back, ¬∀ l, uniform (.real (i, net.roundShape.answered back l))

variable (J) in
/-- The guard that accepts a real database with at most `t` entries. -/
def check (t : ℕ) : Guard J.Control J.Register where
  circuit :=
    [checkStep .proper .equality equalityTest (LooksReal t)] ++
      [checkStep .reduced .uniformity (fun _ => .reg) LooksReduced]
  verdict c := c.passed .proper && c.passed .reduced

theorem check_preserves : (J.check t).circuit.Preserves J.fewCiphers :=
  .append (checkStep_preserves _ _ _ _ fun _ few => few) (checkStep_preserves _ _ _ _ fun _ few => few)

theorem check_cost (kind : TestKind) :
    (J.check t).circuit.cost kind ≤ 2 * √(Fintype.card J.Register + (2 * J.cells + 1) ^ 4 : ℕ) := by
  rw [check, TestCircuit.cost_append, two_mul]
  refine add_le_add ((checkStep_cost ..).trans ?_) ((checkStep_cost ..).trans ?_)
  · simp [mul_comm]
  · exact Real.sqrt_le_sqrt (Nat.cast_le.2 (Nat.le_add_right ..))

/-- The records that the check leaves. -/
def findings (proper reduced : Prop) : Criterion → Bool
  | .proper => proper
  | .reduced => reduced
  | .ranked => false

variable {m : Sketch J.Control J.Register V}

theorem check_moves (unchecked : m.1.passed = fun _ => false) :
    (J.check t).circuit.Moves K m
      ({ m.1 with
          passed := findings (LooksReal t m.1 fun i => Sums m.2 (equalityTest m.1 i) 0)
            (LooksReduced m.1 fun w => (knowledge K m.2).Passes .uniformity (.reg w)) }, m.2) := by
  obtain ⟨⟨real, rounds, ciphers, pool, work, passed⟩, words⟩ := m
  subst unchecked
  refine Eq.subst (motive := (J.check t).circuit.Moves K _) ?_ ((checkStep_moves ..).append (checkStep_moves ..))
  refine Prod.ext (Control.ext rfl rfl rfl rfl rfl (funext fun criterion => ?_)) rfl
  cases criterion <;> simp [findings, Control.unchecked, Knowledge.equality_iff]

theorem admits_check_iff (unchecked : m.1.passed = fun _ => false) :
    (J.check t).Admits K m ↔ (LooksReal t m.1 fun i => Sums m.2 (equalityTest m.1 i) 0) ∧
      LooksReduced m.1 fun w => (knowledge K m.2).Passes .uniformity (.reg w) := by
  rw [Guard.admits_iff (check_moves unchecked)]
  simp [check, findings]

end QuantumIdealCipher.Joint

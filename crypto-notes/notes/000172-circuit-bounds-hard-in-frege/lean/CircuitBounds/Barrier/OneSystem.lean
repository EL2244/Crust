import Mathlib
import Shared.ProofSystems.Derivation.Basic
import Shared.ProofSystems.Frege.DerivedRules
/-!
# One Frege system is as good as another

A refutation that uses ∧, → and 1 is rewritten with ¬, ∨ and 0, line by line. Double negations are cancelled, so the depth of
a line becomes its number of alternations. A complete system then imitates the rewritten rules (Section 8.3).
-/
namespace CircuitBounds.Barrier
open ProofSystems Frege Frege.Formula
variable {V : Type}

/-- The formula or its negation. -/
def signed (sign : Bool) (A : Formula V) : Formula V := if sign then A else A.not

/-- `orForm A true` is `A`, and `orForm A false` is `¬A`, written with ¬, ∨ and 0 and without double negations. -/
def orForm : Formula V → Bool → Formula V
  | .var v, sign => signed sign (.var v)
  | .const b, sign => signed (b != sign) (.const false)
  | .not A, sign => orForm A (!sign)
  | .and A B, sign => signed (!sign) (.or (orForm A false) (orForm B false))
  | .or A B, sign => signed sign (.or (orForm A true) (orForm B true))
  | .imp A B, sign => signed sign (.or (orForm A false) (orForm B true))

theorem eval_orForm (x : V → Bool) (A : Formula V) (sign : Bool) : (orForm A sign).eval x = (A.eval x == sign) := by
  induction A generalizing sign <;> cases sign <;> simp [orForm, signed, eval, *]
  all_goals rename_i b; cases b <;> simp [eval]

theorem over_orForm (A : Formula V) (sign : Bool) : (orForm A sign).Over [.not, .or, .const false] := by
  have sign_over (sign) {B : Formula V} (h : B.Over [.not, .or, .const false]) :
      (signed sign B).Over [.not, .or, .const false] := by cases sign <;> simp [signed, Over, h]
  induction A generalizing sign <;> simp only [orForm, *] <;> exact sign_over _ (by simp [Over, *])

theorem size_orForm_le (A : Formula V) (sign : Bool) : (orForm A sign).size ≤ 2 * A.size := by
  have size_signed (sign) (B : Formula V) : (signed sign B).size ≤ B.size + 1 := by cases sign <;> simp [signed, size]
  induction A generalizing sign with
  | var | const => exact size_signed _ _
  | not A ih => exact (ih _).trans (by simp [size])
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    refine (size_signed _ _).trans ?_
    have := ihA true; have := ihA false; have := ihB true; have := ihB false
    simp only [size]; omega

theorem depth_orForm (A : Formula V) (sign sign' : Bool) : (orForm A sign).depth = (A.pushNot sign').depth ∧
    (orForm A sign).isOr = (A.pushNot sign).isOr ∧ (orForm A sign).isOr = (A.pushNot (!sign)).isAnd := by
  induction A generalizing sign sign' with
  | var => cases sign <;> cases sign' <;> exact ⟨rfl, rfl, rfl⟩
  | const b => cases b <;> cases sign <;> cases sign' <;> exact ⟨rfl, rfl, rfl⟩
  | not A ih => exact ih _ _
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    have := ihA true true; have := ihA false true; have := ihA true false; have := ihA false false
    have := ihB true true; have := ihB false true; have := ihB true false; have := ihB false false
    cases sign <;> cases sign' <;> refine ⟨?_, rfl, rfl⟩ <;>
      simp only [orForm, signed, pushNot, depth, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at * <;>
      grind

theorem orForm_of_isClause {A : Formula V} {C : Clause V} (h : A.IsClause C) : orForm A true = A := by
  rcases h with ⟨-, rfl⟩ | h
  · rfl
  replace h : ∀ B ∈ A.disjuncts, orForm B true = B := fun B mem => by
    obtain ⟨⟨v, _ | _⟩, -, rfl⟩ := List.mem_map.1 ((h B).1 mem) <;> rfl
  induction A with
  | or A B ihA ihB =>
    rw [disjuncts, List.forall_mem_append] at h
    simp [orForm, signed, ihA h.1, ihB h.2]
  | _ => exact h _ (.head _)

/-- The two forms of a formula are some formula and its negation. -/
theorem exists_core (A : Formula V) : ∃ (core : Formula V) (positive : Bool), ∀ sign,
    orForm A sign = signed (positive == sign) core := by
  induction A with
  | var | or | imp => exact ⟨_, true, fun sign => by cases sign <;> rfl⟩
  | and => exact ⟨_, false, fun sign => by cases sign <;> rfl⟩
  | const b => exact ⟨.const false, !b, fun sign => by cases b <;> cases sign <;> rfl⟩
  | not A ih => obtain ⟨core, b, h⟩ := ih; exact ⟨core, !b, fun sign => by cases b <;> cases sign <;> exact h _⟩

/-- The letters that are not in the list are negated. -/
def flip (positive : List ℕ) (v : ℕ) : Formula ℕ := signed (v ∈ positive) (.var v)

theorem subst_orForm_flip {σ core : ℕ → Formula V} {positive : List ℕ} (A : Formula ℕ)
    (h : ∀ v ∈ A.vars, ∀ sign, orForm (σ v) sign = signed (decide (v ∈ positive) == sign) (core v)) (sign : Bool) :
    (orForm (A.subst (flip positive)) sign).subst core = orForm (A.subst σ) sign := by
  induction A generalizing sign with
  | var v =>
    rw [subst, subst, h v (.head _), flip]
    cases decide (v ∈ positive) <;> cases sign <;> rfl
  | const b => cases b <;> cases sign <;> rfl
  | not A ih => exact ih h _
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    rw [vars, List.forall_mem_append] at h
    cases sign <;> simp [subst, orForm, signed, ihA h.1, ihB h.2]

/-- A rule in the new language, for one choice of the signs of its letters. -/
def orRule (r : Rule) (positive : List ℕ) : Rule where
  premises := r.premises.map fun A => orForm (A.subst (flip positive)) true
  conclusion := orForm (r.conclusion.subst (flip positive)) true
  sound x holds := by
    rw [eval_orForm, beq_true, eval_subst]
    exact r.sound _ fun B mem => by simpa [eval_orForm] using holds _ (List.mem_map_of_mem mem)

def orRules (F : System) : System := F.flatMap fun r => ((r.conclusion :: r.premises).flatMap vars).sublists.map (orRule r)

theorem derivation_orForm {F : System} {Φ : CNF V} {lines} (h : Derivation (F.Infers fun A => ∃ C ∈ Φ, A.IsClause C) lines) :
    Derivation ((orRules F).Infers fun A => ∃ C ∈ Φ, A.IsClause C) (lines.map (orForm · true)) := by
  refine h.map _ fun premises A step => ?_
  cases step with
  | hypothesis h =>
    obtain ⟨C, mem, clause⟩ := h
    exact ⟨[], .hypothesis ⟨C, mem, by rwa [orForm_of_isClause clause]⟩, by simp⟩
  | @rule r σ mem =>
    choose core positive cores using fun v => exists_core (σ v)
    let chosen := ((r.conclusion :: r.premises).flatMap vars).filter positive
    have same (A) (hA : A ∈ r.conclusion :: r.premises) := subst_orForm_flip (σ := σ) (core := core) (positive := chosen) A
      (fun v hv sign => by rw [cores]; simp [chosen, List.mem_flatMap.2 ⟨A, hA, hv⟩, -List.mem_flatMap, -List.flatMap_cons]) true
    have step := System.Infers.rule (F := orRules F) (Hypothesis := fun A => ∃ C ∈ Φ, A.IsClause C) (r := orRule r chosen) core
      (List.mem_flatMap.2 ⟨r, mem, List.mem_map_of_mem (List.mem_sublists.2 List.filter_sublist)⟩)
    rw [show (orRule r chosen).conclusion.subst core = _ from same _ (.head _)] at step
    refine ⟨_, step, fun B hB => ?_⟩
    simp only [orRule, List.map_map, List.mem_map, Function.comp_apply] at hB ⊢
    obtain ⟨P, hP, rfl⟩ := hB
    exact ⟨P, hP, (same P (.tail _ hP)).symm⟩

/-- **A complete system with the constant 0 simulates every system,** within its own connectives. The size is at most squared,
and the depth exceeds the number of alternations of ∧ and ∨ by a constant. -/
theorem complete_simulates {G : System} {basis} (complete : G.Complete basis) (zero : .const false ∈ basis) (F : System) :
    ∃ c, ∀ {V : Type} {Φ : CNF V} {lines d}, F.Refutation Φ lines → (∀ A ∈ lines, A.alternations ≤ d) →
      ∃ new, G.Refutation Φ new ∧ (∀ A ∈ new, A.Over basis ∧ A.depth ≤ c + d) ∧ proofSize new ≤ c * proofSize lines ^ 2 := by
  have inBasis {V : Type} (A : Formula V) : (orForm A true).Over basis :=
    (over_orForm A true).mono (by simp [complete.not_mem, complete.or_mem, zero])
  obtain ⟨c, simulates⟩ := complete.simulates (orRules F) fun r mem => by
    obtain ⟨r, -, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
    exact List.forall_mem_cons.2 ⟨inBasis _, List.forall_mem_map.2 fun _ _ => inBasis _⟩
  refine ⟨2 * c ^ 2 + c, fun {V Φ lines d} refutation shallow => ?_⟩
  obtain ⟨new, derivation, sub, length, within⟩ := simulates (s := 2 * proofSize lines) (d := d)
    (derivation_orForm refutation.1) (List.forall_mem_map.2 fun A mem => ⟨inBasis A,
      (size_orForm_le A true).trans (Nat.mul_le_mul_left 2 (size_le_proofSize mem)),
      (depth_orForm A true true).1.trans_le (shallow A mem)⟩)
  refine ⟨new, ⟨derivation, sub (List.mem_map.2 ⟨_, refutation.2, rfl⟩)⟩,
    fun A mem => ⟨(within A mem).over, (within A mem).depth_le.trans (by omega)⟩, ?_⟩
  rw [List.length_map] at length
  calc proofSize new ≤ new.length * (c * (2 * proofSize lines)) := proofSize_le fun A mem => (within A mem).size_le
    _ ≤ c * proofSize lines * (c * (2 * proofSize lines)) :=
      Nat.mul_le_mul_right _ (length.trans (Nat.mul_le_mul_left c (length_le_proofSize lines)))
    _ ≤ _ := by nlinarith [Nat.zero_le (c * proofSize lines ^ 2)]

end CircuitBounds.Barrier

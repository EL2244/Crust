import CircuitBounds.Lifting.Evaluations
import Shared.ProofSystems.Derivation.Basic
/-!
# The cross-examination

Steps 2 and 3 of the proof of Theorem 10.3. Every subformula has a tree, and we have a strategy for answering questions. The
values that our answers force obey the truth tables, so no line of a derivation is ever forced to 0.
-/
namespace CircuitBounds
open ProofSystems Frege
variable {V W : Type} {Φ : CNF W} {subs : Finset (Formula W)} {Ψ : Constraints V} {r k d t w : ℕ}

/-- The subformulas of the rules. Checking an inference takes one tree for each. -/
def ruleSubformulas (F : System) : List (Formula ℕ) :=
  F.flatMap fun rule => (rule.conclusion :: rule.premises).flatMap Formula.subformulas

namespace Evaluation
variable (E : Evaluation Φ subs Ψ r k d) {H : PartialAssignment V → Prop} {π π' : PartialAssignment V} {A : Formula W}
  {b c : Bool}

/-- The answers `π` force `A` to `b` if they satisfy a `b`-branch of its tree. -/
def Forces (π : PartialAssignment V) (A : Formula W) (b : Bool) : Prop := ∃ β, (E.tree A).Branch β b ∧ Satisfies π β.Holds

/-- The trees follow all connectives of `A`. -/
def Covers (_ : Evaluation Φ subs Ψ r k d) (A : Formula W) : Prop := ∀ B ∈ A.subformulas, B ∈ subs ∧ B.depth ≤ d

theorem forces_not : E.Forces π (.not A) b ↔ E.Forces π A (!b) := by simp [Forces, E.tree_not]

theorem forces_const : E.Forces π (.const b) b := ⟨[], E.tree_const b ▸ .leaf b, fun y _ => Term.holds_nil y⟩

variable {E}

theorem Forces.mono (h : E.Forces π A b) (more : π ⊆ π') : E.Forces π' A b := h.imp fun _ h => ⟨h.1, h.2.mono more⟩

theorem Covers.subformula {B : Formula W} (h : E.Covers A) (mem : B ∈ A.subformulas) : E.Covers B :=
  fun C hC => h C (Formula.subformulas_subset mem hC)

variable (S : Ψ.Strategy t H)
include S

theorem Forces.unique (hπ : H π) : E.Forces π A b → E.Forces π A c → b = c := fun ⟨_, first, hβ⟩ ⟨_, second, hγ⟩ =>
  let ⟨y, hy⟩ := S.exists_extension hπ
  first.label_eq second (hβ y hy) (hγ y hy)

/-! ## Step 2: the trees respect the connectives -/

/-- **Equation (10.1).** A wide formula that is forced to some value is forced to `b` exactly if one of its reasons is
forced. Were a reason forced and the formula not, `r` further questions would expose a contradiction with one constraint. -/
theorem forces_wide_iff (hπ : H π) (room : π.length + r ≤ t) (covers : E.Covers A) (wide : IsWide A b)
    (forced : E.Forces π A c) : c = b ↔ ∃ p ∈ reasons A b, E.Forces π p.1 p.2 := by
  obtain ⟨mem, depth⟩ := covers A A.mem_subformulas_self
  have represents := E.tree_wide A mem depth b wide
  obtain ⟨β, branch, hβ⟩ := forced
  constructor
  · rintro rfl
    obtain ⟨θ, ⟨p, reason, branch⟩, implies⟩ := represents.one β (by simpa using branch)
    exact ⟨p, reason, θ, branch, fun y hy => implies y (hβ y hy)⟩
  · rintro ⟨p, reason, θ, term, hθ⟩
    by_contra differs
    obtain ⟨check, _, excludes⟩ := represents.zero θ ⟨p, reason, term⟩
    obtain ⟨π', hπ', more, -, e, γ, checked, hγ⟩ := S.follow check hπ (by omega)
    obtain ⟨y, hy, contradiction⟩ :=
      S.safe hπ' (excludes β γ e (by simpa [Bool.eq_not.2 differs] using branch) checked)
    exact contradiction (hβ.mono more y hy) (hγ y hy) (hθ.mono more y hy)

/-- The same holds for every formula. -/
theorem forces_iff (hπ : H π) (room : π.length + r ≤ t) (covers : E.Covers A) (forced : E.Forces π A c) (b : Bool) :
    c = b ↔ ∃ p ∈ reasons A b, E.Forces π p.1 p.2 := by
  have itself {A b c} (e : reasons A b = [(A, b)]) (forced : E.Forces π A c) :
      c = b ↔ ∃ p ∈ reasons A b, E.Forces π p.1 p.2 := by
    simp only [e, List.mem_singleton, exists_eq_left]
    exact ⟨(· ▸ forced), forced.unique S hπ⟩
  induction A generalizing b c with
  | not A ih =>
    exact Bool.not_inj_iff.symm.trans (ih (covers.subformula (.tail _ A.mem_subformulas_self)) (E.forces_not.1 forced) (!b))
  | _ => cases b <;> first | exact forces_wide_iff S hπ room covers rfl forced | exact itself rfl forced

/-- If a value is forced for the instance of each subformula of `B`, these values obey the truth tables. -/
theorem forced_values_obey_truth_tables (hπ : H π) (room : π.length + r ≤ t) (σ : ℕ → Formula W) (value : Formula ℕ → Bool)
    (B : Formula ℕ) (covers : E.Covers (B.subst σ)) (forced : ∀ C ∈ B.subformulas, E.Forces π (C.subst σ) (value C)) :
    value B = B.eval fun v => value (.var v) := by
  have whole := forced B B.mem_subformulas_self
  induction B with
  | var v => rfl
  | const b => exact whole.unique S hπ E.forces_const
  | not B ih =>
    have part := forced B (.tail _ B.mem_subformulas_self)
    have coversB := covers.subformula (.tail _ (B.subst σ).mem_subformulas_self)
    rw [Formula.eval, ← ih coversB (fun C h => forced C (.tail _ h)) part]
    exact whole.unique S hπ (E.forces_not.2 (by simpa using part))
  | or B C ihB ihC | and B C ihB ihC | imp B C ihB ihC =>
    have coversB : E.Covers (B.subst σ) := fun D h => covers D (.tail _ (List.mem_append_left _ h))
    have coversC : E.Covers (C.subst σ) := fun D h => covers D (.tail _ (List.mem_append_right _ h))
    have forcedB (D) (h : D ∈ B.subformulas) := forced D (.tail _ (List.mem_append_left _ h))
    have forcedC (D) (h : D ∈ C.subformulas) := forced D (.tail _ (List.mem_append_right _ h))
    have left := forcedB B B.mem_subformulas_self
    have right := forcedC C C.mem_subformulas_self
    -- The reasons of the whole are those of the two parts together.
    have parts (b c : Bool) : value B = b ∨ value C = c ↔
        ∃ p ∈ reasons (B.subst σ) b ++ reasons (C.subst σ) c, E.Forces π p.1 p.2 := by
      simp only [List.mem_append, or_and_right, exists_or, ← forces_iff S hπ room coversB left,
        ← forces_iff S hπ room coversC right]
    have whole := forces_iff S hπ room covers whole
    have := And.intro (whole true) (whole false)
    simp only [Formula.subst, reasons, ← parts] at this
    rw [Formula.eval, ← ihB coversB forcedB left, ← ihC coversC forcedC right]
    clear * - this
    grind

/-! ## Step 3: no line is forced to 0 -/

/-- A clause follows from one constraint. Ask for the variables of that constraint, and some literal is forced to 1. -/
theorem clause_not_forced_false (narrow : Ψ.WidthAtMost w) (hπ : H π) (room : π.length + w + 1 + r ≤ t) {C : Clause W}
    (mem : C ∈ Φ) (isClause : A.IsClause C) (covers : E.Covers A) : ¬E.Forces π A false := fun forced => by
  obtain ⟨π₁, h₁, more₁, _, holds⟩ := S.satisfy_constraint narrow (E.reduces _ ⟨C, mem, rfl⟩) hπ (by omega)
  obtain ⟨π₂, h₂, more₂, _, _, ⟨l, literal, rfl⟩, isTrue⟩ := S.satisfy_atom (C := {a | ∃ l ∈ C, a = (E.ρ l.1).is l.2})
    (fun y hy => let ⟨l, literal, e⟩ := holds y hy; ⟨_, ⟨l, literal, rfl⟩, by simpa [Projection.values] using e⟩) h₁ (by omega)
  obtain ⟨rfl, -⟩ | disjuncts := isClause
  · cases literal
  have reason := literal_mem_reasons ((disjuncts _).2 (List.mem_map_of_mem literal))
  refine Bool.false_ne_true ((forces_iff S h₂ (by omega) covers ((forced.mono more₁).mono more₂) true).2 ⟨_, reason, ?_⟩)
  exact ⟨_, E.tree_var l.1 ▸ Tree.branch_ask.2 rfl, fun y hy => by simpa using isTrue y hy⟩

/-- If the conclusion of a sound rule is forced to 0, then after a few more questions so is one of its premises. -/
theorem premise_forced_false {F : System} {rule : Rule} (mem : rule ∈ F) (σ : ℕ → Formula W) (hπ : H π)
    (room : π.length + (ruleSubformulas F).length * k + r ≤ t)
    (covers : ∀ B ∈ rule.conclusion :: rule.premises, E.Covers (B.subst σ))
    (forced : E.Forces π (rule.conclusion.subst σ) false) :
    ∃ B ∈ rule.premises, ∃ π', H π' ∧ E.Forces π' (B.subst σ) false := by
  obtain ⟨π', hπ', more, _, answered⟩ :=
    S.follow_all (fun B : Formula ℕ => E.tree (B.subst σ)) (fun _ => E.height_le _) (ruleSubformulas F) hπ (by omega)
  choose! value answered using answered
  have answered (B) (hB : B ∈ rule.conclusion :: rule.premises) : ∀ C ∈ B.subformulas, E.Forces π' (C.subst σ) (value C) :=
    fun C hC => answered C (List.mem_flatMap.2 ⟨rule, mem, List.mem_flatMap.2 ⟨B, hB, hC⟩⟩)
  have evaluated (B) (hB : B ∈ rule.conclusion :: rule.premises) :
      E.Forces π' (B.subst σ) (B.eval fun v => value (.var v)) :=
    forced_values_obey_truth_tables S hπ' (by omega) σ value B (covers B hB) (answered B hB) ▸
      answered B hB B B.mem_subformulas_self
  by_contra! none
  have conclusion := rule.sound (fun v => value (.var v)) fun B hB =>
    Bool.of_not_eq_false fun e => none B hB π' hπ' (e ▸ evaluated B (.tail _ hB))
  exact Bool.false_ne_true ((forced.mono more).unique S hπ' (conclusion ▸ evaluated _ (.head _)))

/-- **We can bluff forever against a proof whose lines are all simple.** The examiner starts at the last line, which is
forced to 0, and moves from line to premise, remembering only one branch. She never reaches a clause. -/
theorem not_refutation (narrow : Ψ.WidthAtMost w) {F : System} {lines : List (Formula W)}
    (room : k + (ruleSubformulas F).length * k + (w + 1) + r ≤ t) (covers : ∀ A ∈ lines, E.Covers A) :
    ¬F.Refutation Φ lines := by
  rintro ⟨derivation, last⟩
  refine derivation.forall_mem_within (P := fun A => ∀ π, H π → ¬E.Forces π A false) ?_ _ last [] S.empty E.forces_const
  rintro premises A infers line earlier ih π₀ hπ₀ ⟨β, branch, satisfies⟩
  obtain ⟨π, fewer, _, satisfies⟩ := S.forget_all_but β hπ₀ satisfies
  have hπ := S.forget hπ₀ fewer
  have forced : E.Forces π A false := ⟨β, branch, satisfies⟩
  have := branch.length_le.trans (E.height_le A)
  cases infers with
  | hypothesis clause =>
    obtain ⟨C, mem, isClause⟩ := clause
    exact clause_not_forced_false S narrow hπ (by omega) mem isClause (covers A line) forced
  | rule σ mem =>
    obtain ⟨B, premise, π', hπ', forced⟩ := premise_forced_false S mem σ hπ (by omega)
      (List.forall_mem_cons.2 ⟨covers _ line, fun B hB => covers _ (earlier (List.mem_map_of_mem hB))⟩) forced
    exact ih _ (List.mem_map_of_mem premise) π' hπ' forced

end Evaluation
end CircuitBounds

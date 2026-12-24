import FregeModP.SmallRank.Approximation
import FregeModP.SmallRank.Errors
/-!
# Steps 3 and 4: a refutation is an identity of low degree

Modulo the errors, each line follows from the earlier ones in a degree that depends only on the rules. One more
approximate gate for each line says that all lines so far are true. The differences of these gates telescope, so the
degree does not grow along the refutation.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset Submodule Formula Errors Classical
variable {p : ℕ} {Ω V : Type} {E : Equations p Ω}

def Rule.size (r : Rule p) : ℕ := r.conclusion.size + (r.premises.map Formula.size).sum

/-- The paper's R: a bound on the size of every rule, and on that of the scheme of the MOD_p axioms. -/
def System.ruleSize (F : System p) : ℕ := (F.map Rule.size).sum + 23

namespace Approximation

/-- The errors of all gates of the formula `A` are in `𝓔`. -/
def Covered (α : Approximation V Ω) (𝓔 : Errors E) (A : Formula p V) : Prop :=
  ∀ C ∈ A.subformulas, ∀ s, 𝓔.IsNor (α.has (!s) C) (α.inputs s (C.operands s))

/-- The clause `C` follows from the equations in degree `c`, as in the definition of an interpretation. -/
def Follows (α : Approximation V Ω) (E : Equations p Ω) (c : ℕ) (C : Clause V) : Prop :=
  1 ∈ E.I c ⊔ E.multiples c {indicator p (α.X l.1 · = l.2) | l ∈ C}

variable {α : Approximation V Ω} {𝓔 : Errors E} {A : Formula p V} {earlier : List (Formula p V)} {P : Ω → Bool}

theorem Covered.top (h : α.Covered 𝓔 A) (s : Bool) : 𝓔.IsNor (α.has (!s) A) (α.inputs s (A.operands s)) :=
  h A A.mem_subformulas_self s

variable [E.Filtered]

/-! ## Step 3: one line -/

/-- A clause is not false. Multiply its identity by "the clause is false": each literal becomes an error. -/
theorem clause_holds {c : ℕ} {C : Clause V} (covered : α.Covered 𝓔 A) (clause : A.IsClause C)
    (follows : α.Follows E c C) (hc : c ≤ 𝓔.Δ) : bit p (α.has false A) ∈ 𝓔.J 2 := by
  have gate := covered.top true
  rw [operands_true] at gate
  obtain ⟨test, htest, literals, hliterals, one⟩ := mem_sup.1 follows
  rw [← mul_one (bit p _), ← one, mul_add]
  refine add_mem ?_ (E.mul_multiples hliterals ?_)
  · exact mem_sup_left (E.mul_test gate.degree htest (by omega))
  · rintro h hh _ ⟨l, hl, rfl⟩
    have disjunct : literal l ∈ A.disjuncts := by
      rcases clause with ⟨rfl, -⟩ | clause
      exacts [absurd hl List.not_mem_nil, (clause _).2 (List.mem_map_of_mem hl)]
    have value : indicator p (α.X l.1 · = l.2) = bit p (α.has true (literal l : Formula p V)) :=
      indicator_congr fun ω => by obtain ⟨v, _ | _⟩ := l <;> simp [literal, has, hat]
    have := mul_mem_succ (E.mono_B hh hc) (forall_mem_inputs.1 gate.errors _ disjunct)
    exact mem_of_eq (mono this (by omega)) (by rw [value, Bool.not_true]; ring)

/-- The approximations obey the truth table of a formula `θ` of a rule. The degree depends on the size of `θ`, and not
on what is substituted in it. -/
theorem truth_tables (σ : ℕ → Formula p V) (θ : Formula p ℕ) (covered : α.Covered 𝓔 (θ.subst σ)) :
    𝓔.RulesOut (4 * θ.size) fun ω => α.hat (θ.subst σ) ω ≠ θ.eval fun i => α.hat (σ i) ω := by
  induction θ with
  | var | const => exact .impossible (by simp [subst, eval, hat])
  | not θ ih =>
    exact (ih fun C hC => covered C (by simp [subst, subformulas, hC])).mono (by simp [size])
      (by simp [subst, eval, hat])
  | or θ θ' ih ih' =>
    have left : α.Covered 𝓔 (θ.subst σ) := fun C hC => covered C (by simp [subst, subformulas, hC])
    have right : α.Covered 𝓔 (θ'.subst σ) := fun C hC => covered C (by simp [subst, subformulas, hC])
    have table := IsNor.truth_table (Z := α.has false ((θ.or θ').subst σ))
      (by simpa [subst, operands, inputs_append] using covered.top true) (left.top true) (right.top true)
    exact (table.or ((ih left).or (ih' right))).mono (by rw [size]; omega) (by simp only [has, eval]; grind)
  | and θ θ' ih ih' =>
    have left : α.Covered 𝓔 (θ.subst σ) := fun C hC => covered C (by simp [subst, subformulas, hC])
    have right : α.Covered 𝓔 (θ'.subst σ) := fun C hC => covered C (by simp [subst, subformulas, hC])
    have table := IsNor.truth_table (Z := α.has true ((θ.and θ').subst σ))
      (by simpa [subst, operands, inputs_append] using covered.top false) (left.top false) (right.top false)
    exact (table.or ((ih left).or (ih' right))).mono (by rw [size]; omega) (by simp only [has, eval]; grind)
  | mod r args ih =>
    have arguments := RulesOut.any fun θ hθ => ih θ hθ fun C hC =>
      covered C (by simpa [subst, subformulas] using .inr ⟨θ, hθ, hC⟩)
    refine arguments.mono (by rw [size]; omega) fun ω => ?_
    contrapose!
    intro same
    simp only [subst, eval, hat, List.map_map]
    rw [List.map_congr_left (f := (α.hat · ω) ∘ subst σ) same]

/-- The conclusion of a rule is not false while `P` says that the earlier lines are true. For where the truth tables
are obeyed and the premises are true, the conclusion is true by soundness. -/
theorem conclusion_holds (hP : 𝓔.IsNor P (α.inputs false earlier)) (covered : ∀ B ∈ earlier, α.Covered 𝓔 B)
    (σ : ℕ → Formula p V) (premises : List (Formula p ℕ)) (θ : Formula p ℕ) (covered' : α.Covered 𝓔 (θ.subst σ))
    (derived : premises.map (subst σ) ⊆ earlier)
    (sound : ∀ ω, (∀ B ∈ premises, B.eval fun i => α.hat (σ i) ω) → θ.eval fun i => α.hat (σ i) ω) :
    bit p (α.has false (θ.subst σ)) * bit p P ∈ 𝓔.J (6 * (θ.size + (premises.map size).sum) + 2) := by
  have degree {B} (h : α.Covered 𝓔 B) : bit p (α.has false B) * bit p P ∈ E.B (2 * 𝓔.Δ) :=
    E.mul_mem (h.top true).degree hP.degree (by omega)
  have premise (B) (hB : B ∈ premises) : 𝓔.RulesOut (6 * B.size) fun ω => P ω ∧ ¬B.eval fun i => α.hat (σ i) ω := by
    have line := derived (List.mem_map_of_mem hB)
    have error : 𝓔.RulesOut 2 fun ω => P ω ∧ α.hat (B.subst σ) ω = false :=
      ⟨_, mono (forall_mem_inputs.1 hP.errors _ line) (by omega), degree (covered _ line), by simp +contextual [has]⟩
    exact (error.or (truth_tables σ B (covered _ line))).mono (by have := B.size_pos; omega) (by grind)
  have := degree covered'
  rw [bit, bit, ← indicator_and] at this ⊢
  refine RulesOut.indicator_mem (((truth_tables σ θ covered').or (.any premise)).mono (by omega) fun ω => ?_) this
  have := sound ω
  simp only [has]
  grind

/-- A MOD_p axiom is treated like a rule, with its three MOD gates and its last argument as the variables. -/
theorem modAxiom_holds (hP : 𝓔.IsNor P (α.inputs false earlier)) (covered : ∀ B ∈ earlier, α.Covered 𝓔 B)
    (covered' : α.Covered 𝓔 A) (h : ModAxiom A) : bit p (α.has false A) * bit p P ∈ 𝓔.J (6 * 23 + 2) := by
  cases h with
  | zero => exact mem_of_eq (zero_mem _) (funext fun ω => by simp [has, hat])
  | nonzero r h => exact mem_of_eq (zero_mem _) (funext fun ω => by simp [has, hat, h.symm])
  | step r args A =>
    let σ (i : ℕ) := [mod r (args ++ [A]), mod r args, mod (r - 1) args].getD i A
    have := conclusion_holds hP covered σ [] (.iff (var 0) (.or (.and (var 1) (.not (var 3))) (.and (var 2) (var 3))))
      (by simpa [Formula.iff, subst, σ] using covered') (by simp)
      fun ω _ => by cases value : α.hat A ω <;> simp [Formula.iff, eval, hat, σ, value, eq_sub_iff_add_eq]
    simpa [Formula.iff, subst, size, σ] using this

variable {F : System p} {Φ : CNF V} {c : ℕ} (follows : ∀ C ∈ Φ, α.Follows E c C) (hc : c ≤ 𝓔.Δ)
include follows hc

/-- **One line (7.6).** A line is not false while `P` says that the earlier lines are true. -/
theorem line_holds {premises : List (Formula p V)} (hP : 𝓔.IsNor P (α.inputs false earlier))
    (covered : ∀ B ∈ earlier, α.Covered 𝓔 B) (covered' : α.Covered 𝓔 A)
    (infers : F.Infers (fun A => ∃ C ∈ Φ, A.IsClause C) premises A) (derived : premises ⊆ earlier) :
    bit p (α.has false A) * bit p P ∈ 𝓔.J (6 * F.ruleSize + 2) := by
  unfold System.ruleSize
  cases infers with
  | hypothesis h =>
    obtain ⟨C, hC, clause⟩ := h
    rw [mul_comm (bit p _)]
    exact mono (mul_mem_succ hP.degree (clause_holds covered' clause (follows C hC) hc)) (by omega)
  | modAxiom h => exact mono (modAxiom_holds hP covered covered' h) (by omega)
  | @rule r σ hr =>
    have := le_sum_map Rule.size hr
    rw [Rule.size] at this
    exact mono (conclusion_holds hP covered σ r.premises r.conclusion covered' derived fun _ => r.sound _) (by omega)

/-- **All lines (7.7).** A refutation puts 1 into J, in a degree that depends only on the rules. The function `P l`
approximates the conjunction of the lines `l`. -/
theorem one_mem {d : ℕ} {lines : List (Formula p V)} (refutation : F.Refutation Φ d lines)
    (covered : ∀ A ∈ lines, α.Covered 𝓔 A) (P : List (Formula p V) → Ω → Bool)
    (hP : ∀ l, l <:+ lines → 𝓔.IsNor (P l) (α.inputs false l)) : 1 ∈ 𝓔.J (6 * F.ruleSize + 2) := by
  obtain ⟨derivation, false_mem, -⟩ := refutation
  -- One line is the constant 0, so the last P is itself an error function.
  have last : bit p (P lines) ∈ 𝓔.J 0 :=
    mem_of_eq (forall_mem_inputs.1 (hP _ (List.suffix_refl _)).errors _ false_mem) (funext fun ω => by simp [has, hat])
  suffices 1 - bit p (P lines) ∈ 𝓔.J (6 * F.ruleSize + 2) from mem_of_eq (add_mem this (mono last (by omega))) (by ring)
  clear false_mem last
  induction derivation with
  | nil => simpa using (hP [] (by simp)).mul_one_sub (f := 1) (r := 6 * F.ruleSize + 1) (by simp [inputs])
  | @cons earlier _ A _ infers derived ih =>
    rw [List.forall_mem_cons] at covered
    have before := hP earlier (List.suffix_cons ..)
    have after := inputs_append (α := α) [A] earlier ▸ hP ([A] ++ earlier) (List.suffix_refl _)
    have line : 𝓔.IsNor (fun ω => !α.has false A ω) (α.inputs false [A]) := by
      simpa [inputs] using isNor_singleton (covered.1.top true).degree
    -- Up to errors, P_i = P_(i-1) (1 - a_i), and P_(i-1) a_i is zero.
    have conjunction := mono (r' := 6 * F.ruleSize + 2) (after.union line before) (by omega)
    have inference := line_holds follows hc before covered.2 covered.1 infers derived
    have so_far := ih covered.2 fun l h => hP l (h.trans (List.suffix_cons ..))
    exact mem_of_eq (sub_mem (add_mem so_far inference) conjunction) (by rw [bit_not, List.singleton_append]; ring)

end Approximation
end FregeModP

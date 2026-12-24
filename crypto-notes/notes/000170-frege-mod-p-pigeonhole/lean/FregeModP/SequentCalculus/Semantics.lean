import FregeModP.Definitions.SequentCalculus
import FregeModP.Background.Formulas
/-!
# The meaning of sequents, and soundness

Each rule is sound for a local reason: it needs only the truth table of one formula, or that the order of its
arguments does not matter (`Step.local_soundness`). This gives soundness here, and the simulation by a Frege system in
`Simulation.lean`.
-/
namespace FregeModP.SequentCalculus
open ProofSystems
variable {p d : ℕ} {V : Type}

namespace WideFormula

/-- Induction on formulas, which takes the arguments of a gate one at a time, as the rules do. -/
@[induction_eliminator]
theorem induction {P : WideFormula p V → Prop} (var : ∀ v, P (var v)) (not : ∀ A, P A → P (not A))
    (nil : ∀ g, P (gate g [])) (cons : ∀ g A l, P A → (∀ g, P (gate g l)) → P (gate g (A :: l)))
    (A : WideFormula p V) : P A :=
  WideFormula.rec (motive_2 := fun l => ∀ g, P (gate g l)) var not (fun g _ h => h g) nil
    (fun A l hA hl g => cons g A l hA hl) A

theorem depth_gate_le {g : Gate p} {l : List (WideFormula p V)} : (gate g l).depth ≤ d + 1 ↔ ∀ A ∈ l, A.depth ≤ d := by
  rw [depth, Nat.add_le_add_iff_right, foldr_max_le]

def eval (x : V → Bool) : WideFormula p V → Bool
  | var v => x v
  | not A => !A.eval x
  | gate .or l => (l.map (eval x)).any id
  | gate .and l => (l.map (eval x)).all id
  | gate (.mod r) l => ((l.map (eval x)).count true : ZMod p) = r

/-- The truth table: the value that a formula should have, given values `α` for its immediate parts. -/
def expected (α : WideFormula p V → Bool) : WideFormula p V → Bool
  | var v => α (var v)
  | not A => !α A
  | gate .or [] => false
  | gate .and [] => true
  | gate (.mod r) [] => r = 0
  | gate .or (A :: l) => α A || α (gate .or l)
  | gate .and (A :: l) => α A && α (gate .and l)
  | gate (.mod r) (A :: l) => if α A then α (gate (.mod (r - 1)) l) else α (gate (.mod r) l)

theorem eval_eq_expected (x : V → Bool) (A : WideFormula p V) : A.eval x = A.expected (eval x) := by
  obtain _ | _ | ⟨_ | _ | r, _ | ⟨A, l⟩⟩ := A
  case gate.mod.nil => simp [eval, expected, eq_comm]
  case gate.mod.cons => cases value : A.eval x <;> simp [eval, expected, value, eq_sub_iff_add_eq]
  all_goals simp [eval, expected]

theorem eval_perm (x : V → Bool) (g : Gate p) {l l' : List (WideFormula p V)} (h : l.Perm l') :
    (gate g l).eval x = (gate g l').eval x := by
  obtain _ | _ | r := g <;> simp only [eval]
  exacts [(h.map _).any_eq, (h.map _).all_eq, by rw [(h.map _).count_eq]]

end WideFormula

/-- A sequent is a clause whose variables are formulas: one on the left is false, or one on the right is true. -/
def clause (s : Sequent p V) : Clause (WideFormula p V) := s.1.map (·, false) ++ s.2.map (·, true)

def Valid (s : Sequent p V) : Prop := ∀ x, (clause s).Holds (WideFormula.eval x)

/-- The first formula on each side. A rule introduces no others. -/
def principal (s : Sequent p V) : Clause (WideFormula p V) := clause (s.1.take 1, s.2.take 1)

/-- If the two sides are one gate with its arguments in two orders, then they have the same value. -/
def IgnoresOrder (s : Sequent p V) (α : WideFormula p V → Bool) : Prop :=
  ∀ g l l', l.Perm l' → s = ([.gate g l], [.gate g l']) → α (.gate g l) = α (.gate g l')

variable {s : Sequent p V} {premises : List (Sequent p V)}

theorem mem_clause {a : Literal (WideFormula p V)} : a ∈ clause s ↔ if a.2 then a.1 ∈ s.2 else a.1 ∈ s.1 := by
  obtain ⟨A, _ | _⟩ := a <;> simp [clause]

theorem principal_subset (s : Sequent p V) : principal s ⊆ clause s :=
  (((List.take_sublist ..).map _).append ((List.take_sublist ..).map _)).subset

theorem length_principal (s : Sequent p V) : (principal s).length ≤ 2 := by
  simp only [principal, clause, List.length_append, List.length_map, List.length_take]
  omega

theorem Step.length_premises (step : Step premises s) : premises.length ≤ 2 := by cases step <;> simp

/-- Give the formulas any values `α` that obey the truth tables of the principal ones. If each premise holds for a
reason that the conclusion does not share, then the conclusion holds because of a principal formula. -/
theorem Step.local_soundness (step : Step premises s) (α : WideFormula p V → Bool)
    (tables : ∀ a ∈ principal s, α a.1 = a.1.expected α) (order : IgnoresOrder s α)
    (reasons : ∀ t ∈ premises, ∃ a ∈ clause t, a ∉ clause s ∧ α a.1 = a.2) : (principal s).Holds α := by
  cases step
  case reorder g l l' perm =>
    have same := order g l l' perm rfl
    cases value : α (.gate g l) <;> simp [principal, clause, Clause.Holds, value, ← same]
  all_goals
    clear order
    simp [principal, Clause.Holds, mem_clause, WideFormula.expected, -List.take_one] at tables reasons ⊢ <;> grind

theorem Step.valid (step : Step premises s) (valid : ∀ t ∈ premises, Valid t) : Valid s := by
  intro x
  by_contra fails
  obtain ⟨a, ha, holds⟩ := step.local_soundness _ (fun a _ => a.1.eval_eq_expected x)
    (fun g _ _ perm _ => WideFormula.eval_perm x g perm) fun t ht => (valid t ht x).imp fun a h =>
      ⟨h.1, fun shared => fails ⟨a, shared, h.2⟩, h.2⟩
  exact fails ⟨a, principal_subset s ha, holds⟩

theorem valid_singleton {A : WideFormula p V} : Valid ([], [A]) ↔ ∀ x, A.eval x = true := by
  simp [Valid, clause, Clause.Holds]

/-! ## The pigeonhole tautology -/

theorem depth_pigeonholeTautology (p n : ℕ) : (pigeonholeTautology p n).depth ≤ 3 := by
  simp only [pigeonholeTautology, WideFormula.depth_gate_le, WideFormula.depth.eq_1, WideFormula.depth.eq_2,
    List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap]
  simp

theorem eval_pigeonholeTautology (p n : ℕ) (x : Cell (n + 1) n → Bool) : (pigeonholeTautology p n).eval x = true := by
  suffices (∃ i, ∀ j, x (i, j) = false) ∨ ∃ j i k, k < i ∧ x (k, j) ∧ x (i, j) by
    simpa [pigeonholeTautology, WideFormula.eval] using this
  refine or_iff_not_imp_left.2 fun none => ?_
  choose hole sits using show ∀ i, ∃ j, x (i, j) = true by simpa using none
  obtain ⟨i, k, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt hole (by simp)
  rcases ne.lt_or_gt with lt | lt
  exacts [⟨hole i, k, i, lt, sits i, same ▸ sits k⟩, ⟨hole i, i, k, lt, same ▸ sits k, sits i⟩]

end FregeModP.SequentCalculus

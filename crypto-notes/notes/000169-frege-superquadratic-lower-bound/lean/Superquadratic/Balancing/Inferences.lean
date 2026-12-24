import Superquadratic.Balancing.Repeat
import Superquadratic.Balancing.Refutations
/-!
# Balancing a Frege refutation line by line

A rule reaches only a constant distance into its lines, and balancing commutes with each connective given O(1) equations.
So after balancing, an inference still follows from its premises and O(1) equations, which have O(r) atoms in all.
-/
namespace Superquadratic
open ProofSystems ProofSystems.Frege Expression
variable {V : Type} {r s : ℕ}

namespace Expression

/-- A formula, read as an expression without brackets. -/
def ofFormula : Formula V → Expression V
  | .var v => var v
  | .const c => const c
  | .not A => not (ofFormula A)
  | .and A B => and (ofFormula A) (ofFormula B)
  | .or A B => or (ofFormula A) (ofFormula B)
  | .imp A B => imp (ofFormula A) (ofFormula B)

@[simp] theorem level_ofFormula (A : Formula V) : (ofFormula A).level = 0 := by induction A <;> simp [ofFormula, *]

theorem size_ofFormula_le (A : Formula V) : (ofFormula A).size ≤ A.size := by
  induction A <;> simp [ofFormula, Formula.size] <;> omega

theorem fanIn_ofFormula_le (A : Formula V) : (ofFormula A).fanIn ≤ A.size := (fanIn_le_size _).trans (size_ofFormula_le A)

theorem eval_ofFormula (A : Formula V) (a : Atom V → Bool) : (ofFormula A).eval a = A.eval fun v => a (.var v) := by
  induction A <;> simp [ofFormula, Formula.eval, *]

theorem mem_atoms_ofFormula [DecidableEq V] (A : Formula V) (α : Atom V) :
    α ∈ (ofFormula A).atoms ↔ ∃ v ∈ A.vars, α = .var v := by
  induction A <;> simp [ofFormula, Formula.vars, or_and_right, exists_or, *]

end Expression

/-- The line A″: the formula A after s rounds of balancing. -/
def balancedLine (r s : ℕ) (A : Formula V) : Expression V := bal r s (ofFormula A)

/-- For A of constant size, O(1) equations imply A(F₁, …, Fₖ)″ ↔ A(F₁″, …, Fₖ″). -/
theorem balancedLine_subst (r_pos : 0 < r) (σ : ℕ → Formula V) (A : Formula ℕ) :
    ByEquations r s (5 ^ s * A.size) fun a =>
      (balancedLine r s (A.subst σ)).eval a = A.eval fun v => (balancedLine r s (σ v)).eval a := by
  unfold balancedLine
  induction A with
  | var v => exact .of_forall fun _ => rfl
  | const c => exact .of_forall fun a => congrArg (eval a) (Short.bal_eq (E := const c) (show 1 ≤ 10 * r by omega))
  | not A ih => exact ih.mono (Nat.mul_le_mul_left _ (Nat.le_succ _)) fun _ h => eval_bal_not.trans (congrArg _ h)
  | and A B ihA ihB =>
    have top := eval_bal_and (k := s) (t := s) (E := ofFormula (A.subst σ)) (F := ofFormula (B.subst σ)) r_pos
    exact ((top (by simp) (by simp)).and (ihA.and ihB)).mono (by simp only [Formula.size, mul_add]; omega)
      fun _ h => by simp [Formula.subst, ofFormula, Formula.eval, h]
  | or A B ihA ihB =>
    have top := eval_bal_and (k := s) (t := s) (E := (ofFormula (A.subst σ)).not) (F := (ofFormula (B.subst σ)).not) r_pos
    exact ((top (by simp) (by simp)).and (ihA.and ihB)).mono (by simp only [Formula.size, mul_add]; omega)
      fun _ h => by simp [Formula.subst, ofFormula, Formula.eval, eval_bal_not, h]
  | imp A B ihA ihB =>
    have top := eval_bal_and (k := s) (t := s) (E := ofFormula (A.subst σ)) (F := (ofFormula (B.subst σ)).not) r_pos
    exact ((top (by simp) (by simp)).and (ihA.and ihB)).mono (by simp only [Formula.size, mul_add]; omega)
      fun _ h => by simp [Formula.subst, ofFormula, Formula.eval, eval_bal_not, h]

/-- A bound on the number of equations that an inference by this rule needs. -/
def equationsNeeded (s : ℕ) (rule : Rule) : ℕ := ((rule.conclusion :: rule.premises).map (5 ^ s * ·.size)).sum

/-- As the rule is sound, the balanced premises imply the balanced conclusion. -/
theorem balancedLine_rule (r_pos : 0 < r) (rule : Rule) (σ : ℕ → Formula V) :
    ByEquations r s (equationsNeeded s rule) fun a =>
      (∀ E ∈ (rule.premises.map (.subst σ)).map (balancedLine r s), E.eval a = true) →
        (balancedLine r s (rule.conclusion.subst σ)).eval a = true := by
  refine (ByEquations.forall_mem (balancedLine_subst r_pos σ) _).mono le_rfl fun a commutes premises => ?_
  rw [commutes _ (.head _)]
  exact rule.sound _ fun A hA =>
    (commutes A (.tail _ hA)).symm.trans (premises _ (List.mem_map_of_mem (List.mem_map_of_mem hA)))

theorem level_balancedLine (A : Formula V) : (balancedLine r s A).level ≤ s := (level_bal _).trans (by simp)

theorem fanIn_balancedLine (r_pos : 0 < r) {A : Formula V} (h : A.size ≤ r ^ s) :
    (balancedLine r s A).fanIn ≤ (20 * s + 10) * r :=
  (fanIn_bal r_pos ((fanIn_ofFormula_le A).trans h)).trans (by linarith)

variable [DecidableEq V]

/-- The set Γ(L) of an inference: the atoms of the line, of its premises and of its equations. -/
theorem ByEquations.exists_atoms {premises : List (Expression V)} {L : Expression V} {n f : ℕ}
    (h : ByEquations r s n fun a => (∀ E ∈ premises, E.eval a = true) → L.eval a = true) (hf : 10 * r ≤ f)
    (small : ∀ E ∈ L :: premises, E.fanIn ≤ f ∧ E.level ≤ s) {earlier : Set (Expression V)}
    (available : ∀ E ∈ premises, E ∈ earlier) : ∃ Γ : Finset (Atom V),
      L.atoms ⊆ Γ ∧ Γ.card ≤ (premises.length + 1 + 2 * n) * f ∧ (∀ α ∈ Γ, α.level ≤ s) ∧ FollowsWithin Γ earlier L := by
  obtain ⟨equations, few, short, implies⟩ := h
  let involved := L :: premises ++ equations ++ equations.map .bracket
  have small : ∀ E ∈ involved, E.fanIn ≤ f ∧ E.level ≤ s := by
    simp only [involved, List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨small, fun G hG => ⟨(short G hG).1.trans hf, (short G hG).2.le⟩⟩,
      fun G hG => ⟨G.fanIn_pos.trans_le ((short G hG).1.trans hf), (short G hG).2⟩⟩
  have sub {E} (hE : E ∈ involved) : E.atoms ⊆ involved.toFinset.biUnion atoms :=
    Finset.subset_biUnion_of_mem _ (List.mem_toFinset.2 hE)
  refine ⟨_, sub (.head _), ?_, fun α hα => ?_, fun a lines brackets => implies a (fun G hG => ?_) fun E hE => ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ f fun E hE => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact E.card_atoms_le.trans (small E (List.mem_toFinset.1 hE)).1
    · exact (List.toFinset_card_le _).trans (by simp [involved]; omega)
  · obtain ⟨E, hE, hα⟩ := Finset.mem_biUnion.1 hα
    exact (level_le_of_mem_atoms hα).trans (small E (List.mem_toFinset.1 hE)).2
  · exact brackets G (sub (E := .bracket G) (by simp [involved, hG]) (by simp)) (sub (by simp [involved, hG]))
  · exact lines E (available E hE) (sub (by simp [involved, hE]))

/-- The formula is short, is implied by one constraint, and has only variables of that constraint. -/
def InitialFormula (constraints : List (Formula V)) (r : ℕ) (A : Formula V) : Prop :=
  A.size ≤ 10 * r ∧ ∃ C ∈ constraints, A.vars ⊆ C.vars ∧ ∀ x, C.eval x = true → A.eval x = true

theorem InitialFormula.balancedLine {constraints : List (Formula V)} {A : Formula V} (h : InitialFormula constraints r A) :
    (balancedLine r s A).Initial constraints := by
  obtain ⟨short, C, hC, vars, implied⟩ := h
  rw [Superquadratic.balancedLine, Short.bal_eq ((fanIn_ofFormula_le A).trans short)]
  exact ⟨C, hC, fun α hα => ((mem_atoms_ofFormula A α).1 hα).imp fun _ => .imp_left (vars ·),
    fun a holds => (eval_ofFormula A a).trans (implied _ holds)⟩

/-- In a derivation, which lists its newest line first, premises have larger numbers. -/
private theorem premises_later {Line : Type} {R : List Line → Line → Prop} {lines : List Line} (h : Derivation R lines) :
    ∀ i, ∃ premises, R premises (lines.get i) ∧ ∀ p ∈ premises, ∃ j, i < j ∧ lines.get j = p := by
  induction h with
  | nil => exact fun i => i.elim0
  | cons _ infers sub ih =>
    refine Fin.cases ⟨_, infers, fun p hp => ?_⟩ fun i => (ih i).imp fun _ => .imp_right fun later p hp => ?_
    · obtain ⟨j, hj⟩ := List.get_of_mem (sub hp)
      exact ⟨j.succ, j.succ_pos, hj⟩
    · obtain ⟨j, lt, hj⟩ := later p hp
      exact ⟨j.succ, Fin.succ_lt_succ_iff.2 lt, hj⟩

/-- A Frege derivation of 0 from initial formulas, with at most rˢ symbols in each line, becomes a balanced refutation
of fan-in O(r) that is larger by a constant factor. -/
theorem balance_refutation (F : System) (s : ℕ) : ∃ c, ∀ {V : Type} [DecidableEq V] {constraints lines : List (Formula V)}
    {r u : ℕ}, 0 < r → c * r ≤ u → Derivation (F.Infers (InitialFormula constraints r)) lines → .const false ∈ lines →
      (∀ A ∈ lines, A.size ≤ r ^ s) → ∃ π : BalancedRefutation constraints u s, π.size ≤ 5 ^ s * proofSize lines := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ rule ∈ F, rule.premises.length + 1 + 2 * equationsNeeded s rule ≤ c + 1 :=
    ⟨(F.map fun rule => rule.premises.length + 1 + 2 * equationsNeeded s rule).sum, fun rule h =>
      Nat.le_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h))⟩
  refine ⟨(c + 1) * (20 * s + 10), fun {V} _ {constraints lines r u} r_pos big derivation refutes short => ?_⟩
  rw [mul_assoc] at big
  have short_le : 10 * r ≤ (20 * s + 10) * r := Nat.mul_le_mul_right _ (by omega)
  have le_u : (20 * s + 10) * r ≤ u := (Nat.le_mul_of_pos_left _ c.succ_pos).trans big
  let line (i : Fin lines.length) := balancedLine r s (lines.get i.rev)
  have small (i) : (line i).fanIn ≤ (20 * s + 10) * r ∧ (line i).level ≤ s :=
    ⟨fanIn_balancedLine r_pos (short _ (lines.get_mem _)), level_balancedLine _⟩
  have balanced (i) : (line i).Balanced u s := by
    refine ⟨(small i).2, (small i).1.trans le_u, fun G hG => (ShortInside.bal r_pos ?_ G hG).trans (short_le.trans le_u)⟩
    exact fun _ h => absurd (level_lt_of_mem_enclosed h) (by simp)
  have inference (i) : ∃ Γ : Finset (Atom V), (line i).atoms ⊆ Γ ∧ Γ.card ≤ u ∧ (∀ α ∈ Γ, α.level ≤ s) ∧
      ((line i).Initial constraints ∨ FollowsWithin Γ {E | ∃ j < i, line j = E} (line i)) := by
    obtain ⟨premises, infers, later⟩ := premises_later derivation i.rev
    have earlier : ∀ E ∈ premises.map (balancedLine r s), ∃ j < i, line j = E := List.forall_mem_map.2 fun A hA => by
      obtain ⟨j, lt, rfl⟩ := later A hA
      exact ⟨j.rev, by rwa [← Fin.rev_lt_rev, Fin.rev_rev], by simp only [line, Fin.rev_rev]⟩
    have small_line := small i
    rw [show line i = balancedLine r s (lines.get i.rev) from rfl] at small_line ⊢
    generalize lines.get i.rev = A at infers small_line
    cases infers with
    | hypothesis initial =>
      exact ⟨_, subset_rfl, (card_atoms_le _).trans (small_line.1.trans le_u),
        fun α hα => (level_le_of_mem_atoms hα).trans small_line.2, .inl initial.balancedLine⟩
    | @rule rule σ mem =>
      obtain ⟨Γ, sub, card, level, follows⟩ := (balancedLine_rule r_pos rule σ).exists_atoms short_le
        (List.forall_mem_cons.2 ⟨small_line, fun E hE => (earlier E hE).elim fun j h => h.2 ▸ small j⟩)
        (earlier := {E | ∃ j < i, line j = E}) earlier
      rw [List.length_map, List.length_map] at card
      exact ⟨Γ, sub, card.trans ((Nat.mul_le_mul_right _ (hc rule mem)).trans big), level, .inr follows⟩
  choose Γ atoms_subset card_le level_le step using inference
  obtain ⟨last, is_false⟩ := List.get_of_mem refutes
  refine ⟨⟨lines.length, line, Γ, balanced, atoms_subset, card_le, level_le, step, last.rev, ?_⟩, ?_⟩
  · simp only [line, Fin.rev_rev, is_false]
    exact Short.bal_eq (E := const false) (show 1 ≤ 10 * r by omega)
  calc ∑ i, (line i).size ≤ ∑ i : Fin lines.length, 5 ^ s * (lines.get i.rev).size :=
        Finset.sum_le_sum fun i _ => (size_bal _).trans (Nat.mul_le_mul_left _ (size_ofFormula_le _))
    _ = ∑ i, 5 ^ s * (lines.get i).size := Equiv.sum_comp Fin.revPerm fun i => 5 ^ s * (lines.get i).size
    _ = 5 ^ s * proofSize lines := by rw [← Finset.mul_sum]; simp [proofSize]

end Superquadratic

import Shared.ProofSystems.FregeDepth
import Shared.ProofSystems.Frege.Basic
/-!
# Depth and subformulas

Substitution adds depths, a clause has depth at most 1, `alternations` is at most `depth`, and the number of distinct
subformulas of a proof is at most its size.
-/
namespace ProofSystems.Frege
variable {V W : Type}

namespace Formula

theorem depth_or_le (A B : Formula V) : (or A B).depth ≤ max A.depth B.depth + 1 := by
  simp only [depth]; split <;> split <;> omega

theorem depth_and_le (A B : Formula V) : (and A B).depth ≤ max A.depth B.depth + 1 := by
  simp only [depth]; split <;> split <;> omega

theorem depth_imp_le (A B : Formula V) : (imp A B).depth ≤ max A.depth B.depth + 1 := by
  simp only [depth]; split <;> omega

theorem le_depth_or (A B : Formula V) : max A.depth B.depth ≤ (or A B).depth := by
  simp only [depth]; split <;> split <;> omega

theorem le_depth_and (A B : Formula V) : max A.depth B.depth ≤ (and A B).depth := by
  simp only [depth]; split <;> split <;> omega

theorem le_depth_imp (A B : Formula V) : max A.depth B.depth ≤ (imp A B).depth := by
  simp only [depth]; split <;> omega

@[simp] theorem depth_literal (l : Literal V) : (literal l).depth = 0 := by rcases l with ⟨v, _ | _⟩ <;> rfl

/-- What an input adds to the depth of its gate does not grow if the input gets shallower and still continues the run. -/
private theorem input_le {run run' : Bool} {a a' d : Nat} (h : run = true → run' = true) (ha : a' ≤ a + d) :
    (if run' then a' else a' + 1) ≤ (if run then a else a + 1) + d := by
  cases run <;> cases run' <;> simp at h ⊢ <;> omega

private theorem gate_le {a b a' b' d : Nat} (ha : a' ≤ a + d) (hb : b' ≤ b + d) : max a' b' ≤ max a b + d := by omega

theorem depth_subst_le {σ : V → Formula W} {d : Nat} (h : ∀ v, (σ v).depth ≤ d) (A : Formula V) :
    (A.subst σ).depth ≤ A.depth + d := by
  have hor (A : Formula V) : A.isOr = true → (A.subst σ).isOr = true := by cases A <;> simp [isOr, subst]
  have hand (A : Formula V) : A.isAnd = true → (A.subst σ).isAnd = true := by cases A <;> simp [isAnd, subst]
  induction A with
  | var v => simpa [subst, depth] using h v
  | const => exact Nat.zero_le _
  | not A ih => exact ih
  | and A B ihA ihB => exact gate_le (input_le (hand A) ihA) (input_le (hand B) ihB)
  | or A B ihA ihB => exact gate_le (input_le (hor A) ihA) (input_le (hor B) ihB)
  | imp A B ihA ihB => exact gate_le (by omega) (input_le (hor B) ihB)

/-- However it is parenthesized, a disjunction is at most one level deeper than its disjuncts. -/
theorem depth_le_of_disjuncts {A : Formula V} {d : Nat} (h : ∀ B ∈ A.disjuncts, B.depth ≤ d) : A.depth ≤ d + 1 := by
  suffices (if A.isOr then A.depth else A.depth + 1) ≤ d + 1 by split at this <;> omega
  induction A with
  | or A B ihA ihB =>
    rw [disjuncts, List.forall_mem_append] at h
    exact Nat.max_le.2 ⟨ihA h.1, ihB h.2⟩
  | _ => have := h _ (.head _); split <;> omega

theorem depth_bigOr_le {Γ : List (Formula V)} {d : Nat} (h : ∀ A ∈ Γ, A.depth ≤ d) : (bigOr Γ).depth ≤ d + 1 := by
  suffices (if (bigOr Γ).isOr then (bigOr Γ).depth else (bigOr Γ).depth + 1) ≤ d + 1 by split at this <;> omega
  fun_induction bigOr Γ with
  | case1 => simp [isOr, depth]
  | case2 A => have := h A (.head _); split <;> omega
  | case3 A B Γ ih =>
    rw [List.forall_mem_cons] at h
    exact Nat.max_le.2 ⟨by have := h.1; split <;> omega, ih h.2⟩

theorem IsClause.depth_le {A : Formula V} {C : Clause V} (h : A.IsClause C) : A.depth ≤ 1 := by
  rcases h with ⟨-, rfl⟩ | h
  · exact Nat.zero_le _
  · refine depth_le_of_disjuncts fun B hB => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ((h B).1 hB)
    simp

/-! ## Moving the negations to the variables -/

theorem eval_pushNot (x : V → Bool) (A : Formula V) (sign : Bool) : (A.pushNot sign).eval x = (A.eval x == sign) := by
  induction A generalizing sign <;> cases sign <;> simp [pushNot, eval, literal, *]

theorem depth_pushNot_le (A : Formula V) (sign : Bool) : (A.pushNot sign).depth ≤ A.depth := by
  have hor (A : Formula V) : A.isOr = true → (A.pushNot true).isOr = true ∧ (A.pushNot false).isAnd = true := by
    cases A <;> simp [isOr, isAnd, pushNot]
  have hand (A : Formula V) : A.isAnd = true → (A.pushNot true).isAnd = true ∧ (A.pushNot false).isOr = true := by
    cases A <;> simp [isOr, isAnd, pushNot]
  induction A generalizing sign with
  | var | const => simp [pushNot, depth]
  | not A ih => exact ih _
  | and A B ihA ihB =>
    cases sign <;>
      exact gate_le (d := 0) (input_le (fun h => by simp only [hand A h]) (ihA _)) (input_le (fun h => by simp only [hand B h]) (ihB _))
  | or A B ihA ihB =>
    cases sign <;>
      exact gate_le (d := 0) (input_le (fun h => by simp only [hor A h]) (ihA _)) (input_le (fun h => by simp only [hor B h]) (ihB _))
  | imp A B ihA ihB =>
    cases sign <;>
      exact gate_le (d := 0) (input_le (run := false) (a := A.depth) (fun h => Bool.noConfusion h) (ihA _))
        (input_le (fun h => by simp only [hor B h]) (ihB _))

theorem alternations_le_depth (A : Formula V) : A.alternations ≤ A.depth := A.depth_pushNot_le true

/-! ## Subformulas -/

theorem mem_subformulas_self (A : Formula V) : A ∈ A.subformulas := by cases A <;> exact .head _

@[simp] theorem length_subformulas (A : Formula V) : A.subformulas.length = A.size := by
  induction A <;> simp_all [subformulas, size]

theorem subformulas_subset {A B : Formula V} (h : B ∈ A.subformulas) : B.subformulas ⊆ A.subformulas := by
  intro C hC
  induction A with
  | var | const => exact List.mem_singleton.1 h ▸ hC
  | not A ih => exact (List.mem_cons.1 h).elim (· ▸ hC) fun h => .tail _ (ih h)
  | and _ _ ih ih' | or _ _ ih ih' | imp _ _ ih ih' =>
    exact (List.mem_cons.1 h).elim (· ▸ hC) fun h => .tail _ (List.mem_append.2 ((List.mem_append.1 h).imp ih ih'))

theorem depth_le_of_mem_subformulas {A B : Formula V} (h : B ∈ A.subformulas) : B.depth ≤ A.depth := by
  induction A <;> simp only [subformulas] at h <;> grind [depth]

theorem disjuncts_subset_subformulas (A : Formula V) : A.disjuncts ⊆ A.subformulas := by
  intro B h
  induction A <;> simp only [subformulas, disjuncts] at * <;> grind

end Formula

private theorem length_eraseDups_le {α : Type} [BEq α] : ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => by simp
  | a :: l => by
    have := List.length_filter_le (fun b => !b == a) l
    have := length_eraseDups_le (l.filter fun b => !b == a)
    simp only [List.eraseDups_cons, List.length_cons]; omega
termination_by l => l.length
decreasing_by simp only [List.length_cons]; omega

theorem distinctSubformulas_le_proofSize [DecidableEq V] (lines : List (Formula V)) :
    distinctSubformulas lines ≤ proofSize lines :=
  Nat.le_trans (length_eraseDups_le _) (by simp [proofSize])

end ProofSystems.Frege

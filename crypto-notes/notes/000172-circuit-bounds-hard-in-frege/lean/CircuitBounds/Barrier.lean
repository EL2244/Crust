import CircuitBounds.Barrier.DepthReduction
import CircuitBounds.Barrier.FewInputs
import CircuitBounds.Barrier.OneSystem
/-!
# Where the method stops (Section 6)

Suppose that some Frege system has polynomial-size proofs of all tautologies. For a suitable `f`, a small part of Circuit_s(f)
is already unsatisfiable (`Barrier/FewInputs.lean`), and so has a refutation of size polynomial in `n + s`. This can be turned
into one of depth `O(d)` and size `2^O(d (n + s)^(1/d))` (`Barrier/DepthReduction.lean`), in any complete system
(`Barrier/OneSystem.lean`). That is the form of the lower bound in Theorem 1.1.
-/
namespace CircuitBounds
open ProofSystems Frege

namespace Barrier
variable {V : Type} {F : System} {Φ Ψ : CNF V} {lines : List (Formula V)}

/-- The formula `¬C₁ ∨ (¬C₂ ∨ ⋯ ∨ 0)`, which says that the clauses are not all true. -/
def denial : CNF V → Formula V
  | [] => .const false
  | C :: Φ => (Formula.ofClause C).not.or (denial Φ)

theorem over_denial : (denial Φ).Over [.not, .or, .const false] := by
  induction Φ with
  | nil => simp [denial, Formula.Over]
  | cons C Φ ih =>
    refine ⟨by simp, ⟨by simp, Formula.over_bigOr (by simp) (by simp) ?_⟩, ih⟩
    exact List.forall_mem_map.2 fun l _ => Formula.over_literal (by simp) l

theorem eval_denial (x : V → Bool) : (denial Φ).eval x = true ↔ ¬Φ.Holds x := by
  induction Φ with
  | nil => simp [denial, Formula.eval, CNF.Holds]
  | cons C Φ ih =>
    have := (Formula.isClause_ofClause C).eval_iff x
    simp only [denial, Formula.eval, CNF.Holds, List.forall_mem_cons] at ih ⊢
    grind

theorem size_denial_le {w : ℕ} (narrow : Φ.WidthAtMost w) : (denial Φ).size ≤ Φ.length * (3 * w + 3) + 1 := by
  induction Φ with
  | nil => exact Nat.le_add_left ..
  | cons C Φ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 narrow
    rw [denial, Formula.size, Formula.size, List.length_cons]
    linarith [ih rest, Formula.size_ofClause_le C]

def modusPonens : Rule := ⟨[.var 0, .or (.not (.var 0)) (.var 1)], .var 1, fun x => by simp +contextual [Formula.eval]⟩

/-- From a proof of the denial, detach the clauses one by one. -/
theorem refutation_of_denial (sub : Ψ ⊆ Φ)
    (derivation : Derivation (System.Infers (modusPonens :: F) fun A => ∃ C ∈ Φ, A.IsClause C) lines) (mem : denial Ψ ∈ lines) :
    ∃ new, System.Refutation (modusPonens :: F) Φ new ∧ proofSize new ≤ proofSize lines + (denial Ψ).size ^ 2 := by
  induction Ψ generalizing lines with
  | nil => exact ⟨lines, ⟨derivation, mem⟩, Nat.le_add_right ..⟩
  | cons C Ψ ih =>
    obtain ⟨first, rest⟩ := List.cons_subset.1 sub
    have clause := derivation.cons (.hypothesis ⟨C, first, Formula.isClause_ofClause C⟩) (List.nil_subset _)
    obtain ⟨new, refutation, size⟩ := ih (lines := denial Ψ :: .ofClause C :: lines) rest
      (clause.cons (.rule (r := modusPonens) (fun i => if i = 0 then .ofClause C else denial Ψ) (.head _))
        (List.cons_subset_cons _ (List.cons_subset.2 ⟨mem, List.nil_subset _⟩))) (.head _)
    rw [proofSize_cons, proofSize_cons] at size
    exact ⟨new, refutation, by rw [denial, Formula.size, Formula.size]; nlinarith⟩

/-- Short proofs of tautologies give short refutations, whatever the variables are called. -/
theorem short_refutations (bounded : PolynomiallyBounded F) : ∃ a : ℕ, ∀ {V : Type} [DecidableEq V] {Φ Ψ : CNF V} {S : ℕ},
    Ψ ⊆ Φ → ¬Ψ.Satisfiable → (denial Ψ).size ≤ S → 3 ≤ S →
    ∃ lines, System.Refutation (modusPonens :: F) Φ lines ∧ proofSize lines ≤ S ^ (a + 3) := by
  refine bounded.imp fun a proves V _ Φ Ψ S sub hard size three => ?_
  -- Number the variables, prove the denial, and restore the names.
  let number (v : V) : Formula ℕ := .var ((denial Ψ).vars.idxOf v)
  let name (i : ℕ) : Formula V := (denial Ψ).vars[i]?.elim (.const false) .var
  obtain ⟨lines, ⟨derivation, last⟩, short⟩ := proves ((denial Ψ).subst number)
      (over_denial.subst fun _ => trivial) fun x => by
    rw [Formula.eval_subst, eval_denial]
    exact fun holds => hard ⟨_, holds⟩
  have back : ((denial Ψ).subst number).subst name = denial Ψ := by
    rw [Formula.subst_subst]
    refine (Formula.subst_congr fun v mem => ?_).trans (Formula.subst_var _)
    simp [number, name, Formula.subst, List.idxOf_lt_length_of_mem mem]
  obtain ⟨new, refutation, total⟩ := refutation_of_denial (F := F) sub
    ((System.derivation_subst name derivation nofun).mono fun _ _ infers => by
      cases infers with
      | hypothesis clause => exact .hypothesis clause
      | rule σ mem => exact .rule σ (.tail _ mem)) (back ▸ List.mem_map_of_mem last)
  have numbered : ((denial Ψ).subst number).size ≤ S :=
    (Formula.size_subst_le (σ := number) Nat.one_pos (fun _ => le_rfl) _).trans (by omega)
  have named : proofSize (lines.map (.subst name)) ≤ proofSize lines := by
    have atom (i) : (name i).size ≤ 1 := by unfold name; cases (denial Ψ).vars[i]? <;> exact le_rfl
    rw [proofSize, List.map_map]
    exact List.sum_le_sum fun A _ => (Formula.size_subst_le Nat.one_pos atom A).trans_eq (mul_one _)
  have power {e} (le : e ≤ a + 2) : S ^ e ≤ S ^ (a + 2) := Nat.pow_le_pow_right (by omega) le
  have := (Nat.pow_le_pow_left numbered a).trans (power (by omega))
  have := (Nat.pow_le_pow_left size 2).trans (power (by omega))
  have := (Nat.lt_pow_self (n := a) (by omega)).trans_le (power (by omega))
  have : S ^ (a + 2) * 3 ≤ S ^ (a + 3) := Nat.mul_le_mul_left _ three
  exact ⟨new, refutation, by omega⟩

end Barrier

open Barrier in
/-- **If Frege is polynomially bounded, Theorem 1.1 is optimal up to the constant 25.** Let the number `n + s + 2` of
nodes be at most `t ^ d` and at most `2^(n/3)`. For some `f`, every complete system then has a refutation of depth `O(d)` and
size `2^O(dt)`. -/
theorem shallow_refutations {F G : System} {basis} (bounded : PolynomiallyBounded F) (complete : G.Complete basis)
    (zero : .const false ∈ basis) : ∃ C : ℕ, ∀ {n s t d : ℕ},
    0 < s → n + s + 2 ≤ t ^ d → (n + s + 2) ^ 3 ≤ 2 ^ n → ∃ (f : Input n → Bool) (lines : _),
      G.Refutation (circuitFormula s f) lines ∧ (∀ A ∈ lines, A.Over basis ∧ A.depth ≤ C * d) ∧
        proofSize lines ≤ 2 ^ (C * d * t) := by
  obtain ⟨a, refutes⟩ := short_refutations bounded
  obtain ⟨F', C, flatten⟩ := depth_reduction (modusPonens :: F)
  obtain ⟨c, simulates⟩ := complete_simulates complete zero F'
  refine ⟨c + 2 * (C * (11 * (a + 3))), fun {n s t d} pos root inputs => ?_⟩
  obtain ⟨f, Ψ, sub, hard, few, narrow⟩ := exists_small_unsatisfiable_part pos le_rfl inputs
  have three : 3 ≤ n + s + 2 := by omega
  generalize n + s + 2 = M at *
  have size : (denial Ψ).size ≤ M ^ 11 := calc
    _ ≤ Ψ.length * (3 * (M + 1) + 3) + 1 := size_denial_le narrow
    _ ≤ M ^ 8 * (3 * (M + 1) + 3) + M ^ 8 := by gcongr; exact Nat.pow_pos (by omega)
    _ ≤ M ^ 8 * (3 * 3 * M) := Nat.mul_le_mul_left _ (show 3 * (M + 1) + 3 + 1 ≤ _ by omega)
    _ ≤ M ^ 8 * (M * M * M) := by gcongr
    _ = _ := by ring
  obtain ⟨lines, refutation, short⟩ := refutes sub hard size (three.trans (Nat.le_self_pow (by omega) M))
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at root; omega)
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.zero_pow hd] at root; omega)
  obtain ⟨flat, refutation, depth, small⟩ := flatten (d := 11 * (a + 3) * d) ht (by positivity) refutation
    (short.trans (by rw [← pow_mul, pow_mul' t]; exact Nat.pow_le_pow_left root _))
  obtain ⟨new, refutation, within, total⟩ := simulates refutation fun A mem => A.alternations_le_depth.trans (depth A mem)
  rw [← mul_assoc C] at within small
  generalize C * (11 * (a + 3)) = D at *
  refine ⟨f, new, refutation, fun A mem => ⟨(within A mem).1, (within A mem).2.trans (by nlinarith)⟩, total.trans ?_⟩
  calc _ ≤ 2 ^ (c * d * t) * (2 ^ (D * d * t)) ^ 2 := Nat.mul_le_mul (c.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right two_pos (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right c (by positivity))))
        (Nat.pow_le_pow_left small 2)
    _ = _ := by ring

end CircuitBounds

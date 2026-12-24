import Mathlib
import Shared.ProofSystems.Derivation.Basic
import Superquadratic.Parameters
import Superquadratic.Definitions.Tautologies
import Superquadratic.Definitions.Denial
import Superquadratic.Balancing.Inferences
/-!
# Balancing the lines (Section 8)

A proof of τ is first continued to a derivation of 0 from the negations of the terms of τ. Undoing Tseitin's encoding makes
each of these a consequence of one constraint. Then every line is balanced.

The paper balances first and adds the lines about τ afterward. In the order used here they are ordinary inferences, by two
more rules, and need no separate treatment.
-/
namespace Superquadratic
open ProofSystems ProofSystems.Frege

/-- From ¬p and ¬q infer ¬(p ∨ q). -/
def neitherRule : Rule := ⟨[∼(.var 0), ∼(.var 1)], ∼(.var 0 ⋎ .var 1), by simp +contextual [Entails, Formula.eval]⟩

/-- From p and ¬p infer 0. -/
def absurdRule : Rule := ⟨[.var 0, ∼(.var 0)], .const false, by simp +contextual [Entails, Formula.eval]⟩

/-- The negation of a disjunction is derived from the negations of its disjuncts, one subformula at a time. -/
theorem derive_negation {F : System} (mem : neitherRule ∈ F) {Hyp : Formula ℕ → Prop} (A : Formula ℕ)
    (h : ∀ D ∈ A.disjuncts, Hyp ∼D) :
    ∃ lines, Derivation (F.Infers Hyp) lines ∧ ∼A ∈ lines ∧ proofSize lines ≤ 2 * A.size ^ 2 := by
  have single (D : Formula ℕ) (h : Hyp ∼D) :
      ∃ lines, Derivation (F.Infers Hyp) lines ∧ ∼D ∈ lines ∧ proofSize lines ≤ 2 * D.size ^ 2 :=
    ⟨[∼D], .cons .nil (.hypothesis h) (List.Subset.refl _), .head _, by
      have := D.size_pos
      simp only [proofSize_cons, proofSize_nil, Formula.size]
      nlinarith⟩
  induction A with
  | or A B ihA ihB =>
    obtain ⟨hA, hB⟩ := List.forall_mem_append.1 h
    obtain ⟨left, dA, memA, sizeA⟩ := ihA hA
    obtain ⟨right, dB, memB, sizeB⟩ := ihB hB
    have infers : F.Infers Hyp [∼A, ∼B] ∼(A ⋎ B) := .rule (fun v => if v = 0 then A else B) mem
    refine ⟨_, (dA.append dB).cons infers (by simp [memA, memB]), .head _, ?_⟩
    simp only [proofSize_cons, proofSize_append, Formula.size]
    nlinarith [Nat.zero_le (A.size * B.size)]
  | _ => exact single _ (h _ (.head _))

/-- A proof of a formula that denies the constraints gives a derivation of 0 from initial formulas. -/
theorem refutation_of_proof {V : Type} {F : System} {A : Formula ℕ} {constraints : List (Formula V)} {r : ℕ}
    {lines : List (Formula ℕ)} (denies : Denies A constraints r) (proof : F.Proof A lines) :
    ∃ lines', Derivation (System.Infers (neitherRule :: absurdRule :: F) (InitialFormula constraints r)) lines' ∧
      .const false ∈ lines' ∧ proofSize lines' ≤ (1 + (2 * A.size ^ 2 + proofSize lines)) * r := by
  obtain ⟨meaning, small, terms⟩ := denies
  have r_pos : 0 < r := (meaning 0).size_pos.trans_le (small 0)
  let F' : System := neitherRule :: absurdRule :: F
  let Hyp (B : Formula ℕ) := InitialFormula constraints r (B.subst meaning)
  obtain ⟨negation, derived, mem, size⟩ := derive_negation (F := F') (Hyp := Hyp) (.head _) A fun D hD => by
    obtain ⟨short, C, hC, vars, contradicts⟩ := terms D hD
    exact ⟨(Formula.size_subst_le r_pos small _).trans (Nat.mul_le_mul_right _ (show D.size + 1 ≤ 10 by omega)),
      C, hC, vars, fun x holds => by simp only [Formula.subst, Formula.eval, contradicts x holds, Bool.not_false]⟩
  have given : Derivation (F'.Infers Hyp) lines := proof.1.mono fun _ _ infers => by
    cases infers with
    | hypothesis none => exact none.elim
    | rule σ mem => exact .rule σ (.tail _ (.tail _ mem))
  have last : F'.Infers Hyp [A, ∼A] (.const false) := .rule (r := absurdRule) (fun _ => A) (.tail _ (.head _))
  have whole := (derived.append given).cons last (by simp [mem, proof.2])
  have grows (l : List (Formula ℕ)) : proofSize (l.map (.subst meaning)) ≤ proofSize l * r := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons B l ih =>
      rw [List.map_cons, proofSize_cons, proofSize_cons, add_mul]
      exact Nat.add_le_add (Formula.size_subst_le r_pos small B) ih
  refine ⟨_, System.derivation_subst meaning whole fun _ => id, .head _, (grows _).trans (Nat.mul_le_mul_right _ ?_)⟩
  simp only [proofSize_cons, proofSize_append, Formula.size]
  omega

/-- **Proposition 8.2.** A proof of size at most S gives a balanced refutation of size at most u S. -/
theorem balance_proof (F : System) : for_large_b ∀ (A : Formula ℕ) (lines : List (Formula ℕ)) (S : ℕ),
    Denies A constraints r → A.size ≤ N * r → F.Proof A lines → proofSize lines ≤ S →
    N ^ 2 * u ≤ S → S ≤ N ^ 2 * u ^ (κ / 8) → ∃ π : BalancedRefutation constraints u s, π.size ≤ u * S := by
  choose c balance using balance_refutation (neitherRule :: absurdRule :: F)
  filter_upwards [constant_le_r fun _ => c s, constant_le_r fun _ => 5 ^ s * 4, constant_le_r fun _ => 4, large_κ]
    with _ fan_in growth four_le hκ A lines S denies small proof short lower upper
  obtain ⟨refutation, derivation, refutes, size⟩ := refutation_of_proof denies proof
  have square : A.size ^ 2 ≤ S := (Nat.pow_le_pow_left small 2).trans ((mul_pow N r 2).trans_le lower)
  have : 0 < A.size ^ 2 := Nat.pow_pos A.size_pos
  have size : proofSize refutation ≤ 4 * S * r := size.trans (Nat.mul_le_mul_right _ (by omega))
  -- The refutation has at most rˢ symbols, so s rounds are enough.
  obtain ⟨π, hπ⟩ := balance s r_pos ((Nat.mul_le_mul_right r fan_in).trans u_eq.ge) derivation refutes fun _ mem =>
    (size_le_proofSize mem).trans <| calc _ ≤ r * (N ^ 2 * u ^ (κ / 8)) * r := size.trans (by gcongr)
      _ = u ^ (7 * κ * 2 + κ / 8 + 1) := by rw [pow_succ u, pow_add, pow_mul, ← N_eq, u_eq]; ring
      _ ≤ r ^ s := by rw [u, ← pow_mul]; exact Nat.pow_le_pow_right r_pos (by unfold s; omega)
  refine ⟨π, ?_⟩
  calc π.size ≤ 5 ^ s * (4 * S * r) := hπ.trans (Nat.mul_le_mul_left _ size)
    _ = 5 ^ s * 4 * r * S := by ring
    _ ≤ u * S := by rw [u_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ growth)

end Superquadratic

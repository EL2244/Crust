import OwnKey.Ideal.UnionBounds
import Shared.Cryptography.Ideal.Permutations
import Shared.Probability.Coupling

/-! # A uniform permutation, some of whose values are known

`Agrees π τ` says that π maps x to y for every pair (x, y) in the list τ. -/

noncomputable section
namespace OwnKey
open Cryptography Equiv Fintype Function

variable {X ι : Type} [Fintype X] {σ τ : List (X × X)}

/-- If two lists of pairs have no input and no output in common, then one permutation contains both at least as often
as two independent permutations contain one each. -/
theorem pr_agrees_mul_le (apart : ∀ a ∈ σ, ∀ b ∈ τ, a.1 ≠ b.1 ∧ a.2 ≠ b.2) :
    ((unif (Perm X)).pr fun π => Agrees π σ) * ((unif (Perm X)).pr fun π => Agrees π τ) ≤
      (unif (Perm X)).pr fun π => Agrees π σ ∧ Agrees π τ := by
  classical
  by_cases possible : (∃ π : Perm X, Agrees π σ) ∧ ∃ π : Perm X, Agrees π τ
  case neg =>
    exact (mul_eq_zero.2 ((not_and_or.1 possible).imp (fun never => Law.pr_eq_zero _ (not_exists.1 never))
      fun never => Law.pr_eq_zero _ (not_exists.1 never))).trans_le (Law.pr_nonneg ..)
  have agrees_iff (π : Perm X) (l : List (X × X)) : Agrees π l ↔ ∀ a : l.toFinset, π a.1.1 = a.1.2 := by simp [Agrees]
  have distinct {l : List (X × X)} : (∃ π : Perm X, Agrees π l) →
      Injective (fun a : l.toFinset => a.1.1) ∧ Injective fun a : l.toFinset => a.1.2 := fun ⟨π, agrees⟩ => by
    have both (a b : l.toFinset) : a.1.1 = b.1.1 ↔ a.1.2 = b.1.2 := by simp [← (agrees_iff π l).1 agrees]
    exact ⟨fun a b same => Subtype.ext (Prod.ext same ((both a b).1 same)),
      fun a b same => Subtype.ext (Prod.ext ((both a b).2 same) same)⟩
  obtain ⟨⟨in₁, out₁⟩, in₂, out₂⟩ := possible.imp distinct distinct
  have apart (a : σ.toFinset) (b : τ.toFinset) := apart a (List.mem_toFinset.1 a.2) b (List.mem_toFinset.1 b.2)
  have inputs := in₁.sumElim in₂ fun a b => (apart a b).1
  -- A list of j pairs has the probability 1/(N (N - 1) ⋯ (N - j + 1)).
  have together := pr_perm_forall_eq inputs (out₁.sumElim out₂ fun a b => (apart a b).2)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at together
  simp only [agrees_iff]
  rw [together, pr_perm_forall_eq in₁ out₁, pr_perm_forall_eq in₂ out₂, one_div_mul_one_div, ← Nat.cast_mul]
  refine one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.descFactorial_pos.2 (card_le_of_injective _ inputs)))
    (Nat.cast_le.2 ?_)
  rw [card_sum, ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right ..), Nat.add_sub_cancel_left, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (Nat.sub_le ..))

/-- Given some values of a uniform permutation, its values at a few other points are almost uniform. -/
theorem close_given_permutation [Nonempty X] [Fintype ι] (possible : Possible (law fun π : Perm X => ⇑π) τ) {x : ι → X}
    (distinct : Injective x) (fresh : ∀ a ∈ τ, ∀ i, x i ≠ a.1) :
    Close ((τ.length * card ι + card ι ^ 2) / card X)
      ((given (law fun π : Perm X => ⇑π) τ).map fun π i => π (x i)) (unif (ι → X)) := by
  -- The known values only make it more likely to get values that differ from them.
  have unconditioned := _root_.close_of_mass_ratio (real := (given (law fun π : Perm X => ⇑π) τ).map fun π i => π (x i))
    (ideal := law fun (π : Perm X) i => π (x i)) (bad := fun y => ∃ a ∈ τ, ∃ i, y i = a.2) le_rfl fun y _ new => by
      have together := pr_agrees_mul_le (σ := τ) (τ := Finset.univ.toList.map fun i => (x i, y i)) fun a known =>
        List.forall_mem_map.2 fun i _ => ⟨(fresh a known i).symm, fun same => new ⟨a, known, i, same.symm⟩⟩
      have values (π : Perm X) : Agrees π (Finset.univ.toList.map fun i => (x i, y i)) ↔ (fun i => π (x i)) = y := by
        simp only [Agrees, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, funext_iff]
      simp only [values] at together
      rw [sub_zero, one_mul, Law.mass_map (given ..), given, Law.pr_cond possible.pos]
      exact (le_div_iff₀' possible.pos).2 together
  have rare : ((unif (Perm X)).pr fun π => ∃ a ∈ τ, ∃ i, π (x i) = a.2) ≤ τ.length * (card ι * (1 / card X)) :=
    pr_exists_mem_list_le τ fun a => Law.pr_exists_le_card_mul_const _ fun i =>
      (pr_eq_of_unif (law_perm_apply (x i)) a.2).le
  have pairs : ((card ι).choose 2 / card X : ℝ) ≤ card ι ^ 2 / card X := by gcongr; exact_mod_cast Nat.choose_le_pow ..
  exact (unconditioned.trans (close_perm_comp distinct)).mono
    ((add_le_add (add_le_add le_rfl rare) pairs).trans_eq (by ring))

end OwnKey

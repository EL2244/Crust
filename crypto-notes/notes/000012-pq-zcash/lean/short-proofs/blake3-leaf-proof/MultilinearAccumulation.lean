import RoundErrors
import VerifierCompleteness
/-! Lemma 9(a): accumulating claims about one table. -/
open Finset Classical
namespace LeafProofGame
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {N n : ℕ}
  (R : Cube n → F) (υ : Fin N → Cube n → F) (y : Fin N → F)

/-- The accumulation of the claims <R, υ j> = y j. The prover wins if the check passes and the output claim is true. -/
noncomputable def accumulate : Game :=
  rnd Unit ((N - 1 : ℕ) : ℝ) fun _ ς => plain 1 (fun _ h => h) n (∑ j : Fin N, ς ^ (j : ℕ) * y j) fun ρ Γ =>
    .done (∃ y', y' * mle ρ (fun x => ∑ j : Fin N, ς ^ (j : ℕ) * υ j x) = Γ ∧ mle ρ R = y')

theorem batch_sum (ς : F) : ∑ x, R x * ∑ j : Fin N, ς ^ (j : ℕ) * υ j x = ∑ j : Fin N, ς ^ (j : ℕ) * ∑ x, R x * υ j x := by
  simp only [mul_sum, mul_left_comm (R _)]; exact sum_comm

/-- With a false input claim the game is doomed, for the round errors (N-1)/q and 2/q that it states. -/
theorem accumulate_doomed (h : ∃ j, ∑ x, R x * υ j x ≠ y j) : Doomed (accumulate R υ y) := by
  obtain ⟨j0, h0⟩ := h
  refine rnd_doomed fun _ => ⟨univ.filter fun ς => ∑ j : Fin N, ς ^ (j : ℕ) * (∑ x, R x * υ j x - y j) = 0, ?_, fun ς hς => ?_⟩
  · exact Nat.cast_le.2 <| pow_roots (fun j : Fin N => (j : ℕ)) Fin.val_injective (N - 1) (fun j => by have := j.2; omega)
      (fun j => ∑ x, R x * υ j x - y j) j0
      (sub_ne_zero.mpr h0) _ fun _ hx => (mem_filter.mp hx).2
  · refine plain_doomed {()} 1 le_rfl (fun _ => LinearMap.id) _ n (fun _ => R) _ _ _ (fun _ _ e => hς ?_)
      fun ρ Γ hne ⟨_, e, rfl⟩ => hne () (mem_singleton_self _) e
    rw [batch_sum] at e
    simpa only [mem_filter, mem_univ, true_and, mul_sub, sum_sub_distrib, sub_eq_zero, LinearMap.id_apply] using e

theorem accumulate_value (h : ∃ j, ∑ x, R x * υ j x ≠ y j) :
    val (accumulate R υ y) ≤ (n + 1 : ℕ) * ((max (N - 1) 2 : ℕ) / (Fintype.card F : ℝ)) := by
  refine val_le_rounds (by positivity) _ _ (fun a => not_doomed_of_accept a (accumulate_doomed R υ y h))
    ⟨?_, fun _ _ => plain_errs ?_ _ _ _ _ fun _ _ => trivial⟩
    ⟨Nat.succ_pos _, fun _ _ => by
      rw [show n + 1 - 1 = 0 + n by omega]; exact plain_rounds _ n _ _ fun _ _ => trivial⟩
  · gcongr; exact le_max_left _ _
  · rw [Nat.cast_one, mul_one]; gcongr; exact le_max_right _ _

/-- True input claims give a true output claim. -/
theorem accumulate_complete (h : ∀ j, ∑ x, R x * υ j x = y j) : 1 ≤ val (accumulate R υ y) :=
  ge_rnd () fun ς => plain_wins 1 LinearMap.id _ (fun _ y => ⟨y, rfl⟩) n R _ _ _
    ((batch_sum R υ ς).trans (by simp [h])) fun _ _ e => (if_pos ⟨_, e, rfl⟩).ge

#print axioms accumulate_doomed
#print axioms accumulate_value
#print axioms accumulate_complete
end LeafProofGame

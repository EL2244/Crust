import CipherToDecoding.Cycle.Sweeps

/-!
# The leftover terms cancel around the cycle

The solution selects, at each time, the masks for the true value of the piece. The masks of one time leave the term that
the time before it has prepared, so the sum over all times telescopes, first within each sweep and then over the sweeps.
-/

namespace CipherToDecoding.Sweeps
open Complexity Fintype Kronecker Matrix

variable {B F A Text : Type} [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F] [Inhabited F] [Fintype A]
  [DecidableEq A] [Bits Text] {J ℓ : ℕ} (O : Oblivious (Fin (J + 1) × B) Text A F) (Φ : Matrix (Key ℓ J B F) F F2)
  (x : Fin (J + 1) × B → F2) (text : Text)

/-- All the selections `X_τ` together. -/
def solution : Key ℓ J B F × F × A → F2 := fun ((p, h, v, a), q) =>
  if v = seen x p h then selected O Φ x text p h (a, q) else 0

/-- A sum over the support of the solution, time by time. -/
theorem sum_solution {M : Type} [AddCommMonoid M] (g : Key ℓ J B F × F × A → F2 → M) (zero : ∀ i, g i 0 = 0) :
    ∑ i, g i (solution O Φ x text i) =
      ∑ p : Fin (ℓ + 1), ∑ h : Fin (J + 1), ∑ r, g ((p, h, seen x p h, r.1), r.2) (selected O Φ x text p h r) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (seen x p h), Fintype.sum_prod_type]
  · simp only [solution, ite_true]
  · intro v ne
    simp only [solution, ite_eq_right ne, zero, Finset.sum_const_zero]

theorem solution_dotProduct (g : Key ℓ J B F × F × A → F2) : solution O Φ x text ⬝ᵥ g =
    ∑ p : Fin (ℓ + 1), ∑ h : Fin (J + 1), selected O Φ x text p h ⬝ᵥ fun r => g ((p, h, seen x p h, r.1), r.2) :=
  sum_solution O Φ x text (fun i b => b * g i) fun i => zero_mul (g i)

/-- At each time the solution is the tensor product of two stacks and a state of the program. -/
theorem weight_solution_le {W w : ℕ} (sparse : ∀ k, hammingNorm (Φ k) ≤ W)
    (light : ∀ t, hammingNorm (O.run x text t) ≤ w) :
    hammingNorm (solution O Φ x text) ≤ (ℓ + 1) * ((J + 1) * ((W + 1) ^ (J + 1) * ((W + 1) ^ (J + 1) * w))) := by
  have piles (p h) (hh : h ≤ J + 1) : hammingNorm (pile Φ x p h) ≤ (W + 1) ^ (J + 1) := by
    by_cases hp : p < ℓ + 1
    · exact weight_stack_le (fun _ _ => by rw [masks, dite_eq_left hp]; exact sparse _) hh
    · simp only [pile, masks, dite_eq_right hp, stack_one]
      exact (Weight.single_le _ _).trans (Nat.pow_pos W.succ_pos)
  have times (p : Fin (ℓ + 1)) (h : Fin (J + 1)) :
      hammingNorm (selected O Φ x text p h) ≤ (W + 1) ^ (J + 1) * ((W + 1) ^ (J + 1) * w) := by
    rw [selected, carried]
    exact weight_tensor_le (piles _ _ h.2.le) (weight_tensor_le (piles _ _ (Nat.sub_le _ _)) (light _))
  rw [hammingNorm_eq_sum, sum_solution O Φ x text (M := ℕ) (fun _ (b : F2) => if b = 0 then 0 else 1) (by simp)]
  simp only [← hammingNorm_eq_sum]
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun h _ => times p h).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, card_fin, smul_eq_mul, le_refl]

/-- At the last time both stacks are empty, so the constant coordinate of the program shows in the solution. -/
theorem solution_one (one : ∀ t, O.run x text t O.one = 1) : solution O Φ x text ⬝ᵥ (cycle O ℓ).one = 1 := by
  rw [solution_dotProduct, Fintype.sum_eq_single (Fin.last ℓ), Fintype.sum_eq_single 0, dotProduct,
    Fintype.sum_eq_single (default, default, O.one)]
  · have bottom : pile Φ x ℓ 0 = Pi.single default 1 := rfl
    simp only [selected, carried, tensor, Fin.val_last, Fin.val_zero, bottom, pile_last, one, Pi.single_eq_same,
      ite_true, mul_one]
  all_goals
    intro _ ne
    simp only [Prod.mk.eta, ite_eq_right ne, ite_true, dotProduct, mul_zero, Finset.sum_const_zero]

/-- Each leftover term occurs twice: once from the masks of its time, and once from what the time before has hidden. -/
theorem solution_cancels (output : O.run x text (ℓ + 1) ᵥ* O.out = pile Φ x 0 (J + 1)) :
    solution O Φ x text ᵥ* (Φ ⊗ₖ (1 : Matrix (F × A) (F × A) F2) + (cycle O ℓ).cancel Φ text) = 0 := by
  have time (p : Fin (ℓ + 1)) (h : Fin (J + 1)) :
      turn O ℓ p (h + 1) (leftover O Φ x text p (h + 1)) + turn O ℓ p h (leftover O Φ x text p h) =
        selected O Φ x text p h ᵥ* .of fun r =>
          (Φ ⊗ₖ (1 : Matrix (F × A) (F × A) F2) + (cycle O ℓ).cancel Φ text) ((p, h, seen x p h, r.1), r.2) := by
    rw [turn_succ, ← selected_masks, ← selected_advance, ← vecMul_map_rows (turn_add O ℓ p h), ← vecMul_add, masks,
      dite_eq_left p.2]
    rfl
  calc _ = ∑ p : Fin (ℓ + 1), ∑ h : Fin (J + 1),
        (turn O ℓ p (h + 1) (leftover O Φ x text p (h + 1)) + turn O ℓ p h (leftover O Φ x text p h)) := by
        funext r
        simp only [time, Finset.sum_apply]
        exact solution_dotProduct O Φ x text _
    _ = ∑ p : Fin (ℓ + 1),
        (leftover O Φ x text ((p + 1) % (ℓ + 1)) (J + 1) + leftover O Φ x text (p % (ℓ + 1)) (J + 1)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [telescope fun h => turn O ℓ p h (leftover O Φ x text p h), turn_succ, turn_leftover O Φ x text output p.2,
          Nat.mod_eq_of_lt p.2]
        exact add_comm _ _
    _ = 0 := by
        rw [telescope fun p => leftover O Φ x text (p % (ℓ + 1)) (J + 1), Nat.mod_self, Nat.zero_mod]
        exact ZModModule.add_self _

/-- **The cycle closes** if the program outputs the first stack. -/
theorem closes {W w : ℕ} (sparse : ∀ k, hammingNorm (Φ k) ≤ W) (light : ∀ t, hammingNorm (O.run x text t) ≤ w)
    (one : ∀ t, O.run x text t O.one = 1)
    (output : O.run x text (ℓ + 1) ᵥ* O.out = firstStack (fun name => Φ (0, name)) x (J + 1)) :
    (cycle O ℓ).Closes Φ text ((ℓ + 1) * ((J + 1) * ((W + 1) ^ (J + 1) * ((W + 1) ^ (J + 1) * w)))) := by
  refine ⟨solution O Φ x text, weight_solution_le O Φ x text sparse light, solution_one O Φ x text one,
    solution_cancels O Φ x text (output.trans ?_)⟩
  simp only [pile, masks, dite_eq_left ℓ.succ_pos]
  rfl

end CipherToDecoding.Sweeps

namespace CipherToDecoding
open Complexity Filter Fintype

/-- **Steps 1 and 3 of Proposition 11.1.** Every small program is run by a cycle of feasible size. The cycle closes,
with a solution of small weight, whenever the program outputs the first stack. -/
theorem SmallProgram.exists_cycle {B F Text : ℕ → Type} [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
    [∀ s, Nonempty (B s)] [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)] [∀ s, Inhabited (F s)] [Few F]
    [∀ s, Bits (Text s)] {J W : ℕ → ℕ} {f : ∀ s, (Fin (J s + 1) × B s → F2) × Text s → F s → F2} (h : SmallProgram f)
    (small_B : Small fun s => card (B s)) (small_J : Small J) (small_stack : Small fun s => (W s + 1) ^ (J s + 1)) :
    ∃ (ℓ w : ℕ → ℕ) (C : ∀ s, Cycle (Sweeps.Key (ℓ s) (J s) (B s) (F s)) (F s) (Text s)),
      Small ℓ ∧ Small w ∧ (Few fun s => (C s).Carried) ∧ ∀ᶠ s in atTop, ∀ Φ x text, (∀ k, hammingNorm (Φ k) ≤ W s) →
        f s (x, text) = firstStack (fun name => Φ (0, name)) x (J s + 1) → (C s).Closes (.of Φ) text (w s) := by
  obtain ⟨c, m, _, _, program⟩ := h
  -- one layer of the program takes `n` sweeps, since it reads every bit of the seed
  let n (s) := card (Fin (J s + 1) × B s) + 1
  have : Small n := by simp only [n, card_prod, card_fin]; small
  let w (s) := (c s * n s + 1) * ((J s + 1) * ((W s + 1) ^ (J s + 1) * ((W s + 1) ^ (J s + 1) * ((c s + 1) * n s))))
  let Good (s) (C : Cycle (Sweeps.Key (c s * n s) (J s) (B s) (F s)) (F s) (Text s)) :=
    card C.Carried ≤ card (F s) * ((m s + 1) * n s) ∧ ∀ Φ x text, (∀ k, hammingNorm (Φ k) ≤ W s) →
      f s (x, text) = firstStack (fun name => Φ (0, name)) x (J s + 1) → C.Closes (.of Φ) text (w s)
  have good : ∀ᶠ s in atTop, Good s (Classical.epsilon (Good s)) := program.mono fun s program => by
    obtain ⟨A, _, _, O, narrow, runs⟩ := program.oblivious
    refine Classical.epsilon_spec ⟨Sweeps.cycle O _, (card_prod _ _).trans_le (Nat.mul_le_mul_left _ narrow),
      fun Φ x text sparse correct => ?_⟩
    obtain ⟨light, one, output⟩ := runs x text
    exact Sweeps.closes O (.of Φ) x text sparse light one (output.trans correct)
  exact ⟨fun s => c s * n s, w, fun s => Classical.epsilon (Good s), by small, by simp only [w]; small,
    .of_card (.of_le (by feasible) (good.mono fun _ h => h.1)), good.mono fun _ h => h.2⟩

end CipherToDecoding

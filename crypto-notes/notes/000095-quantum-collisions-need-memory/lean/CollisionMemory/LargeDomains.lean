import CollisionMemory.Model.Outputs
import Shared.Quantum.Switching

/-!
# A huge domain is of no help (Proposition 6.18)

An algorithm cannot tell a random function from one whose positions have first been hashed down to `r` positions; this is
Zhandry's theorem on small ranges. The hash becomes part of the coins. A collision might now be only a collision of the
hash. To rule that out, we attach a random tag to each value, and count only the collisions with different tags.
-/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Finset
variable {X Y Tag E : Type} [Fintype X] [Fintype E] {T S D : ℕ} {G : (X → Y) → Ket E}

/-- The probability of outputting two positions with the same value and different tags. The algorithm does not see the tags. -/
def taggedSuccess (G : (X → Y) → Ket E) (out : E → X × X) (f : X → Y × Tag) : ℝ :=
  outcomeProb (G fun j => (f j).1) fun e => (f (out e).1).1 = (f (out e).2).1 ∧ (f (out e).1).2 ≠ (f (out e).2).2

theorem degreeIn_taggedSuccess (h : QueryState T D G) (out : E → X × X) :
    DegreeIn (fun f : X → Y × Tag => f) (2 * T + 2) (taggedSuccess G out) := by
  classical
  refine .sum fun e _ => ?_
  have test : DegreeIn (fun f : X → Y × Tag => f) 2 fun f =>
      if (f (out e).1).1 = (f (out e).2).1 ∧ (f (out e).1).2 ≠ (f (out e).2).2 then (1 : ℝ) else 0 :=
    .reads {(out e).1, (out e).2} card_le_two fun f g same => by
      have first : f (out e).1 = g (out e).1 := same _ (by simp)
      have second : f (out e).2 = g (out e).2 := same _ (by simp)
      simp only [first, second]
  refine (((h.substitute id fun _ (z : Y × Tag) => z.1).degreeIn.apply e).norm_sq.mul test).congr fun f => ?_
  beta_reduce
  split_ifs <;> simp

/-- The two tags are rarely equal. -/
theorem success_le_taggedSuccess [Fintype Tag] [Nonempty Tag] (out : E → X × X) (f : X → Y) (unit : IsState (G f)) :
    outcomeProb (G f) (fun e => IsCollision f (out e)) ≤
      (unif (X → Tag)).ex (fun tag => taggedSuccess G out fun j => (f j, tag j)) + 1 / Fintype.card Tag := by
  classical
  have differ {i j : X} (ne : i ≠ j) (c : ℝ) :
      (unif (X → Tag)).ex (fun tag => if tag i = tag j then 0 else c) = (1 - 1 / Fintype.card Tag) * c := by
    rw [unif_fun, Law.ex_pi_update _ i]
    simp only [Function.update_self, Function.update_of_ne ne.symm, Law.ex_ite, pr_unif_eq, Law.ex_const]
    ring
  have same : (unif (X → Tag)).ex (fun tag => taggedSuccess G out fun j => (f j, tag j)) =
      (1 - 1 / Fintype.card Tag) * outcomeProb (G f) fun e => IsCollision f (out e) := by
    simp only [taggedSuccess, outcomeProb, Law.ex_sum, mul_sum, IsCollision]
    refine sum_congr rfl fun e _ => ?_
    by_cases eq : (out e).1 = (out e).2
    · simp [eq]
    · rw [← differ eq]
      refine Law.ex_congr _ fun tag => ?_
      by_cases tags : tag (out e).1 = tag (out e).2 <;> simp [eq, tags]
  rw [same]
  linarith [mul_le_mul_of_nonneg_left (unit.outcomeProb_le_one fun e => IsCollision f (out e))
    (show (0 : ℝ) ≤ 1 / Fintype.card Tag by positivity)]

/-- A bound for `r` positions holds for any number of positions, up to `O(T³/r)`. -/
theorem collisionProb_le_of_positions [Fintype Y] [Nonempty Y] (r : ℕ) [NeZero r] {p₀ : ℝ}
    (few : ∀ A : Algorithm (Fin r) Y (Fin r × Fin r), A.Within T S → collisionProb A ≤ p₀)
    (A : Algorithm X Y (X × X)) (within : A.Within T S) : collisionProb A ≤ p₀ + 27 * (2 * T + 2) ^ 3 / r := by
  classical
  refine (Law.ex_comm (unif (X → Y)) A fun f (P : Program X Y (X × X)) => P.prob f (IsCollision f)).trans_le
    (Law.ex_le_const_support _ fun P hP => ?_)
  obtain ⟨E, _, G, out, state, prob⟩ := P.exists_queryState
  replace state := state.mono (within.1 P hP) (within.2 P hP)
  have tagged : (unif (X → Y)).ex (fun f => P.prob f (IsCollision f)) ≤
      (unif (X → Y × Fin r)).ex (taggedSuccess G out) + 1 / r := by
    have := (unif (X → Y)).ex_mono fun f => success_le_taggedSuccess (Tag := Fin r) out f (state.isState f)
    rw [Law.ex_add, Law.ex_const, Fintype.card_fin] at this
    rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm, ex_unif_pair]
    simp only [prob]
    exact this
  -- For a fixed hash `g`, this is an algorithm with `r` positions. Different tags force different hashes.
  have hashed (g : X → Fin r) : (unif (Fin r → Y × Fin r)).ex (fun F => taggedSuccess G out (F ∘ g)) ≤ p₀ := by
    obtain ⟨Q, queries, space, probQ⟩ :=
      (state.substitute g fun _ (y : Y) => y).exists_program fun e => (g (out e).1, g (out e).2)
    have only {Q'} (h : Q' ∈ (Law.pure Q).support) : Q' = Q := by simpa [Law.support_pure] using h
    refine le_trans ?_ (few (Law.pure Q) ⟨fun _ h => only h ▸ queries, fun _ h => only h ▸ space⟩)
    rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm, ex_unif_pair]
    refine Law.ex_mono _ fun F => Law.ex_le_const _ fun tag => le_trans ?_ (probQ F _).ge
    exact outcomeProb_mono _ fun e he => ⟨fun eq => he.2 (congrArg tag eq), he.1⟩
  have close := abs_ex_smallRange_sub_iid_le (R := Fin r) (unif (Y × Fin r)) (degreeIn_taggedSuccess state out)
    (fun _ => outcomeProb_nonneg _ _) fun _ => (state.isState _).outcomeProb_le_one _
  rw [← unif_fun, ← unif_fun, Nat.card_eq_fintype_card, Fintype.card_fin] at close
  push_cast at close
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have errors : (2 / 3 * ((2 * T + 2) * (2 * T + 2 + 1) * (2 * (2 * T + 2) + 1)) + 1 : ℝ) / r ≤ 27 * (2 * T + 2) ^ 3 / r :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg T0 2, pow_nonneg T0 3]) (Nat.cast_nonneg r)
  rw [add_div] at errors
  linarith [(abs_le.1 close).1, (unif (X → Fin r)).ex_le_const hashed]

theorem large_domains : LargeDomains := fun N T S _ p₀ _ few M A within => by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  simpa only [Nat.cast_pow] using collisionProb_le_of_positions (N ^ 2) few A within

end CollisionMemory

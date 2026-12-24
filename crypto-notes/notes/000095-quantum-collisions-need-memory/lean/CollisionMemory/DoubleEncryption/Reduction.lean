import CollisionMemory.Planting

/-!
# Double encryption is a planted collision (Proposition 8.1)

This is the reduction of Tessaro and Thiruvengadam. Put each key on one of two sides at random, and let the keys on the
second side encrypt by `ϖ E⁻¹` in place of `E`. An ideal cipher remains ideal, and independent of `ϖ`. But a collision
between keys on different sides makes `ϖ` their double encryption. Half of the planted collisions lie within one side. We
subtract their effect, which we get by running the attacker on the cipher itself.
-/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {X G : Type} [Fintype X] [DecidableEq X] [Group G] [Fintype G]

/-- The change of the cipher under a key on the given side. -/
def twist (ϖ : G) : Bool → G ≃ G
  | false => Equiv.refl G
  | true => Equiv.divLeft ϖ

variable (a : G → (X → G) → ℝ)

/-- The attacker `a`, with an independent random `ϖ`. -/
def plainAttack (E : X → G) : ℝ := (unif G).ex fun ϖ => a ϖ E

/-- The attacker `a`, on the cipher with the second side changed. -/
def twistedAttack (side : X → Bool) (E : X → G) : ℝ := (unif G).ex fun ϖ => a ϖ fun k => twist ϖ (side k) (E k)

/-- The attacker's gain when `ϖ` is encryption under the key `i` and then the key `j`. -/
def doubleGain (i j : X) : ℝ := (unif (X → G)).ex (fun E => a (E j * E i) E) - (unif (X → G)).ex (plainAttack a)

/-- Instead of computing `E j` from `ϖ` and `E i`, we may compute `ϖ` from `E j` and `E i`. -/
theorem ex_solve_for {i j : X} (ne : i ≠ j) (e : G → G ≃ G) :
    (unif G).ex (fun ϖ => (unif (X → G)).ex fun E => a ϖ (update E j ((e (E i)).symm ϖ))) =
      (unif (X → G)).ex fun E => a (e (E i) (E j)) E := by
  rw [Law.ex_comm]
  refine Eq.trans (Law.ex_congr _ fun E => ?_) (ex_redraw j _).symm
  rw [← ex_unif_equiv (e (E i))]
  simp only [Equiv.symm_apply_apply, update_self, update_of_ne ne]

theorem copyEffect_twistedAttack (side : X → Bool) {i j : X} (ne : i ≠ j) :
    copyEffect (twistedAttack a side) i j =
      if side i = side j then copyEffect (plainAttack a) i j
      else if side j then doubleGain a i j else doubleGain a j i := by
  have ideal : (unif (X → G)).ex (twistedAttack a side) = (unif (X → G)).ex (plainAttack a) := by
    unfold twistedAttack plainAttack
    rw [Law.ex_comm, Law.ex_comm (unif (X → G))]
    exact Law.ex_congr _ fun ϖ => ex_unif_equiv (Equiv.piCongrRight fun k => twist ϖ (side k)) (a ϖ)
  have planted : (unif (X → G)).ex (fun E => twistedAttack a side (update E j (E i))) = (unif G).ex fun ϖ =>
      (unif (X → G)).ex fun E => a ϖ (update E j (twist ϖ (side j) ((twist ϖ (side i)).symm (E i)))) := by
    unfold twistedAttack
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun ϖ => Eq.trans ?_ (ex_unif_equiv (Equiv.piCongrRight fun k => twist ϖ (side k)) _)
    refine Law.ex_congr _ fun E => congrArg (a ϖ) (funext fun k => ?_)
    change _ = update (fun k => twist ϖ (side k) (E k)) j
      (twist ϖ (side j) ((twist ϖ (side i)).symm (twist ϖ (side i) (E i)))) k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [copyEffect, ideal, planted]
  by_cases same : side i = side j
  · simp only [same, Equiv.apply_symm_apply, ite_true]
    rw [Law.ex_comm]
    rfl
  rw [ite_eq_right same]
  cases hi : side i <;> cases hj : side j
  · simp [hi, hj] at same
  · exact congrArg (· - _) (ex_solve_for a ne fun x => (Equiv.divRight x).symm)
  · exact congrArg (· - _) (ex_solve_for a ne Equiv.mulLeft)
  · simp [hi, hj] at same

/-- The total gain over the pairs of different keys, as the effect of a planted collision on two algorithms. -/
theorem sumPairs_doubleGain : sumPairs (doubleGain a) =
    2 * (unif (X → Bool)).ex (fun side => plantedEffect (twistedAttack a side)) - plantedEffect (plainAttack a) := by
  have mean (i j : X) (ne : i ≠ j) : (unif (X → Bool)).ex (fun side => copyEffect (twistedAttack a side) i j) =
      copyEffect (plainAttack a) i j / 2 + doubleGain a i j / 4 + doubleGain a j i / 4 := by
    rw [ex_redraw_two i j]
    refine Eq.trans (Law.ex_congr _ fun side => ?_) (Law.ex_const (unif (X → Bool)) _)
    simp [copyEffect_twistedAttack a _ ne, ex_unif_bool, ne]
    ring
  simp only [plantedEffect_eq_sumPairs]
  rw [ex_sumPairs, sumPairs_congr mean]
  simp only [sumPairs_eq, sum_add_distrib, ← sum_div]
  rw [sum_comm (f := fun i j => doubleGain a j i)]
  ring

end CollisionMemory

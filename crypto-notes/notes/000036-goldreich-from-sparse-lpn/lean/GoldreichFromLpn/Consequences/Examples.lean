import GoldreichFromLpn.Background.Samples
import GoldreichFromLpn.Consequences.DepthThree

/-!
# Outputs of the generator as random examples

Draw a uniform string. If its tuple has a repeated entry, label it 0. Otherwise replace the tuple by that of a sample,
and take the sample's label.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Function

variable {K l n : ℕ}

/-- The string `z`, with the tuple `a` written over its beginning. -/
def withTuple (z : Str n) (a : Fin K → Fin (2 ^ l)) : Str n := fun i =>
  if h : i.val < K * l then bin l (a (finProdFinEquiv.symm ⟨i, h⟩).1) (finProdFinEquiv.symm ⟨i, h⟩).2 else z i

variable (fits : K * l ≤ n)

theorem tupleOf_withTuple (z : Str n) (a : Fin K → Fin (2 ^ l)) : tupleOf fits (withTuple z a) = a :=
  funext fun j => (tupleOf_eq_iff fits).2 fun b => (dite_eq_left (finProdFinEquiv (j, b)).2).trans
    (congrArg (fun p : Fin K × Fin l => bin l (a p.1) p.2) (finProdFinEquiv.symm_apply_apply (j, b)))

theorem withTuple_withTuple (z : Str n) (a : Fin K → Fin (2 ^ l)) : withTuple (withTuple z a) (tupleOf fits z) = z := by
  ext i
  by_cases h : i.val < K * l
  · rw [withTuple, dite_eq_left h, ← (tupleOf_eq_iff fits).1 rfl, digitAt, Prod.mk.eta, Equiv.apply_symm_apply]
    rfl
  · rw [withTuple, dite_eq_right h, withTuple, dite_eq_right h]

/-- The example that is made from the sample `w` and the string `z`. -/
def toExample (w : Sample (2 ^ l) K) (z : Str n) : Str n × F2 :=
  if Injective (tupleOf fits z) then (withTuple z w.1, w.2) else (z, 0)

/-- A uniform string and a uniform tuple stay uniform if they exchange their tuples. -/
theorem ex_exchange (ψ : Str n → (Fin K → Fin (2 ^ l)) → ℝ) :
    ((unif _).ex fun z => (unif (Fin K → Fin (2 ^ l))).ex fun a => ψ (withTuple z a) (tupleOf fits z)) =
      (unif _).ex fun z => (unif _).ex fun a => ψ z a := by
  have twice : Involutive fun p : Str n × (Fin K → Fin (2 ^ l)) => (withTuple p.1 p.2, tupleOf fits p.1) := fun p => by
    simp only [withTuple_withTuple, tupleOf_withTuple]
  simpa only [ex_unif_pair] using ex_unif_comp (law_bijective twice.bijective) fun p => ψ p.1 p.2

/-- **An output of the generator gives a uniform example of `F_x`.** -/
theorem goldreichSample_toExample (le : K ≤ 2 ^ l) (P : Str K → F2) (x : Str (2 ^ l)) :
    ((goldreichSample P x).bind fun w => law (toExample fits w)) = law fun z => (z, target fits P x z) := by
  have pos := pr_unif_pos (exists_injective_tuple (ι := Fin K) (n := 2 ^ l) (by simpa using le))
  refine Law.ext' fun ψ => ?_
  simp only [goldreichSample, distinct, Law.ex_bind, Law.ex_map, ex_law]
  rw [Law.ex_comm]
  -- The strings whose tuples have no repeated entry are permuted among themselves, and the others stay as they are.
  let F (z : Str n) := ψ (z, target fits P x z)
  let moved (z : Str n) (a : Fin K → Fin (2 ^ l)) :=
    if Injective a then if Injective (tupleOf fits z) then F z else 0 else 0
  have change (z : Str n) : ((unif _).cond Injective).ex (fun a => ψ (toExample fits (a, P fun j => x (a j)) z)) =
      F z + ((unif (Fin K → Fin (2 ^ l))).ex (fun a => moved (withTuple z a) (tupleOf fits z)) -
        (unif _).ex (moved z)) / (unif (Fin K → Fin (2 ^ l))).pr Injective := by
    by_cases h : Injective (tupleOf fits z)
    · rw [Law.ex_ite _ Injective (if Injective (tupleOf fits z) then F z else 0), mul_zero, add_zero, ite_eq_left h, sub_div,
        mul_div_cancel_left₀ _ pos.ne', add_sub_cancel, Law.ex_cond pos]
      simp +contextual [moved, F, toExample, target, tupleOf_withTuple, h]
    · simp [moved, F, toExample, target, h]
  rw [Law.ex_congr _ change, Law.ex_add, Law.ex_div_const, Law.ex_sub, ex_exchange, sub_self, zero_div, add_zero]

/-- **A uniform sample gives an example whose label cannot be predicted,** unless its tuple has a repeated entry. -/
theorem pr_uniformSample_toExample_le (H : Str n → F2) :
    (((uniformSample (2 ^ l) K).bind fun w => law (toExample fits w)).pr fun p => H p.1 = p.2) ≤
      1 / 2 + K ^ 2 / (2 ^ l : ℕ) := by
  have repeated : ((unif (Str n)).pr fun z => ¬Injective (tupleOf fits z)) ≤ K ^ 2 / (2 ^ l : ℕ) := by
    have uniform := ex_exchange fits fun _ a => if ¬Injective a then 1 else 0
    simp only [Law.ex_const] at uniform
    rw [Law.pr_eq, uniform, ← Law.pr_eq]
    simpa using pr_not_injective (ι := Fin K) (α := Fin (2 ^ l))
  refine (Law.ex_comm (uniformSample (2 ^ l) K) (unif (Str n)) _).trans_le (le_trans ?_ (add_le_add le_rfl repeated))
  refine Law.ex_le_add_pr
    (φ := fun z => (uniformSample (2 ^ l) K).pr fun w => H (toExample fits w z).1 = (toExample fits w z).2) _
    one_half_pos.le (fun _ => Law.pr_le_one ..) fun z h => ?_
  simp [toExample, not_not.1 h, uniformSample, Law.pr_prod, eq_comm (a := H _), pr_unif_eq]

end GoldreichFromLpn

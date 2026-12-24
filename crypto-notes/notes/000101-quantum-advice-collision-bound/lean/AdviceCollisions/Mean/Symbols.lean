import AdviceCollisions.Amplitudes
import CollisionMemory.Clusters.Tiers

/-!
# Values and blanks as symbols in a linear order

A position that receives several values must not show a new one, since that could make a collision for free. The paper lets it
show `⊤`. We let it show the largest of them, because the estimates that we take from the memory paper are formalized for maxima.

There are `2N` symbols. The lower half are blanks, and the upper half are the `N` values. A position starts with a uniform blank
and receives each value `y` at the rate `log (1 + 1/y)`. It then ends with a uniform symbol.
-/

noncomputable section
namespace AdviceCollisions
open Finset CollisionMemory
variable {V : Type} [Fintype V]

variable (V) in
/-- `N` blanks, followed by the `N` values. -/
abbrev Symbol := Fin (Fintype.card V + Fintype.card V)

/-- The blanks are `symbol (.inl v)`, and the values are `symbol (.inr v)`. -/
def symbol : V ⊕ V ≃ Symbol V := ((Fintype.equivFin V).sumCongr (Fintype.equivFin V)).trans finSumFinEquiv

/-- What the algorithm sees of a symbol. -/
def shown (y : Symbol V) : Option V := (symbol.symm y).getRight?

theorem shown_eq_some {y : Symbol V} {v : V} : shown y = some v ↔ y = symbol (.inr v) := by
  rw [shown, Sum.getRight?_eq_some_iff, Equiv.symm_apply_eq]

variable [Nonempty V]

instance : Nonempty (Symbol V) := ⟨symbol (.inl (Classical.arbitrary V))⟩

variable (V) in
/-- The starting law of a position, and the rates at which it receives the symbols. -/
def symbols : Clusters (Symbol V) where
  rate y := if Fintype.card V ≤ y.val then Real.log (y.val + 1) - Real.log y.val else 0
  rate_nonneg y := by
    split_ifs with h
    exacts [sub_nonneg.2 (Real.log_le_log (Nat.cast_pos.2 (Fintype.card_pos.trans_le h)) (by linarith)), le_rfl]
  base := (unif (Symbol V)).cond fun y => y.val < Fintype.card V
  uniform a := by convert ends_uniform (Fintype.card_pos (α := V)) (Nat.le_add_right _ _) a

theorem rate_symbols_le (y : Symbol V) : (symbols V).rate y ≤ 1 / Fintype.card V := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  simp only [symbols]
  split_ifs with h
  · have le : (Fintype.card V : ℝ) ≤ y.val := Nat.cast_le.2 h
    refine (Real.log_sub_log_le (pos.trans_le le) (by linarith)).trans ?_
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le pos le
  · exact (one_div_pos.2 pos).le

/-- No position starts with a value. -/
theorem mass_base_value (v : V) : (symbols V).base.mass (symbol (.inr v)) = 0 := by
  have blanks : 0 < (unif (Symbol V)).pr fun y => y.val < Fintype.card V := by
    rw [pr_val_lt (Nat.le_add_right _ _) fun _ => Iff.rfl]
    exact div_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 (Nat.add_pos_left Fintype.card_pos _))
  rw [Law.mass, symbols, Law.pr_cond blanks, pr_val_lt (Nat.zero_le _) fun y => ?_, Nat.cast_zero, zero_div, zero_div]
  simp +contextual [symbol, Fin.ext_iff]
  omega

/-- A uniform symbol is blank with probability `1/2`. -/
theorem law_shown : law (shown (V := V)) = blankWith V (1 / 2) := Law.ext' fun φ => by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [ex_law, ex_blankWith (by norm_num) (by norm_num), ex_unif, ex_unif, ← symbol.sum_comp, Fintype.sum_sum_type]
  simp only [shown, Equiv.symm_apply_apply, Sum.getRight?_inl, Sum.getRight?_inr, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fin, Nat.cast_add]
  field_simp
  ring

end AdviceCollisions

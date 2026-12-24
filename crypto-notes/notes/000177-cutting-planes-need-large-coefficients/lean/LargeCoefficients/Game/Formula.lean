import LargeCoefficients.Game.Circuit
import LargeCoefficients.Formula.Size
/-! # The formula of the game, and its size -/
noncomputable section
namespace LargeCoefficients.Game
open ProofSystems Complexity NumberCircuit
variable (G : Game)

def Weight.equiv : G.Weight ≃ G.Turn × Fin G.L ⊕ Fin G.n × Fin G.L where
  toFun := fields
  invFun := Sum.elim (fun p => G.collected p.1 p.2) fun p => .finish p.1 p.2
  left_inv e := by cases e <;> rfl
  right_inv := by rintro (⟨_ | _, _⟩ | _) <;> rfl

instance : Fintype G.Weight := .ofEquiv _ (Weight.equiv G).symm

set_option synthInstance.maxSize 2000 in
instance : DecidableEq G.Gate := inferInstance

/-- The variables of the formula. -/
abbrev Variable := Var G.Weight G.Gate G.K

set_option synthInstance.maxSize 2000 in
instance : DecidableEq G.Variable := inferInstance

/-- The paper's `Ψ`: Max wins the first instance and loses the second, although the weights have only been raised. -/
def formula [NeZero G.n] [NeZero G.L] : CNF G.Variable := G.circuit.formula G.K (G.k + 2) G.T

theorem card_inner : Fintype.card G.Inner = 1 + G.w * G.n := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp [layer]

theorem card_weight : Fintype.card G.Weight = G.L + G.n * G.L ^ 2 + G.w * G.n ^ 2 * G.L ^ 2 + G.n * G.L := by
  simp only [Fintype.card_congr (Weight.equiv G), Fintype.card_sum, Fintype.card_prod, Fintype.card_option, card_inner,
    Fintype.card_fin]
  ring

theorem m_eq : G.m = Fintype.card G.Weight * (G.k + 2) := by
  rw [m, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]

theorem card_gate_le : Fintype.card G.Gate ≤ 3 * Fintype.card G.Weight := by
  simp only [Fintype.card_congr (Weight.equiv G), Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  obtain zero | pos := G.L.eq_zero_or_pos
  · simp [zero]
  · have := Nat.le_mul_of_pos_right (Fintype.card G.Inner * (G.L * G.n) + 1) pos
    omega

variable {G}

theorem K_le (h : G.w ≤ G.k) : G.K ≤ 2 * G.k + 5 := by
  have := Nat.clog_le_of_le_pow (G.w + 3).lt_two_pow_self.le
  rw [K]; omega

theorem volume_le [NeZero G.L] (h : G.w ≤ G.k) : volume G.Weight G.Gate G.K ≤ 15 * G.m := by
  have := G.card_gate_le
  have := K_le h
  have : 0 < Fintype.card G.Weight := Fintype.card_pos_iff.2 ⟨.start 0⟩
  calc _ ≤ 5 * Fintype.card G.Weight * (3 * (G.k + 2)) := Nat.mul_le_mul (by rw [Fintype.card_sum]; omega) (by omega)
    _ = _ := by rw [m_eq]; ring

variable [NeZero G.n] [NeZero G.L]

theorem width_formula : G.formula.WidthAtMost 4 := (small_formula ..).1

theorem m_le_length : G.m ≤ G.formula.length :=
  G.m_eq.trans_le ((Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans (le_length_formula _ G.K ..))

theorem length_le (h : G.w ≤ G.k) : G.formula.length ≤ 900 * G.m :=
  (small_formula ..).2.trans (by have := volume_le h; omega)

end LargeCoefficients.Game

import ShiftConjugacy.Obstruction.Computation
/-! The step of Kim and Roush has residue 1 modulo 2. The kernel runs the program of `Computation` on it. -/
namespace ShiftConjugacy

/-- The two matrices of Kim and Roush are RS and SR, for this R and the S below. -/
def kimRoushR : Matrix (Fin 7) (Fin 7) ℤ := tableMatrix 7 7
  [[2, 2, 2, 1, 3, 0, 0], [1, 2, 2, 1, 3, 0, 0], [1, 1, 2, 1, 3, 0, 0], [1, 1, 1, 1, 3, 0, 0],
   [0, 0, 0, 0, 0, 0, 1], [4, 5, 6, 3, 10, 0, 0], [4, 5, 6, 3, 0, 1, 0]]

def kimRoushS : Matrix (Fin 7) (Fin 7) ℤ := tableMatrix 7 7
  [[-1, 0, 1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]]

theorem residue_kimRoush : residue (kimRoushR * kimRoushS) (kimRoushS * kimRoushR) kimRoushR 2 = 1 := by
  rw [kimRoushR, kimRoushS, residue_eq_stepResidue, ← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff']
  decide +kernel

end ShiftConjugacy

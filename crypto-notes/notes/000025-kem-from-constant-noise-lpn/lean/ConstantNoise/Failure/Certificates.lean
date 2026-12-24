import ConstantNoise.Failure.Tables

/-!
# The ranges and the profiles

They were chosen numerically. The ranges are narrow where most of the sum comes from. The profiles are the minimal
tuples that are not admissible, with some neighbours merged where this costs little.
-/

noncomputable section
namespace ConstantNoise.Failure

/-- A bound in hundredths of 2^-120, in the form in which the kernel checks it. -/
theorem value_le {a : ℕ} (percent : ℕ) (h : Nat.ble (100 * a) (2 ^ 40 * percent) = true) : value a ≤ percent / 100 / 2 ^ 120 := by
  have le : (100 : ℝ) * a ≤ 2 ^ 40 * percent := by exact_mod_cast Nat.le_of_ble_eq_true h
  rw [value, one]
  push_cast
  linarith

/-- Runs of equally spaced edges, each given as (first edge, step down, number of edges). -/
def runs (l : List (ℕ × ℕ × ℕ)) : List ℕ := l.flatMap fun (top, step, count) => (List.range count).map (top - step * ·)

def threeLeading : Certificate where
  edges := runs [(768, 24, 3), (696, 8, 9), (624, 4, 12), (576, 2, 84), (408, 1, 144), (264, 8, 9), (192, 2, 12),
    (168, 4, 6), (144, 8, 6)]
  profiles :=
    [[0, 29], [1, 18], [3, 17], [5, 16], [7, 15], [9, 14], [11, 13], [12, 12], [13, 11], [14, 0]]

def twoLeading : Certificate where
  edges := runs [(864, 24, 3), (792, 12, 6), (720, 8, 12), (624, 6, 16), (528, 3, 16), (480, 2, 72), (336, 4, 6), (312, 12, 8)]
  profiles :=
    [[0, 0, 19], [0, 1, 11], [0, 2, 10], [0, 4, 9], [0, 7, 7], [0, 9, 0], [2, 0, 15], [2, 1, 10], [2, 2, 9],
     [2, 4, 7], [2, 7, 0], [3, 0, 14], [3, 1, 9], [4, 3, 8], [4, 6, 5], [5, 0, 13], [5, 2, 7], [5, 5, 6], [6, 0, 12],
     [6, 1, 8], [6, 4, 6], [6, 6, 4], [7, 1, 7], [7, 5, 3], [8, 0, 11], [8, 3, 5], [9, 0, 10], [9, 2, 5], [9, 4, 4],
     [9, 5, 2], [10, 0, 9], [10, 1, 6], [10, 5, 1], [11, 1, 5], [11, 3, 4], [11, 4, 3], [12, 0, 8], [12, 2, 4],
     [12, 4, 2], [13, 0, 7], [13, 1, 4], [13, 3, 3], [13, 4, 1], [14, 2, 3], [14, 3, 2], [15, 0, 6], [15, 1, 3],
     [15, 3, 1], [15, 5, 0], [16, 0, 5], [16, 2, 2], [17, 0, 4], [17, 1, 2], [17, 2, 1], [17, 3, 0], [18, 0, 3],
     [18, 1, 1], [19, 0, 0]]

def oneLeading : Certificate where
  edges := runs [(912, 24, 3), (840, 12, 22), (576, 6, 8), (528, 3, 24), (456, 6, 24), (312, 12, 4)]
  profiles :=
    [[0, 0, 0, 15], [0, 0, 1, 7], [0, 0, 2, 4], [0, 0, 6, 0], [0, 2, 0, 7], [0, 2, 1, 2], [0, 2, 2, 1], [0, 4, 0, 5],
     [0, 4, 1, 1], [0, 5, 4, 0], [0, 6, 0, 4], [0, 8, 0, 2], [0, 8, 2, 0], [0, 10, 0, 1], [0, 10, 1, 0],
     [0, 13, 0, 0], [2, 0, 0, 7], [2, 0, 1, 1], [2, 0, 4, 0], [2, 2, 0, 4], [2, 5, 0, 2], [2, 5, 2, 0], [2, 7, 0, 1],
     [2, 8, 1, 0], [3, 7, 1, 0], [4, 0, 0, 4], [5, 0, 0, 2], [5, 0, 2, 0], [5, 5, 0, 1], [5, 5, 1, 0], [7, 0, 0, 1],
     [7, 0, 1, 0], [7, 10, 0, 0], [12, 0, 0, 0]]

def noneLeading : Certificate where
  edges := runs [(960, 24, 3), (888, 12, 50)]
  profiles :=
    [[0, 0, 0, 0, 10], [0, 0, 0, 1, 5], [0, 0, 0, 2, 1], [0, 0, 0, 10, 0], [0, 0, 2, 0, 3], [0, 0, 2, 1, 1],
     [0, 0, 2, 2, 0], [0, 0, 4, 0, 1], [0, 0, 5, 1, 0], [0, 0, 9, 0, 0], [0, 2, 0, 0, 1], [0, 2, 0, 2, 0],
     [0, 2, 2, 1, 0], [0, 2, 5, 0, 0], [0, 4, 4, 0, 0], [0, 5, 0, 1, 0], [0, 5, 2, 0, 0], [0, 9, 0, 0, 0],
     [2, 0, 0, 0, 1], [2, 0, 0, 2, 0], [2, 0, 2, 1, 0], [2, 0, 5, 0, 0], [2, 2, 0, 1, 0], [2, 2, 2, 0, 0],
     [2, 5, 0, 0, 0], [4, 0, 2, 0, 0], [4, 2, 0, 0, 0], [5, 0, 0, 1, 0], [9, 0, 0, 0, 0]]

end ConstantNoise.Failure

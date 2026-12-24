import TowerProofs.CubeRootAgreement
/-! Fold and test arithmetic of the cube-root levels. -/
namespace Cube
/-- A level: n, D, A, points t, ground bits g (points) and w (folds), bound E for rs_cube, target T. -/
structure Lv where (n D A t g w E T : ℕ)
/-- rs_cube applies; lists are below 16; folds (E + 2 * 16) / 2^192 and points with merging keep T bits. -/
def Lv.ok (r : Lv) : Prop := (r.n + 1) * r.n ^ 3 + (r.E + 1) * (r.D * r.n ^ 2) < (r.E + 1) * r.A ^ 3 ∧
  r.n * r.A + 16 * (r.n * r.D) < 16 * r.A ^ 2 + r.n * r.D ∧ (r.E + 32) * 2 ^ r.T ≤ 2 ^ (192 + r.w) ∧
  ((r.A - 1) ^ r.t * 2 ^ 192 + (r.t + 1) * 16 * r.n ^ r.t) * 2 ^ r.T ≤ r.n ^ r.t * 2 ^ (192 + r.g) ∧ 132 ≤ r.T
instance (r : Lv) : Decidable r.ok := by unfold Lv.ok; infer_instance
/-- Pool, Seal, Big, Mid, history, service. -/
def rows : List Lv := [⟨1032192, 26367, 303991, 63, 21, 0, 36456671588060, 132⟩,
  ⟨360448, 1647, 59813, 44, 18, 0, 4327086622709, 132⟩,
  ⟨270336, 205, 24653, 33, 18, 0, 3245683867043, 132⟩,
  ⟨901120, 13055, 219676, 55, 21, 0, 4737078916195, 132⟩,
  ⟨200704, 1631, 40352, 49, 19, 0, 367603576997, 132⟩,
  ⟨147456, 203, 16404, 36, 18, 0, 1640979162275, 132⟩,
  ⟨516096, 204799, 379254, 252, 20, 0, 333804434734, 132⟩,
  ⟨524288, 12799, 152092, 64, 18, 0, 2880223185708, 132⟩,
  ⟨90112, 399, 14798, 44, 18, 0, 124624577711, 132⟩,
  ⟨131072, 20479, 70596, 128, 18, 0, 31179865883, 132⟩,
  ⟨56320, 639, 12656, 55, 14, 0, 34082998831, 132⟩,
  ⟨4980736, 106495, 1382557, 76, 20, 8, 761273064000, 160⟩,
  ⟨1802240, 8191, 298586, 55, 18, 8, 699446005552, 160⟩,
  ⟨376832, 511, 41718, 46, 15, 8, 475027750445, 160⟩,
  ⟨1998848, 30719, 496961, 61, 19, 0, 182229191337822, 140⟩,
  ⟨720896, 2047, 102084, 44, 16, 0, 11067418803731, 140⟩,
  ⟨278528, 127, 21438, 34, 15, 0, 23357867755032, 140⟩]
theorem rows_ok : rows.length = 17 ∧ ∀ r ∈ rows, r.ok := by decide +kernel
end Cube
#print axioms Cube.rows_ok

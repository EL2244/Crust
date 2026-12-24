import ThreeXors.Pads.Tree.SizesOfSegments

/-! # The tree (Construction 12.1)

The z^g coordinates are divided into segments, which Three XORs calls floors, and the segments into 2 (κ + 1) tiers. A
node descends through the tiers and selects one column in all but seven segments of each. Here the number
of columns of a segment is a fixed power of the size of everything below it. We take the power c + 1, so that c = 0 is
no exception. -/
noncomputable section
namespace NearLinearGoldreich.Scheme
open Filter Finset Pke Pke.Keys

/-- The number q of steps in a tier. -/
def steps (κ : ℕ) : ℕ := κ * (κ + 7) + 1
/-- The number R of segments. -/
def segments (κ : ℕ) : ℕ := 2 * (κ + 1) * (steps κ + 7)
/-- The number n_r of coordinates below the segment r. -/
def start (κ c ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => start κ c ℓ r + 24 * ℓ * ((ℓ + start κ c ℓ r) ^ (c + 1)) ^ κ

theorem start_mono (κ c ℓ : ℕ) : Monotone (start κ c ℓ) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- A constant number of segments take polynomially many coordinates. -/
theorem start_le_pow (κ c : ℕ) : ∀ r, ∃ e, ∀ ℓ, 25 ≤ ℓ → ℓ + start κ c ℓ r ≤ ℓ ^ e
  | 0 => ⟨1, fun ℓ _ => (pow_one ℓ).ge⟩
  | r + 1 => by
    obtain ⟨e, he⟩ := start_le_pow κ c r
    refine ⟨e + e * (c + 1) * κ + 1 + 1, fun ℓ hℓ => ?_⟩
    have pow {i j : ℕ} (h : i ≤ j) : ℓ ^ i ≤ ℓ ^ j := Nat.pow_le_pow_right (by omega) h
    have old := (he ℓ hℓ).trans (pow (show e ≤ e + e * (c + 1) * κ + 1 by omega))
    have new : ℓ * ((ℓ + start κ c ℓ r) ^ (c + 1)) ^ κ ≤ ℓ ^ (e + e * (c + 1) * κ + 1) := by
      refine (Nat.mul_le_mul_left ℓ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (he ℓ hℓ) _) _)).trans ?_
      rw [← pow_mul ℓ, ← pow_mul ℓ, ← pow_succ']
      exact pow (by omega)
    have := Nat.mul_le_mul_left (ℓ ^ (e + e * (c + 1) * κ + 1)) hℓ
    rw [start, mul_assoc 24, pow_succ ℓ (e + e * (c + 1) * κ + 1)]
    omega

/-- A scale z at which the segments fit into z^g coordinates, the tree has at most 2^(z⁴) nodes, and z ≥ m. -/
structure Scale (κ c g m : ℕ) : Type where
  z : ℕ
  κ_pos : 0 < κ
  large : m + 2 ≤ z
  room : start κ c (z ^ 6) (segments κ) ≤ z ^ g
  paths : (segments κ * z ^ g + 1) ^ segments κ ≤ 2 ^ z ^ 4

/-- For a suitable g, every large number is a scale. -/
theorem exists_scales {κ : ℕ} (hκ : 0 < κ) (c : ℕ) : ∃ g, 12 ≤ g ∧ ∀ m, ∀ᶠ z : ℕ in atTop, ∃ B : Scale κ c g m, B.z = z := by
  obtain ⟨e, he⟩ := start_le_pow κ c (segments κ)
  refine ⟨6 * e + 12, by omega, fun m => ?_⟩
  have paths (R g : ℕ) : ∀ᶠ z : ℕ in atTop, (R * z ^ g + 1) ^ R ≤ 2 ^ z ^ 4 := by growth
  filter_upwards [paths (segments κ) (6 * e + 12), eventually_ge_atTop (m + 2)] with z paths large
  refine ⟨⟨z, hκ, large, ?_, paths⟩, rfl⟩
  have := he (z ^ 6) (le_trans (by decide) (Nat.pow_le_pow_left (show 2 ≤ z by omega) 6))
  rw [← pow_mul] at this
  exact le_trans (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right (6 * e) 12))

namespace Scale
variable {κ c g m : ℕ} (B : Scale κ c g m)

theorem pos : 0 < B.z := by have := B.large; omega

theorem pow_le {i j : ℕ} (h : i ≤ j) : B.z ^ i ≤ B.z ^ j := Nat.pow_le_pow_right B.pos h

theorem le_pow {i : ℕ} (h : i ≠ 0) : m + 2 ≤ B.z ^ i := B.large.trans (Nat.le_self_pow h _)

theorem mul_le {k : ℕ} (h : k ≤ m) : k * B.z ^ 4 ≤ B.z ^ 6 :=
  (Nat.mul_le_mul_right _ (le_trans (by omega) (B.le_pow two_ne_zero))).trans_eq (pow_add B.z 2 4).symm

/-- The shape of the tree. -/
def tree : Shape where
  half := κ + 1
  h := 7
  steps := steps κ
  t := 1
  cols φ := (B.z ^ 6 + start κ c (B.z ^ 6) (φ.1 * (steps κ + 7) + φ.2)) ^ (c + 1)
  steps_pos := Nat.succ_pos _
  t_pos := one_pos
  t_le _ := Nat.pow_pos (Nat.add_pos_left (Nat.pow_pos B.pos) _)

/-- The segment of a coordinate. -/
def segment (x : Fin (B.z ^ g)) : B.tree.Floor := B.tree.floorOf κ.succ_pos (start κ c (B.z ^ 6)) x

/-- A segment has many columns, compared with the size of all segments below it. -/
theorem wide (φ : B.tree.Floor) : (B.z ^ 6 + #{x | B.tree.rank (B.segment x) < B.tree.rank φ}) ^ (c + 1) ≤ B.tree.cols φ :=
  Nat.pow_le_pow_left (Nat.add_le_add_left (B.tree.card_floorOf κ.succ_pos (start_mono ..) B.room φ).1 _) _

/-- A segment is so large that κ random columns of it still have many coordinates in common. -/
theorem big (φ : B.tree.Floor) : 24 * B.z ^ 6 * B.tree.cols φ ^ κ ≤ #{x | B.segment x = φ} :=
  Nat.le_of_add_le_add_left (B.tree.card_floorOf κ.succ_pos (start_mono κ c (B.z ^ 6)) B.room φ).2

theorem le_cols (φ : B.tree.Floor) : B.z ^ 6 ≤ B.tree.cols φ :=
  (Nat.le_add_right ..).trans (Nat.le_self_pow c.succ_ne_zero _)

theorem cols_le_card (φ : B.tree.Floor) : B.tree.cols φ ≤ #{x | B.segment x = φ} :=
  ((Nat.le_self_pow B.κ_pos.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos B.pos)))).trans (B.big φ)

theorem cols_le (φ : B.tree.Floor) : B.tree.cols φ ≤ B.z ^ g :=
  (B.cols_le_card φ).trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem short : 24 * B.z ^ 6 ≤ B.z ^ g :=
  have φ : B.tree.Floor := (⟨0, show 0 < 2 * (κ + 1) by omega⟩, ⟨0, show 0 < steps κ + 7 by omega⟩)
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (B.tree.t_le φ))).trans
    ((B.big φ).trans ((card_le_univ _).trans_eq (Fintype.card_fin _)))

theorem card_floor : Fintype.card B.tree.Floor = segments κ := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem segments_le : segments κ ≤ 2 ^ B.z ^ 4 :=
  le_trans ((Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos B.pos))).trans
    (Nat.le_self_pow (Nat.mul_pos (by omega) (by omega) : 0 < 2 * (κ + 1) * (steps κ + 7)).ne' _)) B.paths

theorem card_paths : (Fintype.card B.tree.Step + 1) ^ (2 * B.tree.half * B.tree.steps) ≤ 2 ^ B.z ^ 4 := by
  have step : Fintype.card B.tree.Step ≤ segments κ * B.z ^ g := by
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ (B.z ^ g) fun φ _ => ?_).trans (by rw [smul_eq_mul, card_univ, B.card_floor])
    rw [Fintype.card_finset_len, Fintype.card_fin]
    exact (Nat.choose_one_right _).trans_le (B.cols_le φ)
  exact ((Nat.pow_le_pow_left (Nat.succ_le_succ step) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.le_add_right (steps κ) 7)))).trans B.paths

/-- **Lemma 12.2.** There are at most 2^u nodes. The rest of that lemma holds for every shape, and is part of the
definitions `Shape.system` and `shapeLevels` of Three XORs. -/
theorem card_node : Fintype.card B.tree.Node ≤ 2 ^ B.z ^ 4 := Shape.card_node_le.trans B.card_paths

include B in
/-- Each segment at least squares the number of coordinates, so g is exponential in the number of segments. -/
theorem two_pow_segments_le (two : 2 ≤ κ) : 2 ^ segments κ ≤ g := by
  have one : 1 < B.z := by have := B.large; omega
  have square (r : ℕ) : (B.z ^ 6 + start κ c (B.z ^ 6) r) ^ 2 ≤ start κ c (B.z ^ 6) (r + 1) := by
    have pos : 0 < B.z ^ 6 + start κ c (B.z ^ 6) r := Nat.add_pos_left (Nat.pow_pos B.pos) _
    refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (show 0 < 24 by decide) (Nat.pow_pos B.pos))).trans (Nat.le_add_left ..))
    exact (Nat.pow_le_pow_right pos two).trans (Nat.pow_le_pow_left (Nat.le_self_pow c.succ_ne_zero _) κ)
  have grows (r : ℕ) : B.z ^ 2 ^ (r + 1) ≤ start κ c (B.z ^ 6) (r + 1) := by
    induction r with
    | zero => exact le_trans (Nat.pow_le_pow_left ((Nat.le_self_pow (by decide) _).trans (Nat.le_add_right ..)) 2) (square 0)
    | succ r ih =>
      rw [pow_succ 2, pow_mul]
      exact (Nat.pow_le_pow_left (ih.trans (Nat.le_add_left ..)) 2).trans (square (r + 1))
  obtain ⟨r, hr⟩ : ∃ r, segments κ = r + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (by omega) (by omega)).ne'
  exact (Nat.pow_le_pow_iff_right one).1 (le_trans (hr ▸ grows r) B.room)

end Scale
end NearLinearGoldreich.Scheme

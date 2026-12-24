import OneWayActions.LinearGroups.TwoSidedHash
import OneWayActions.LinearGroups.Thin
import OneWayActions.LinearGroups.RowTower

/-!
# A tower for special linear groups

The positions are the invertible `m × m` matrices, `SLₘ` acts on them by multiplication, and the hash is two-sided. Its
two kernels have dimension `2 u` at the bottom of the tower, and shrink to dimension `u` at the top. Since the hash is a
pair of linear hashes, the conditions of our variant of Definition 6.2 come from the linear tower, much as in
Section 8.1.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix MatrixGroups
open Matrix.SpecialLinearGroup (toGL)
open Fintype (card)

variable (E : Type) [Field E] [Fintype E] (m u : ℕ)

/-- Two independent linear hashes, on pairs of matrices. -/
abbrev pairTower : Tower (Matrix (Fin m) (Fin m) E × Matrix (Fin m) (Fin m) E) :=
  (rowTower E m (m - 2 * u) u).pair (rowTower E m (m - 2 * u) u)

variable {E m u} {j : ℕ}

theorem hash_pairTower_eq_iff (W : ((pairTower E m u).level j).Key) (z : GL (Fin m) E)
    (Z Z' : Matrix (Fin m) (Fin m) E) :
    ((pairTower E m u).level j).hash W (z.val, z⁻¹.valᵀ) = ((pairTower E m u).level j).hash W (Z, Z') ↔
      twoSided W z = (W.1 * Zᵀ, W.2 * Z'ᵀ) :=
  Prod.ext_iff.trans ((and_congr (hash_rowTower_eq_iff (u := u) _ _ _) (hash_rowTower_eq_iff (u := u) _ _ _)).trans
    Prod.mk_inj.symm)

/-- The class of a pair that does not come from an invertible matrix rarely contains one that does. -/
theorem pr_class_meets_le (Z : Matrix (Fin m) (Fin m) E × Matrix (Fin m) (Fin m) E)
    (outside : ∀ z : GL (Fin m) E, (z.val, z⁻¹.valᵀ) ≠ Z) :
    (((pairTower E m u).level j).keys.pr fun W => ∃ z : GL (Fin m) E,
      ((pairTower E m u).level j).hash W (z.val, z⁻¹.valᵀ) = ((pairTower E m u).level j).hash W Z) ≤ 100 / 2 ^ j := by
  have ne : Z.2ᵀ * Z.1 ≠ 1 := fun inverse => outside ⟨Z.1, Z.2ᵀ, mul_eq_one_comm.1 inverse, inverse⟩ rfl
  have bits : (2 : ℝ) ^ j ≤ card E ^ rowsAt E (m - 2 * u) j := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.pow_pos Fintype.card_pos)).trans (two_pow_le_pow_rowsAt E (m - 2 * u) j)
  have small := one_div_le_one_div_of_le (by positivity) bits
  refine (Law.pr_mono _ fun W => Exists.imp fun z => (hash_pairTower_eq_iff W z Z.1 Z.2).1).trans
    ((pr_looks_inverse_le ne).trans ((add_le_add small small).trans ?_))
  rw [← add_div]
  gcongr
  norm_num

variable (E m u) in
/-- **The tower for `SLₘ(E)`.** -/
@[reducible] def twoSidedTower : Tower (GL (Fin m) E) :=
  (pairTower E m u).restrict (fun z => (z.val, z⁻¹.valᵀ)) (fun _ _ eq => Units.ext (congrArg Prod.fst eq))
    fun _ _ => pr_class_meets_le

theorem hash_twoSidedTower_eq_iff (W : ((twoSidedTower E m u).level j).Key) (z z' : GL (Fin m) E) :
    ((twoSidedTower E m u).level j).hash W z = ((twoSidedTower E m u).level j).hash W z' ↔ twoSided W z = twoSided W z' :=
  hash_pairTower_eq_iff W z _ _

theorem height_twoSidedTower : (twoSidedTower E m u).height = Nat.log 2 (card E ^ u) := min_self _

/-! ## The four conditions on the action -/

/-- The special linear group multiplies an invertible matrix from the left. -/
scoped instance : MulAction SL(m, E) (GL (Fin m) E) := .compHom _ toGL

theorem invariant_twoSidedTower : (twoSidedTower E m u).Invariant SL(m, E) := fun _ W g z z' same =>
  (hash_twoSidedTower_eq_iff W (g * z) (g * z')).2 <| by
    rw [twoSided_mul, twoSided_mul, (hash_twoSidedTower_eq_iff W z z').1 same]

/-- A class is a coset of the large group `K`. -/
theorem hasLargeClasses_twoSidedTower (pos : 0 < u) (room : 2 * u ≤ m) {N : ℝ} (le : N ≤ card E ^ (u - 1)) :
    (twoSidedTower E m u).HasLargeClasses SL(m, E) (unif _) N := by
  intro j low W z _
  have rows := rowsAt_le (base := m - 2 * u) (low.trans_eq height_twoSidedTower)
  have stabilizer := Nat.card_congr <| Equiv.subtypeEquivRight fun g : SL(m, E) =>
    (hash_twoSidedTower_eq_iff W (g • z) z).trans (Eq.congr_left (twoSided_mul W g z))
  refine le.trans ?_
  rw [stabilizer]
  exact_mod_cast (Nat.pow_le_pow_right Fintype.card_pos (by omega)).trans (le_card_stabilizer (twoSided W z) (by omega))

/-- The orbit of a position is given by its determinant, and `K` changes that at will. -/
theorem mergesOrbits_twoSidedTower (pos : 0 < u) (room : 2 * u ≤ m) {N : ℝ} (positive : 0 < N) (le : N ≤ card E ^ (u - 1)) :
    (twoSidedTower E m u).MergesOrbits SL(m, E) (unif _) 1 (1 / N) := by
  intro j low
  have rows := rowsAt_le (base := m - 2 * u) (low.trans_eq height_twoSidedTower)
  have one : (1 : ℝ) ≤ card E := Nat.one_le_cast.2 Fintype.card_pos
  calc _ ≤ 0 + (twoMatrices E (rowsAt E (m - 2 * u) j) m).pr fun W => ¬HasEveryDeterminant W := by
        refine Law.ex_le_add_pr _ le_rfl (fun _ => Law.pr_le_one _ _) fun W every => (Law.pr_eq_zero _ fun z apart => ?_).le
        obtain ⟨g, same⟩ := exists_special_transporter W (not_not.1 every) (z.1 0) (z.2 0)
        exact apart ⟨g, Fin.forall_fin_one.2 ((hash_twoSidedTower_eq_iff W _ _).2 same)⟩
    _ ≤ card E ^ rowsAt E (m - 2 * u) j / card E ^ m := (zero_add _).trans_le (pr_missing_determinant_le (by omega))
    _ ≤ 1 / card E ^ (u - 1) := by
        rw [div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _), one_mul, ← pow_add]
        exact pow_le_pow_right₀ one (by omega)
    _ ≤ 1 / N := one_div_le_one_div_of_le positive le

/-- The condition (Universality) for a thin subgroup, with error 1/4. -/
theorem misses_twoSidedTower {H : Subgroup SL(m, E)} {N : ℕ} (thin : IsThin (H.map toGL) N)
    (six : 6 ≤ u) (wide : 8000 * u ≤ m) (small : 32 * N ≤ card E ^ (m - 2 * u)) : (twoSidedTower E m u).Misses H := by
  intro j _ low z z'
  have rows := rowsAt_le (base := m - 2 * u) (low.trans_eq height_twoSidedTower)
  have base : m - 2 * u ≤ rowsAt E (m - 2 * u) j := Nat.le_add_right _ _
  have rare := thin.pr_meets_le (ρ := rowsAt E (m - 2 * u) j) (k := m - rowsAt E (m - 2 * u) j) (z * z'⁻¹)
    (by omega) (by omega) (by omega) (small.trans (Nat.pow_le_pow_right Fintype.card_pos base))
  rw [← law_twoSided z', Law.pr_map] at rare
  refine le_trans (Law.pr_mono _ ?_) rare
  rintro W ⟨h, mem, same, ne⟩
  refine ⟨h, ⟨h, mem, rfl⟩, fun one => ne (mul_inv_eq_one.1 ((mul_assoc _ _ _).trans one)), (twoSided_eq_self _).1 ?_⟩
  rw [← twoSided_mul, ← mul_assoc, inv_mul_cancel_right]
  exact (hash_twoSidedTower_eq_iff W _ _).1 same

/-- Over a field with at least three elements, no orbit holds more than half of the positions. -/
theorem pr_orbit_le_half (three : 3 ≤ card E) (pos : 0 < m) (z : GL (Fin m) E) :
    ((unif (GL (Fin m) E)).pr fun z' => ∃ g : SL(m, E), g • z = z') ≤ 1 / 2 := by
  classical
  obtain ⟨t, ne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_units]; omega) (1 : Eˣ)
  have : NeZero m := .of_pos pos
  obtain ⟨τ, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin m) t
  set Orbit := fun z' => ∃ g : SL(m, E), g • z = z'
  have sameDet {z'} (h : Orbit z') : z'.det = z.det := by
    obtain ⟨g, rfl⟩ := h
    simp [MulAction.compHom_smul_def]
  have disjoint : (unif _).pr Orbit ≤ (unif _).pr fun z' => ¬Orbit (τ * z') := Law.pr_mono _ fun z' h h' =>
    ne (by simpa [sameDet h] using sameDet h')
  rw [pr_unif_comp (law_mul_left τ) fun z' => ¬Orbit z', Law.pr_not] at disjoint
  linarith

end OneWayActions.LinearGroups

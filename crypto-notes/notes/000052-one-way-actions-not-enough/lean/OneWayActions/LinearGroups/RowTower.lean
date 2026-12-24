import OneWayActions.LinearGroups.TwoSidedHash
import OneWayActions.Towers.Linear
import OneWayActions.Towers.Constructions
import OneWayActions.Actions.InQuotients

/-!
# The linear tower on matrices

Hash every row of a square matrix with one linear map, and let `GLₙ` multiply the matrix from the left. In the quotient,
a sample `(z, g z)` shows the effect of the secret on a few random vectors. If all the samples together show well under
`n` vectors, then these are linearly independent, and their images are arbitrary. This is case (c) in Section 7.2.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix MatrixGroups
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] (n base u : ℕ)

/-- The hash keeps `base` dimensions of each row at the bottom of this tower, and at most `u` more at the top. -/
@[reducible] def rowTower : Tower (Matrix (Fin n) (Fin n) F) :=
  ((linearTower F (Fin n) base (Nat.log 2 (card F ^ u))).tuples n).restrict Matrix.row (fun _ _ => id)
    fun _ _ z outside => (outside (of z) rfl).elim

/-- A uniform invertible matrix. -/
def invertible : Law (Matrix (Fin n) (Fin n) F) := law fun z : GL (Fin n) F => z.val

variable {F n base u} {j g t : ℕ}

theorem hash_rowTower_eq_iff (W : Matrix (Fin (rowsAt F base j)) (Fin n) F) (Z Z' : Matrix (Fin n) (Fin n) F) :
    ((rowTower F n base u).level j).hash W Z = ((rowTower F n base u).level j).hash W Z' ↔ W * Zᵀ = W * Z'ᵀ :=
  transpose_inj (A := W * Zᵀ) (B := W * Z'ᵀ)

theorem rowsAt_le (low : j ≤ Nat.log 2 (card F ^ u)) : rowsAt F base j ≤ base + u :=
  (rowsAt_le_iff F).2 (Nat.pow_le_of_le_log (Nat.pow_pos Fintype.card_pos).ne' low)

theorem invariant_rowTower : (rowTower F n base u).Invariant (GL (Fin n) F) := fun _ W g Z Z' same =>
  (hash_rowTower_eq_iff (u := u) W (g.val * Z) (g.val * Z')).2 <| by
    rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hash_rowTower_eq_iff (u := u) W Z Z').1 same]

/-- Many matrices fix the few vectors that the hash shows. -/
theorem hasLargeClasses_rowTower (room : u + g < n) {N : ℝ} (le : N ≤ 2 ^ g) :
    (rowTower F n 0 u).HasLargeClasses (GL (Fin n) F) (invertible F n) N := by
  intro j low (W : Matrix _ _ F) Z _
  have rows := rowsAt_le (base := 0) low
  -- They include the stabilizer of a two-sided key whose second half is zero, and we know that to be large.
  have keeps (γ : {γ : SL(n, F) // twoSided (W * Zᵀ, 0) γ = (W * Zᵀ, 0)}) : W * (γ.1.1 * Z)ᵀ = W * Zᵀ := by
    rw [transpose_mul, ← Matrix.mul_assoc]
    exact congrArg Prod.fst γ.2
  refine le.trans ?_
  norm_cast
  calc 2 ^ g ≤ card F ^ (n - rowsAt F 0 j - 1) :=
        (Nat.pow_le_pow_left Fintype.one_lt_card g).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    _ ≤ _ := le_card_stabilizer (W * Zᵀ, 0) (by omega)
    _ ≤ _ := Nat.card_le_card_of_injective (fun γ => ⟨γ.1.toGL, (hash_rowTower_eq_iff (u := u) W _ _).2 (keeps γ)⟩)
        fun _ _ eq => Subtype.ext (by simpa using eq)

/-- The vectors that the hash `W` shows of the positions `Z` are linearly independent. -/
def ShowsIndependent {ρ : ℕ} (W : Matrix (Fin ρ) (Fin n) F) (Z : Fin t → Matrix (Fin n) (Fin n) F) : Prop :=
  (stack fun i => W * (Z i)ᵀ).rank = card (Fin t × Fin ρ)

/-- For random positions they almost always are, since they are close to uniform. -/
theorem pr_not_showsIndependent_le {ρ : ℕ} {W : Matrix (Fin ρ) (Fin n) F} (full : W.rank = card (Fin ρ))
    (room : t * ρ + ρ + g ≤ n) : (((invertible F n).iid (Fin t)).pr fun Z => ¬ShowsIndependent W Z) ≤ (t + 1) / 2 ^ g := by
  have each : Close (1 / 2 ^ g) ((invertible F n).map fun Z => W * Zᵀ) (unif _) :=
    close_mul_unit_transpose full (by simp; omega)
  have all := (each.iid (Fin t)).pr_le fun A => (stack A).rank ≠ card (Fin t × Fin ρ)
  rw [Law.iid, Law.pi_map, ← unif_fun, pr_unif_equiv stack fun A => A.rank ≠ card (Fin t × Fin ρ), Fintype.card_fin] at all
  calc _ ≤ 1 / 2 ^ g + t * (1 / 2 ^ g : ℝ) := all.trans (add_le_add (pr_rank_ne_le (by simp; omega)) le_rfl)
    _ = _ := by ring

/-- An invertible matrix takes any independent vectors to any others. So two random tuples are rarely in different orbits
of the quotient. -/
theorem pr_different_orbits_le {ρ : ℕ} {W : Matrix (Fin ρ) (Fin n) F} (full : W.rank = card (Fin ρ))
    (room : t * ρ + ρ + g ≤ n) :
    ((((invertible F n).iid (Fin t)).prod ((invertible F n).iid (Fin t))).pr fun Z =>
      ¬∃ γ : GL (Fin n) F, ∀ i, W * (γ.val * Z.1 i)ᵀ = W * (Z.2 i)ᵀ) ≤ (t + 1) / 2 ^ g + (t + 1) / 2 ^ g := by
  have rare := pr_not_showsIndependent_le full room
  have given (Z : Fin t → Matrix (Fin n) (Fin n) F) (independent : ¬¬ShowsIndependent W Z) :
      (((invertible F n).iid (Fin t)).pr fun Z' => ¬∃ γ : GL (Fin n) F, ∀ i, W * (γ.val * Z i)ᵀ = W * (Z' i)ᵀ) ≤
        (t + 1) / 2 ^ g := by
    refine le_trans (Law.pr_mono _ ?_) rare
    intro Z' apart independent'
    obtain ⟨b, eq⟩ := exists_eq_mul_unit_of_rank_eq_height (not_not.1 independent) independent'
    refine apart ⟨transposeUnit b, fun i => ?_⟩
    rw [transpose_mul, ← Matrix.mul_assoc]
    exact funext fun a => (congrFun eq (i, a)).symm
  rw [Law.pr_prod]
  exact (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) given).trans (add_le_add le_rfl rare)

/-- **Many samples carry no information in the quotient,** as long as they show well under `n` vectors. -/
theorem mergesOrbits_rowTower (room : t * u + u + g ≤ n) {ε : ℝ} (le : (2 * t + 3) / 2 ^ g ≤ ε) :
    (rowTower F n 0 u).MergesOrbits (GL (Fin n) F) (invertible F n) t ε := by
  intro j low
  have rows : rowsAt F 0 j ≤ u := (rowsAt_le low).trans_eq (zero_add u)
  have total := Nat.mul_le_mul_left t rows
  calc _ ≤ (t + 1) / 2 ^ g + (t + 1) / 2 ^ g +
          (unif (Matrix (Fin (rowsAt F 0 j)) (Fin n) F)).pr fun W => W.rank ≠ card (Fin (rowsAt F 0 j)) := by
        refine Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun W full => ?_
        refine le_trans (Law.pr_mono _ ?_) (pr_different_orbits_le (not_not.1 full) (by omega))
        exact fun Z apart ⟨γ, same⟩ => apart ⟨γ, fun i => (hash_rowTower_eq_iff (u := u) W _ _).2 (same i)⟩
    _ ≤ (t + 1) / 2 ^ g + (t + 1) / 2 ^ g + 1 / 2 ^ g := add_le_add le_rfl (pr_rank_ne_le (by simp; omega))
    _ = (2 * t + 3) / 2 ^ g := by ring
    _ ≤ ε := le

end OneWayActions.LinearGroups

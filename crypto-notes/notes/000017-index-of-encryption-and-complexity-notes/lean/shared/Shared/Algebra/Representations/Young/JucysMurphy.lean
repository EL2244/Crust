import Shared.Algebra.Representations.Basic
import Shared.Algebra.Representations.Young.OrthogonalForm

/-! # Jucys-Murphy elements

In Young's orthogonal form they are diagonal, and their eigenvalues are the contents. -/

noncomputable section

open Finset Matrix Equiv StandardTableau

namespace UnitaryRep

open Young

variable {n : ℕ} {i j : Fin n} {μ : YoungDiagram} {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  (ρ : UnitaryRep (Perm (Fin n)) m)

/-- The Jucys-Murphy element: the sum of the transpositions of `j` with the points before it. -/
def jucysMurphy (j : Fin n) : Matrix m m ℂ := ∑ i with i < j, ρ (Equiv.swap i j)

theorem jucysMurphy_succ (h : i.val + 1 = j) :
    ρ.jucysMurphy j = ρ (Equiv.swap i j) + ρ (Equiv.swap i j) * ρ.jucysMurphy i * ρ (Equiv.swap i j) := by
  have : ({a | a < j} : Finset (Fin n)) = insert i ({a | a < i} : Finset (Fin n)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    omega
  rw [jucysMurphy, this, sum_insert (by simp), jucysMurphy, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (sum_congr rfl fun a ha => ?_)
  have := (mem_filter.1 ha).2
  rw [← map_mul ρ, ← map_mul ρ, swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm]

variable {ρ} in
theorem jucysMurphy_mul_of_mem_intertwiners {σ : UnitaryRep (Perm (Fin n)) l} {A : Matrix m l ℂ}
    (hA : A ∈ intertwiners σ ρ) (j : Fin n) : ρ.jucysMurphy j * A = A * σ.jucysMurphy j := by
  simp only [jucysMurphy, Matrix.sum_mul, Matrix.mul_sum, hA _]

/-- The sum of the transpositions of one point with any set of other points is conjugate to a Jucys-Murphy element. -/
theorem exists_sum_swap_eq_conj {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) : ∃ (g : Perm (Fin n)) (j : Fin n),
    j.val = #s ∧ ∑ x ∈ s, ρ (Equiv.swap a x) = ρ g * ρ.jucysMurphy j * (ρ g)ᴴ := by
  have hlt : #s < n := by simpa using card_lt_univ_of_notMem ha
  have hcard : #{i : Fin n | i < ⟨#s, hlt⟩} = #s :=
    (congrArg Finset.card (by ext; simp)).trans (Fin.card_Iio (⟨#s, hlt⟩ : Fin n))
  generalize hj : (⟨#s, hlt⟩ : Fin n) = j at hcard
  obtain ⟨e, hs⟩ := Perm.exists_map_finset_eq _ _ hcard
  have he (i) : e i ∈ s ↔ i < j := by simp [← hs]
  clear hs
  have hej : e j ∉ s := fun h => ((he j).1 h).false
  refine ⟨Equiv.swap (e j) a * e, j, by rw [← hj], ?_⟩
  rw [jucysMurphy, Matrix.mul_sum, Matrix.sum_mul]
  refine (sum_equiv (Equiv.swap (e j) a * e) (fun i => ?_) fun i _ => ?_).symm
  · simp only [mem_filter, mem_univ, true_and, ← he, Perm.mul_apply, swap_apply_def]
    split_ifs with h h' <;> simp only [*, lt_irrefl]
  · rw [← apply_inv, ← map_mul ρ, ← map_mul ρ, ← swap_apply_apply, Perm.mul_apply _ e j, swap_apply_left, Equiv.swap_comm]

theorem young_jucysMurphy (j : Fin n) : (young n).jucysMurphy j = diagonal fun T => (T.content j : ℂ) := by
  induction hk : j.val generalizing j with
  | zero =>
    have (T : StandardTableau n) : T.content j = 0 := by
      obtain ⟨i, hi, he⟩ := T.exists_le j (0, 0) ⟨Nat.zero_le _, Nat.zero_le _⟩
      obtain rfl : i = j := by omega
      simp [content_eq, he]
    simp [jucysMurphy, Fin.lt_def, hk, this]
  | succ k ih =>
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val = k := ⟨⟨k, by omega⟩, rfl⟩
    rw [jucysMurphy_succ _ hk.symm, ih i rfl, young_swap hk.symm]
    refine matrix_ext fun f T => ?_
    have hd (f : (Fin n → ℤ) → ℂ) : diagonal (fun T : StandardTableau n => (T.content i : ℂ)) *ᵥ (fun T => f T.content) =
        fun T => (fun c => c i * f c) T.content := funext (mulVec_diagonal _ _)
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, swapMatrix_mulVec hk.symm, hd,
      swapMatrix_mulVec hk.symm fun c => c i * act i j f c, mulVec_diagonal]
    have hx := stay_mul (T.content_ne (i := i) (j := j) (by omega) (by omega))
    simp only [Pi.add_apply, act, comp_swap_swap, Function.comp_apply, swap_apply_left, swap_apply_right]
    generalize T.content = c at hx ⊢
    rw [stay_comm (c i) (c j), move_comm (c i) (c j)]
    linear_combination c j * f c * move_sq (c i) (c j) -
      (stay (c i) (c j) * f c + move (c i) (c j) * f (c ∘ Equiv.swap i j)) * hx

/-- **The eigenvalues of the Jucys-Murphy elements are the contents.** -/
theorem specht_jucysMurphy (j : Fin n) : (specht n μ).jucysMurphy j = diagonal fun T => (T.1.content j : ℂ) := by
  ext T S
  simpa [jucysMurphy, Matrix.sum_apply, specht_apply, diagonal_apply, Subtype.ext_iff] using
    congrFun₂ (young_jucysMurphy j) T.1 S.1

/-- The sum of all transpositions acts as the sum of the contents. -/
theorem specht_sum_jucysMurphy :
    ∑ j, (specht n μ).jucysMurphy j = (∑ c ∈ μ.cells, (YoungDiagram.content c : ℂ)) • 1 := by
  ext T S
  simp only [specht_jucysMurphy, Matrix.sum_apply, diagonal_apply, Matrix.smul_apply, one_apply]
  split_ifs
  · rw [smul_eq_mul, mul_one, ← congrArg YoungDiagram.cells T.2]
    exact (sum_image (f := fun c => (YoungDiagram.content c : ℂ)) T.1.injective.injOn).symm
  · simp

/-- Exchanging consecutive entries of a row fixes a basis vector, and exchanging those of a column negates it. -/
theorem specht_swap_mulVec_single (h : i.val + 1 = j) (T : OfShape n μ) {r : ℤ} (hr : r = 1 ∨ r = -1)
    (hT : T.1.content j - T.1.content i = r) :
    specht n μ (Equiv.swap i j) *ᵥ Pi.single T 1 = (r : ℂ) • Pi.single T 1 := by
  have hs : stay (T.1.content i) (T.1.content j) = r := by
    rw [stay, ← Int.cast_sub, hT]
    rcases hr with rfl | rfl <;> simp
  ext S
  rw [mulVec_single_one]
  show young n _ S T = _
  rw [young_swap h, ← conjTranspose_swapMatrix, conjTranspose_apply, swapMatrix, of_apply, hs,
    move_eq_zero_iff.2 (hT ▸ hr)]
  by_cases hS : S = T <;> simp [hS, Subtype.val_inj]

/-- Young's orthogonal form is real. -/
theorem star_young_apply (g : Perm (Fin n)) (T S : StandardTableau n) : star (young n g T S) = young n g T S := by
  induction g using Perm.adjacent_induction generalizing T S with
  | one => by_cases h : T = S <;> simp [h]
  | adjacent i j h =>
    rw [young_swap h, swapMatrix, of_apply]
    split_ifs <;> simp [stay, move]
  | mul g h hg hh => simp only [map_mul (young n), Matrix.mul_apply, star_sum, star_mul', hg, hh]

end UnitaryRep

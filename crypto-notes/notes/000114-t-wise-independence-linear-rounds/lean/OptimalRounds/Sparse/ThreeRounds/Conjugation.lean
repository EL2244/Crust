import OptimalRounds.General.Conjugates
import OptimalRounds.Sparse.Round
import OptimalRounds.Sparse.ThreeRounds.Layers

/-!
# Moving groups through a round

A round carries a union of input columns to the matching union of output columns. So it conjugates the alternating group
of the one to that of the other, which is equation (12.5), and it turns products over columns into products over
columns.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset ColumnGraph AESIndependence

variable {Pos W : Type} [DecidableEq Pos] {K K' : Finset Pos} {π : Perm (Pos → W)}

/-- `π` computes the words in `K'` from those in `K`, and the other words from the other words. -/
def Carries (π : Perm (Pos → W)) (K K' : Finset Pos) : Prop := ∀ x y, π (K.piecewise x y) = K'.piecewise (π x) (π y)

theorem Carries.inv (h : Carries π K K') : Carries π⁻¹ K' K := fun x y => π.injective (by simp [h _])

theorem Carries.after_supportedOn (h : Carries π K K') : after π (supportedOn W K') = supportedOn W K := by
  have conj {π : Perm (Pos → W)} {K K'} (h : Carries π K K') : supportedOn W K ≤ after π (supportedOn W K') :=
    fun g hg => mem_after.2 fun x y => by simp only [Perm.mul_apply, h.inv _, hg _, h _]; simp
  refine le_antisymm ?_ (conj h)
  simpa only [after_after, inv_mul_cancel, after_one] using after_le_after (g := π).2 (conj h.inv)

theorem Carries.after_altOn (h : Carries π K K') : after π (altOn W K') = altOn W K := by
  rw [altOn, after_eq_map, Subgroup.map_commutator, ← after_eq_map, h.after_supportedOn, altOn]

theorem carries_layer (g : Pos → Perm W) (K : Finset Pos) : Carries (layer g) K K := fun x y => by
  ext i
  by_cases hi : i ∈ K <;> simp [hi]

variable [Fintype Pos] {m a b : ℕ} {H H' : ColumnGraph Pos m a}

theorem Columnwise.carries {R : Perm (State Pos b)} (h : Columnwise H R) (A : Finset (Fin m)) :
    Carries R (H.words A) (H.reverse.words A) := fun x y => funext fun i => by
  by_cases hi : H.output i ∈ A
  · rw [piecewise_eq_of_mem _ _ _ (mem_words.2 hi)]
    exact (h (H.output i) _ _).1 (fun j hj => by simp [hj, hi]) i rfl
  · rw [piecewise_eq_of_notMem _ _ _ (mt mem_words.1 hi)]
    exact (h (H.output i) _ _).1 (fun j hj => by simp [hj, hi]) i rfl

theorem IsProductOver.after {X : Subgroup (Perm (Pos → W))} (splits : IsProductOver H' X)
    (carries : ∀ A, Carries π (H.words A) (H'.words A)) : IsProductOver H (after π X) := fun A B => by
  simp only [← (carries _).after_supportedOn, ← after_inf, ← after_sup, splits A B]

variable [AddCommGroup W]

/-- A key is the sum of its parts on the columns. -/
theorem splits_translations (H : ColumnGraph Pos m a) : IsProductOver H (translations (Pos → W)) := fun A B => by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ (supportedOn_mono (words_mono subset_union_left)))
    (inf_le_inf_left _ (supportedOn_mono (words_mono subset_union_right))))
  rintro _ ⟨⟨u, rfl⟩, supported⟩
  rw [← add_sub_cancel ((H.words A).piecewise u 0) u, addKey_add]
  refine Subgroup.mul_mem_sup ⟨addKey_mem _, addKey_mem_supportedOn.2 fun i hi => piecewise_eq_of_notMem _ _ _ hi⟩
    ⟨addKey_mem _, addKey_mem_supportedOn.2 fun i hB => ?_⟩
  by_cases hA : H.input i ∈ A
  · simp [hA]
  · simpa [hA] using addKey_mem_supportedOn.1 supported i (by simpa [hA] using hB)

end OptimalRounds.Sparse

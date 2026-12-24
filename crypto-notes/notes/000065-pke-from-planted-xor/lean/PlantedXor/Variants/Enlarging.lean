import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.Part

/-!
# More strings and more summands

Append uniform strings to an instance, add `k` of the new ones to the sum, and shuffle. A planted instance becomes a
planted instance with `k` more summands, and a uniform one stays uniform. This is used for bit strings in Lemma 9.3(a),
and for families of matrices in Lemma 16.1.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

variable {V : Type} {M M' t k : ℕ}

/-- The list `x`, continued by the later entries of `y`. -/
def overlay (x : Fin M → V) (y : Fin M' → V) : Fin M' → V := fun i => if h : i.val < M then x ⟨i.val, h⟩ else y i

theorem overlay_castAdd {b : ℕ} (x : Fin M → V) (y : Fin (M + b) → V) (i : Fin M) : overlay x y (Fin.castAdd b i) = x i :=
  dite_eq_left i.2

theorem overlay_natAdd {b : ℕ} (x : Fin M → V) (y : Fin (M + b) → V) (i : Fin b) :
    overlay x y (Fin.natAdd M i) = y (Fin.natAdd M i) := dite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ _))

theorem ex_overlay [Finite V] [Nonempty V] (le : M ≤ M') (φ : (Fin M' → V) → ℝ) :
    ((unif (Fin M → V)).ex fun x => (unif (Fin M' → V)).ex fun y => φ (overlay x y)) = (unif (Fin M' → V)).ex φ := by
  have inj := Fin.castLE_injective le
  rw [← ex_unif_comp (law_extend (Ω := V) inj) φ, ex_unif_pair, Law.ex_comm]
  refine Law.ex_congr _ fun y => Law.ex_congr _ fun x => congrArg φ (funext fun i => ?_)
  unfold overlay
  split_ifs with h
  · exact (inj.extend_apply x y ⟨i.val, h⟩).symm
  · exact (Function.extend_apply' _ _ _ fun ⟨j, eq⟩ => h (eq ▸ j.2)).symm

/-- The vector `z`, followed by `k` ones and then by zeros. -/
def moreOnes (M' k : ℕ) (z : Str M) : Str M' := overlay z fun i => if i.val < M + k then 1 else 0

theorem hammingNorm_moreOnes (room : M + k ≤ M') (z : Str M) : hammingNorm (moreOnes M' k z) = hammingNorm z + k := by
  obtain ⟨c, rfl⟩ : ∃ c, M' = M + (k + c) := ⟨M' - (M + k), by omega⟩
  have new (i : Fin k) : ¬k ≤ i.val := Nat.not_le.2 i.2
  simp [hammingNorm_eq_sum, moreOnes, Fin.sum_univ_add, overlay_castAdd, overlay_natAdd, new]

variable [AddCommGroup V]

/-- The enlarged instance, for given new strings and a given permutation. -/
def enlargeWith (k : ℕ) (new : Fin M' → V) (σ : Equiv.Perm (Fin M')) (x : (Fin M → V) × V) : (Fin M' → V) × V :=
  (fun i => overlay x.1 new (σ i), x.2 + ∑ i : Fin M', if M ≤ i.val ∧ i.val < M + k then new i else 0)

theorem sum_moreOnes [Module F2 V] (le : M ≤ M') (z : Str M) (H : Fin M → V) (new : Fin M' → V) :
    ∑ i, moreOnes M' k z i • overlay H new i =
      ∑ i, z i • H i + ∑ i : Fin M', if M ≤ i.val ∧ i.val < M + k then new i else 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
  have old (i : Fin M) : ¬M ≤ i.val := Nat.not_le.2 i.2
  simp [moreOnes, Fin.sum_univ_add, overlay_castAdd, overlay_natAdd, old, ite_smul]

variable [Finite V]

/-- Enlarges an instance to `M'` strings, with `k` more summands. -/
def enlarge (M' k : ℕ) (x : (Fin M → V) × V) : Law ((Fin M' → V) × V) :=
  (unif (Fin M' → V)).bind fun new => law fun σ : Equiv.Perm (Fin M') => enlargeWith k new σ x

theorem unif_bind_enlarge (le : M ≤ M') : (unif ((Fin M → V) × V)).bind (enlarge M' k) = unif _ := by
  refine Law.ext' fun φ => ?_
  have shift (T : Fin M' → V) (c : V) := ex_unif_comp (law_add_right c) fun y => φ (T, y)
  have shuffle (σ : Equiv.Perm (Fin M')) :=
    ex_unif_comp (law_restrict (Ω := V) σ.injective) fun T => (unif V).ex fun y => φ (T, y)
  simp only [enlarge, enlargeWith, Law.ex_bind, ex_law, ex_unif_pair]
  simp only [Law.ex_comm (unif V), shift]
  rw [ex_overlay le fun T => (unif (Equiv.Perm (Fin M'))).ex fun σ => (unif V).ex fun y => φ (fun i => T (σ i), y),
    Law.ex_comm]
  simp only [shuffle, Law.ex_const]

variable [Module F2 V]

/-- `M` uniform elements of `V`, and the sum of a uniform set of `t` of them. -/
def plantedSum (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] (M t : ℕ) : Law ((Fin M → V) × V) :=
  (unif (Fin M → V)).bind fun H => (fixedWeight M t).map fun z => (H, ∑ i, z i • H i)

/-- Shuffling makes a fixed set of summands uniform. -/
theorem shuffle_eq_plantedSum (z : Str M) :
    ((unif (Fin M → V)).bind fun H => law fun σ : Equiv.Perm (Fin M) => (fun i => H (σ i), ∑ i, z i • H i)) =
      plantedSum V M (hammingNorm z) := by
  refine Law.ext' fun φ => ?_
  simp only [plantedSum, ← law_perm_eq_fixedWeight, Law.ex_bind, Law.ex_map, ex_law]
  simp only [Law.ex_comm (unif (Fin M → V))]
  refine Law.ex_congr _ fun σ => Eq.trans (Law.ex_congr _ fun H => ?_) (ex_unif_comp (law_restrict (Ω := V) σ.injective) _)
  rw [← Equiv.sum_comp σ fun i => z i • H i]
  rfl

theorem plantedSum_bind_enlarge (le : t ≤ M) (room : M + k ≤ M') :
    (plantedSum V M t).bind (enlarge M' k) = plantedSum V M' (t + k) := by
  refine Law.ext' fun φ => ?_
  rw [plantedSum]
  simp only [enlarge, enlargeWith, Law.ex_bind, Law.ex_map, ex_law, ← sum_moreOnes (show M ≤ M' by omega)]
  rw [Law.ex_comm]
  refine (Law.ex_congr_support _ fun z mem => ?_).trans (Law.ex_const _ _)
  rw [← (mem_support_fixedWeight le).1 mem, ← hammingNorm_moreOnes room z, ← shuffle_eq_plantedSum]
  exact ex_overlay (by omega) fun H =>
    (unif (Equiv.Perm (Fin M'))).ex fun σ => φ (fun i => H (σ i), ∑ i, moreOnes M' k z i • H i)

end PlantedXor

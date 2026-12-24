import ConstantNoise.Background.Elimination
import Shared.Probability.Basic
import Shared.Probability.Part
import Shared.Probability.RandomSubsets

/-!
# Random orders, and tuples of rows

Three small tools: shuffling an array, writing given rows over the beginning of an array, and the vectors over F₂ that
mark a set or a tuple of rows.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Finset Equiv
variable {ι κ V : Type} {n w J L : ℕ}

/-- The entries of an array in a uniformly random order. -/
def shuffle (A : Fin n → V) : Law (Fin n → V) := law fun (π : Perm (Fin n)) i => A (π i)

theorem shuffle_comp (A : Fin n → V) (σ : Perm (Fin n)) : (shuffle fun i => A (σ i)) = shuffle A :=
  law_comp (law_mul_left σ) fun (π : Perm (Fin n)) i => A (π i)

/-- Shuffling independent entries of one law changes nothing. -/
theorem iid_bind_shuffle (μ : Law V) : (μ.iid (Fin n)).bind shuffle = μ.iid (Fin n) :=
  (Law.bind_comm _ _ _).trans <| (Law.bind_congr _ fun π : Perm (Fin n) =>
    Law.pi_map_comp (fun _ => μ) π.injective).trans (Law.bind_const _ _)

/-- A uniform set is the image of any set of the same size under a uniform permutation. -/
theorem uniformSet_eq_image (x : Finset (Fin n)) : uniformSet n x.card = law fun π : Perm (Fin n) => x.image π := by
  rw [law_perm_image x ⟨x, by simp⟩, uniformSet, unif_cond _ ⟨x, by simp⟩]
  congr 1
  ext; simp

theorem card_of_mem_uniformSet (le : w ≤ n) {x : Finset (Fin n)} (h : x ∈ (uniformSet n w).support) : x.card = w := by
  obtain ⟨some, -, size⟩ := (le_card_iff_exists_subset_card (s := (univ : Finset (Fin n))) (n := w)).1 (by simpa using le)
  exact ((Law.mem_support_cond (pr_unif_pos ⟨some, size⟩)).1 h).2

/-- The array `S` with its first entries replaced by `G`. -/
def overlay (G : Fin J → V) (S : Fin L → V) : Fin L → V := fun j => if h : j.val < J then G ⟨j, h⟩ else S j

theorem overlay_update (le : J ≤ L) (G : Fin J → V) (S : Fin L → V) (j : Fin J) (v : V) :
    overlay (Function.update G j v) S = Function.update (overlay G S) (j.castLE le) v := by
  funext i
  by_cases h : i = j.castLE le
  · simp [h, overlay]
  · rw [Function.update_of_ne h, overlay, overlay]
    split
    · rw [Function.update_of_ne]
      exact fun same => h (same ▸ rfl)
    · rfl

/-- Writing `J` uniform entries over independent ones gives independent entries again. -/
theorem law_overlay [Finite V] [Nonempty V] (le : J ≤ L) (μ : Law V) :
    ((unif (Fin J → V)).bind fun G => (μ.iid (Fin L)).map (overlay G)) =
      Law.pi fun j : Fin L => if j.val < J then unif V else μ := by
  have entry (j : Fin L) : (if j.val < J then unif V else μ) =
      (unif V).bind fun g => μ.map fun s => if j.val < J then g else s := by
    split
    · simp only [Law.map_const]; rfl
    · simp only [Law.map_id, Law.bind_const]
  simp only [entry, Law.pi_bind, Law.pi_map]
  rw [← law_restrict (Fin.castLE_injective le), law_bind, unif_fun]
  rfl

/-- The vector that marks the entries of a tuple. Entries that occur twice cancel. -/
def marks [Fintype ι] [DecidableEq κ] (t : ι → κ) : κ → F2 := ∑ i, Pi.single (t i) 1

/-- The vector that marks a set. -/
def indicator (x : Finset κ) : κ → F2 := Set.indicator x 1

variable [Fintype ι] [DecidableEq κ]

theorem indicator_apply (x : Finset κ) (i : κ) : indicator x i = if i ∈ x then 1 else 0 := by
  simp [indicator, Set.indicator_apply]

theorem marks_apply (t : ι → κ) (c : κ) : marks t c = (univ.filter (t · = c)).card := by
  simp [marks, Pi.single_apply, eq_comm]

theorem marks_eq_indicator {t : ι → κ} (inj : t.Injective) : marks t = indicator (univ.image t) := by
  rw [marks, ← sum_image (f := fun c => (Pi.single c 1 : κ → F2)) fun _ _ _ _ h => inj h]
  funext c
  simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq, indicator_apply]

variable [Fintype κ] [AddCommGroup V] [Module F2 V]

theorem marks_combine (t : ι → κ) (A : κ → V) : combine (marks t) A = ∑ i, A (t i) := by
  simp [marks, combine]

theorem indicator_combine (x : Finset κ) (A : κ → V) : combine (indicator x) A = ∑ i ∈ x, A i := by
  simp [combine_eq_sum, indicator_apply]

end ConstantNoise.Decoding

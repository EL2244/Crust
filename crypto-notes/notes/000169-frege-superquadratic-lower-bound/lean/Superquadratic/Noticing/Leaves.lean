import Superquadratic.Resampling
import Superquadratic.Hiding.Buckets
import Superquadratic.Noticing.Khrapchenko
/-!
# One more decoy rarely changes a variable (Step 2 of Lemma 10.5)

Decoys take the place of the input bits in Khrapchenko's argument. Given the old background, the new decoy must hit one
particular bucket. Given the new background, the new decoy is a random one of its members, and only a few members can
change a bucket by leaving.
-/
noncomputable section
namespace Superquadratic

variable [Parameters] (T : Tables)

/-- The background of N − 1 random decoys. -/
def randomBackground : Law (Finset Labeling) := law fun seeds : Fin (N - 1) → Seed => background T seeds

/-- Adding one random decoy. -/
def addDecoy (D : Finset Labeling) : Law (Finset Labeling) := law fun d : Seed => insert (decoy T d) D

/-- The property of a leaf that Khrapchenko's bound needs. -/
abbrev Elementary : (Finset Labeling → Prop) → Prop :=
  RarelyChanges (randomBackground T) (addDecoy T) (1 / N) ((21 * μ + 2) / N)

variable {T} {n : ℕ}

theorem insert_background_removeNth (seeds : Fin (n + 1) → Seed) (i : Fin (n + 1)) :
    insert (decoy T (seeds i)) (background T (Fin.removeNth i seeds)) = background T seeds :=
  insert_image_removeNth (fun i => decoy T (seeds i)) i

/-- At most 21μ + 2 decoys change a variable by leaving, since each is the only source of some tile in its bucket. The
labelings in D₀ are always present. -/
theorem card_pivotal_le (D₀ : Finset Labeling) (v : Variable) (seeds : Fin (n + 1) → Seed) (A : Finset (Fin (n + 1)))
    (pivotal : ∀ i ∈ A,
      assignment T (background T seeds ∪ D₀) v ≠ assignment T (background T (Fin.removeNth i seeds) ∪ D₀) v) :
    A.card ≤ 21 * μ + 2 := by
  obtain rfl | ⟨i₀, hi₀⟩ := A.eq_empty_or_nonempty
  · exact Nat.zero_le _
  obtain ⟨B, hB⟩ : ∃ B, v.bucket = some B :=
    by_contra fun h => pivotal i₀ hi₀ (assignment_eq_of_listing_eq fun B hB => (h ⟨B, hB⟩).elim)
  have restore (i) :
      insert (decoy T (seeds i)) (background T (Fin.removeNth i seeds) ∪ D₀) = background T seeds ∪ D₀ := by
    rw [← Finset.insert_union, insert_background_removeNth]
  have new (i) (hi : i ∈ A) := new_tile_of_assignment_ne hB ((restore i).symm ▸ pivotal i hi)
  simp only [restore] at new
  refine le_trans (Finset.card_le_card_of_injOn (fun i => tile (decoy T (seeds i)) B.site) ?_ ?_) (new i₀ hi₀).2.2
  · exact fun i hi => (new i hi).1.mem_received (restore i ▸ Finset.mem_insert_self _ _)
  · refine fun j hj i hi same => by_contra fun ne => (new i hi).2.1 ?_
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
    simp only at same
    rw [← same]
    exact (new _ hj).1.mem_received (Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩))

/-- **Lemma 10.5, Step 2.** The value of one variable, with any fixed labelings added to the background, is elementary. -/
theorem elementary_variable (D₀ : Finset Labeling) (v : Variable) :
    Elementary T fun D => assignment T (D ∪ D₀) v = true where
  given_start D := by
    simp only [addDecoy, pr_law, Finset.insert_union, ← Bool.eq_iff_iff]
    cases hB : v.bucket with
    | none =>
      rw [Law.pr_eq_zero _ fun d => not_not.2 (assignment_insert_of_miss (by rw [hB]; nofun) _)]
      positivity
    | some B =>
      rw [← pr_decoy_sendsTo T B]
      exact Law.pr_mono _ fun d changed => (new_tile_of_assignment_ne hB changed).1
  given_end 𝒴 := by
    classical
    have total : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel N_pos
    have N_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N_pos.ne'
    simp only [randomBackground, addDecoy, Law.pr_bind, ex_law, pr_law, ← Bool.eq_iff_iff]
    rw [pr_last_sample, pr_last_sample, ← mul_div_assoc, ← Law.ex_const_mul]
    refine div_le_div_of_nonneg_right (Law.ex_mono _ fun seeds => ?_) (by positivity)
    simp only [insert_background_removeNth]
    by_cases mem : 𝒴 (background T seeds)
    · refine le_trans (Nat.cast_le.2 (card_pivotal_le (T := T) D₀ v seeds _ fun i hi => ?_)) ?_
      · simpa [mem] using hi
      · simp [mem, total, N_ne]
    · simp [mem]

end Superquadratic

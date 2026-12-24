import OrDegree.AnyFunction.Composition
import OrDegree.AnyFunction.Sensitivity
import OrDegree.AnyFunction.Shattering
import Shared.Probability.Birthday

/-!
# A function with few sensitive blocks hides an addressing function

Certificates are small, so each variable controls the function once a few others are fixed. Color the variables at random
with few colors, and merge those of each color, except for a set of data variables. Many data variables then have an
address: a setting of the colors under which they control the function. So these addresses are shattered.
-/

namespace OrDegree

open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F] {f : (ι → Bool) → Bool}

/-- Once the rest of `A` is set as in `x`, the variable `i` can give `f` either value. -/
def Controls (f : (ι → Bool) → Bool) (i : ι) (A : Finset ι) (x : ι → Bool) : Prop :=
  ∀ value, ∃ b, ∀ y, (∀ j ∈ A, y j = update x i b j) → f y = value

theorem exists_controls (hf : DependsOnAll f) (i : ι) :
    ∃ A x, i ∈ A ∧ #A ≤ 2 * blockSensitivity f ^ 2 ∧ Controls f i A x := by
  obtain ⟨x, flips⟩ := hf i
  obtain ⟨C, size, certifies⟩ := exists_certificate f x
  obtain ⟨C', size', certifies'⟩ := exists_certificate f (update x i (!x i))
  have mem : i ∈ C := by_contra fun hi => flips (certifies _ fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)
  refine ⟨C ∪ C', x, mem_union_left _ mem, (card_union_le C C').trans (by omega), fun value => ?_⟩
  obtain rfl | rfl : value = f x ∨ value = f (update x i (!x i)) := by
    rw [Bool.eq_not_of_ne flips]
    cases value <;> simp
  · exact ⟨x i, fun y hy => certifies y fun j hj => by rw [hy j (mem_union_left _ hj), update_eq_self]⟩
  · exact ⟨!x i, fun y hy => certifies' y fun j hj => hy j (mem_union_right _ hj)⟩

/-- By the birthday bound and the pigeonhole principle, some coloring has many variables `i` of one color whose sets `A i`
repeat no color. -/
theorem exists_coloring {r : ℕ} [NeZero r] (A : ι → Finset ι) (small : ∀ i, 2 * #(A i) ^ 2 ≤ r) :
    ∃ (color : ι → Fin r) (c : Fin r) (I : Finset ι), Fintype.card ι ≤ 2 * r * #I ∧
      ∀ i ∈ I, color i = c ∧ Set.InjOn color (A i) := by
  classical
  have pos : (0 : ℝ) < r := mod_cast NeZero.pos r
  let rainbow (i : ι) (color : ι → Fin r) := Injective fun j : A i => color j
  have likely (i : ι) : 1 / 2 ≤ (unif (ι → Fin r)).pr (rainbow i) := by
    have birthday := pr_not_injective (ι := A i) (α := Fin r)
    rw [unif_pi, ← Law.pi_map_comp (fun _ : ι => unif (Fin r)) Subtype.val_injective, ← unif_pi, Law.pr_map, Law.pr_not,
      Fintype.card_coe, Fintype.card_fin] at birthday
    have : (#(A i) ^ 2 / r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ pos two_pos, one_mul, mul_comm]
      exact_mod_cast small i
    linarith
  obtain ⟨color, many⟩ := (unif (ι → Fin r)).exists_ex_le fun color => #{i | rainbow i color}
  rw [Law.ex_card_filter] at many
  replace many := (sum_le_sum fun i _ => likely i).trans many
  let J : Finset ι := {i | rainbow i color}
  obtain ⟨c, -, share⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := J) (b := (Fintype.card ι / (2 * r) : ℝ))
    (fun i _ => mem_univ (color i)) univ_nonempty (many.trans_eq' (by simp [field]))
  refine ⟨color, c, J.filter (color · = c), mod_cast (div_le_iff₀' (by positivity)).1 share, fun i hi => ?_⟩
  simp only [J, mem_filter, mem_univ, true_and] at hi
  exact ⟨hi.2, Set.injOn_iff_injective.2 hi.1⟩

/-- The number of variables is at most the block sensitivity to a power of the order of the probabilistic degree. -/
theorem card_le_of_dependsOnAll (hf : DependsOnAll f) :
    Fintype.card ι ≤ (blockSensitivity f + 2) ^ (432 * (pdeg F (1 / 3) f + 1)) := by
  choose A x mem small controls using exists_controls hf
  choose setting forces using controls
  generalize blockSensitivity f = s at small
  obtain ⟨color, c, I, many, good⟩ := exists_coloring (r := 8 * s ^ 4 + 1) A fun i => by
    linarith [Nat.pow_le_pow_left (small i) 2]
  have shattered : Fintype.card I ≤ 3 * (8 * s ^ 4 + 1 + 1) ^ (18 * 4 * pdeg F (1 / 3) f) := by
    refine card_le_of_shattered (F := F) (fun (i : I) c => ∃ j ∈ A i, color j = c ∧ x i j) fun z => ?_
    -- Write the pattern `z` into the data variables `I`, and merge the other variables by color.
    refine ⟨fun y => f fun j => if hj : j ∈ I then setting j (z ⟨j, hj⟩) else y (color j), ?_, fun i => ?_⟩
    · exact (pdeg_substitute_le F (by positivity) f _ fun j => hasCubeDegreeLE_comp_apply
        (fun b => bit (if hj : j ∈ I then setting j (z ⟨j, hj⟩) else b)) (color j)).trans
          ((mul_one _).trans_le (pdeg_amplify_le F f 4))
    obtain ⟨color_i, distinct⟩ := good i i.2
    refine forces i (z i) _ fun j hj => ?_
    obtain rfl | ne := eq_or_ne j i
    · simp
    rw [update_of_ne ne, dite_eq_right fun h => ne (distinct hj (mem i) ((good j h).1.trans color_i.symm)),
      Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun ⟨j', hj', same, one⟩ => distinct hj' hj same ▸ one, fun one => ⟨j, hj, rfl, one⟩⟩
  rw [Fintype.card_coe] at shattered
  have colors : 6 * (8 * s ^ 4 + 1) ≤ (s + 2) ^ 6 := by ring_nf; omega
  calc Fintype.card ι ≤ 6 * (8 * s ^ 4 + 1) * (8 * s ^ 4 + 1 + 1) ^ (18 * 4 * pdeg F (1 / 3) f) :=
        many.trans ((Nat.mul_le_mul_left _ shattered).trans_eq (by rw [← mul_assoc, mul_right_comm 2]; rfl))
    _ ≤ (s + 2) ^ 6 * ((s + 2) ^ 6) ^ (18 * 4 * pdeg F (1 / 3) f) := Nat.mul_le_mul colors (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)

end OrDegree

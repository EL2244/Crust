import LinearLength.Background.Determined
import LinearLength.Background.Equations

/-!
# A matrix with a random diagonal has nearly full rank

Take a maximal set `J` of positions whose principal minor is nonzero. For `e ∉ J`, the minor on `J ∪ {e}` vanishes for
only one value of the diagonal entry at `e`. So `J` is unlikely to miss many positions.
-/

noncomputable section

namespace LinearLength.LowNoise
open Finset Fintype Function LinearCode
open Tanner (TakesAllValues)

variable {ι K Ω : Type} [DecidableEq ι] [Field K] [Field Ω] [Algebra K Ω] {A : ι → ι → Ω} {J : Finset ι}

/-- The principal minor on `J` is nonzero: combinations of the rows in `J` take all values on the columns in `J`. -/
def Nonsingular (A : ι → ι → Ω) (J : Finset ι) : Prop := TakesAllValues (Submodule.span Ω (A '' J)) J

/-- The principal minor on `J` is nonzero, and no position can be added. -/
def MaximalNonsingular (A : ι → ι → Ω) (J : Finset ι) : Prop := Nonsingular A J ∧ ∀ e ∉ J, ¬Nonsingular A (insert e J)

theorem exists_maximalNonsingular [Fintype ι] (A : ι → ι → Ω) :
    ∃ J, MaximalNonsingular A J ∧ #J ≤ (ofGenerator A).dim := by
  obtain ⟨J, nonsingular, largest⟩ := Set.exists_max_image {J | Nonsingular A J} Finset.card (Set.toFinite _)
    ⟨∅, fun _ => ⟨0, zero_mem _, by simp⟩⟩
  refine ⟨J, ⟨nonsingular, fun e new larger => ?_⟩, ?_⟩
  · simpa [card_insert_of_notMem new] using largest _ larger
  · rw [← dim_restricted_of_takesAllValues nonsingular]
    exact (dim_restricted_le_dim ..).trans (Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range ..)))

/-- A combination of the rows in `J` that agrees with another row on `J` also predicts its diagonal entry. -/
theorem MaximalNonsingular.diagonal_eq (maximal : MaximalNonsingular A J) {e : ι} (new : e ∉ J) {f : ι → Ω}
    (combination : f ∈ Submodule.span Ω (A '' J)) (agree : ∀ j ∈ J, f j = A e j) : A e e = f e := by
  by_contra differs
  have more_rows : Submodule.span Ω (A '' J) ≤ Submodule.span Ω (A '' (insert e J : Finset ι)) :=
    Submodule.span_mono (Set.image_mono (subset_insert e J))
  refine maximal.2 e new (takesAllValues_insert (β := A e - f) (fun φ => ?_) ?_ ?_ (sub_ne_zero.2 differs))
  · exact (maximal.1 φ).imp fun _ => And.imp_left (more_rows ·)
  · exact sub_mem (Submodule.subset_span ⟨e, mem_insert_self e J, rfl⟩) (more_rows combination)
  · exact fun j hj => sub_eq_zero.2 (agree j hj).symm

/-- The matrix `B` with `x` written on its diagonal. -/
def withDiagonal (B : ι → ι → Ω) (x : ι → K) (i : ι) : ι → Ω := update (B i) i (algebraMap K Ω (x i))

variable [Fintype ι] [Fintype K]

variable (K) in
theorem two_le_card : (2 : ℝ) ≤ card K := by exact_mod_cast Fintype.one_lt_card (α := K)

/-- If `J` is maximal, then the diagonal entries in `J` determine all the others. -/
theorem pr_maximalNonsingular_le (B : ι → ι → Ω) (J : Finset ι) :
    ((nonzero K).iid ι).pr (fun x => MaximalNonsingular (withDiagonal B x) J) ≤ (1 / (card K - 1)) ^ #Jᶜ := by
  refine pr_le_pow_of_determined _ _ ((Law.mass_nonneg ..).trans (mass_nonzero_le (0 : K)))
    (fun _ _ => mass_nonzero_le) fun x y for_x for_y same e new => ?_
  rw [mem_compl] at new
  have rows : withDiagonal B x '' J = withDiagonal B y '' J :=
    Set.image_congr fun j hj => by rw [withDiagonal, withDiagonal, same j (notMem_compl.2 hj)]
  obtain ⟨f, combination, agree⟩ := for_x.1 (B e)
  have agree (z : ι → K) (j : ι) (hj : j ∈ J) : f j = withDiagonal B z e j :=
    (agree j hj).trans (update_of_ne (ne_of_mem_of_not_mem hj new) ..).symm
  refine (algebraMap K Ω).injective ?_
  simpa only [withDiagonal, update_self] using
    (for_x.diagonal_eq new combination (agree x)).trans (for_y.diagonal_eq new (rows ▸ combination) (agree y)).symm

/-- Whatever the other entries are, a matrix with a random diagonal is unlikely to fall `d` short of full rank. -/
theorem pr_low_rank_le (B : ι → ι → Ω) (d : ℝ) :
    ((nonzero K).iid ι).pr (fun x => (ofGenerator (withDiagonal B x)).dim + d ≤ card ι) ≤
      2 ^ card ι * (card K - 1 : ℝ) ^ (-d) := by
  have two := two_le_card K
  have unlikely (J : Finset ι) (many : d ≤ #Jᶜ) :
      ((nonzero K).iid ι).pr (fun x => MaximalNonsingular (withDiagonal B x) J) ≤ (card K - 1 : ℝ) ^ (-d) := by
    refine (pr_maximalNonsingular_le B J).trans ?_
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg many)
  calc _ ≤ ((nonzero K).iid ι).pr fun x => ∃ J : Finset ι, d ≤ #Jᶜ ∧ MaximalNonsingular (withDiagonal B x) J :=
        Law.pr_mono _ fun x low => by
          obtain ⟨J, maximal, small⟩ := exists_maximalNonsingular (withDiagonal B x)
          rw [← card_add_card_compl J, Nat.cast_add] at low
          exact ⟨J, by linarith [(Nat.cast_le (α := ℝ)).2 small], maximal⟩
    _ ≤ card (Finset ι) * (card K - 1 : ℝ) ^ (-d) := pr_exists_and_le _ (Real.rpow_nonneg (by linarith) _) unlikely
    _ = _ := by simp

end LinearLength.LowNoise

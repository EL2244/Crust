import AffineExtractors.Pattern.Conjugates
import AffineExtractors.Pattern.Layout
import AffineExtractors.Pattern.Rado

/-!
# Step 2: the adversary cannot spoil all the conjugates

By Dirichlet's approximation theorem, `T` arithmetic progressions of length `k` cover the circle, and each of them
contains the arc. So every set of conjugates outside the arc has a `1/T` part that is independent, together with
the arc.
-/

noncomputable section

namespace AffineExtractors

open Finset Module

variable {n T R g s k t : ℕ}

/-- **Lemma 6.2** is Dirichlet's approximation theorem for the fraction `j/n`. -/
theorem dirichlet (hn : 0 < n) (hT : 0 < T) (j : ℕ) :
    ∃ t ∈ Icc 1 T, ∃ z : ℤ, (T + 1) * z.natAbs ≤ n ∧ (t * j : ZMod n) = z := by
  obtain ⟨t, pos, le, near⟩ := Real.exists_nat_abs_mul_sub_round_le (j / n) hT
  generalize round (t * (j / n : ℝ)) = q at near
  refine ⟨t, mem_Icc.2 ⟨pos, le⟩, t * j - n * q, ?_, by simp⟩
  rw [← mul_div_assoc, div_sub' (by positivity), abs_div, Nat.abs_cast,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at near
  zify
  exact_mod_cast near

open Classical in
/-- The progression `I_t`: the positions `j` for which `t j` is less than `k/2` from zero modulo `n`. -/
def progression (n k t : ℕ) : Finset ℕ := {j ∈ range n | ∃ z : ℤ, 2 * z.natAbs < k ∧ (t * j : ZMod n) = z}

theorem mem_progression {j : ℕ} :
    j ∈ progression n k t ↔ j < n ∧ ∃ z : ℤ, 2 * z.natAbs < k ∧ (t * j : ZMod n) = z := by
  simp [progression]

theorem progressions_cover (dim : 3 * n ≤ T * k) {j : ℕ} (lt : j < n) : ∃ t ∈ Icc 1 T, j ∈ progression n k t := by
  obtain ⟨t, ht, z, small, eq⟩ :=
    dirichlet (n := n) (T := T) (by omega) (Nat.pos_of_mul_pos_right (b := k) (by omega)) j
  exact ⟨t, ht, mem_progression.2 ⟨lt, z, Nat.lt_of_mul_lt_mul_left (a := T) (by linarith [z.natAbs.zero_le]), eq⟩⟩

theorem Layout.arc_subset_progression (h : Layout n T R g s) (dim : 3 * n ≤ T * k) (ht : t ≤ T) :
    arc n R g ⊆ progression n k t := fun j hj => by
  have gap := h.gap_lt
  have short : 2 * (T * (8 * g)) < k := Nat.lt_of_mul_lt_mul_left (a := T) <| by
    linarith [Nat.mul_le_mul_right g h.le_degree, h.gap_ge, Nat.zero_le (T * g), Nat.zero_le (T * T * g)]
  obtain ⟨lt, side⟩ : j < n ∧ (j < 5 * g ∨ (R + 5) * g ≤ j) := by simpa [arc] using hj
  obtain ⟨z, near, eq⟩ : ∃ z : ℤ, z.natAbs ≤ 8 * g ∧ (j : ZMod n) = z :=
    side.elim (fun _ => ⟨j, by omega, by simp⟩) fun _ => ⟨j - n, by omega, by simp⟩
  refine mem_progression.2 ⟨lt, t * z, lt_of_le_of_lt ?_ short, by simp [eq]⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  gcongr

variable (𝕃 : BinaryField n) (U : Submodule 𝔽₂ (BitString n))

theorem Admissible.independent (h : Admissible n T R) (ht : t ∈ Icc 1 T) :
    LinearIndepOn 𝕃 (𝕃.conjugateOn U) (progression n (finrank 𝔽₂ U) t) := by
  have coprime : t.Coprime n := Nat.coprime_of_dvd fun p prime dvd dvd' =>
    (h.no_small_factor p prime dvd').not_ge ((Nat.le_of_dvd (mem_Icc.1 ht).1 dvd).trans (mem_Icc.1 ht).2)
  refine (𝕃.interval_independent U coprime (-((finrank 𝔽₂ U - 1) / 2 : ℕ))).mono fun j hj => ?_
  obtain ⟨lt, z, small, eq⟩ := mem_progression.1 hj
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, z = -((finrank 𝔽₂ U - 1) / 2 : ℕ) + i :=
    ⟨(z + ((finrank 𝔽₂ U - 1) / 2 : ℕ)).toNat, by omega⟩
  exact ⟨lt, ⟨i, by omega⟩, by simpa only [Int.cast_add, Int.cast_neg, Int.cast_natCast] using eq⟩

/-- **Inequality (8.2):** `rk(K | J) ≥ |K| / T` for every set `K` outside the arc `J`. -/
theorem Layout.rank_inequality (h : Layout n T R g s) (dim : 3 * n ≤ T * finrank 𝔽₂ U) {K : Finset ℕ}
    (outside : ∀ j ∈ K, 5 * g ≤ j ∧ j < (R + 5) * g) :
    T * #(arc n R g) + #K ≤ T * rk 𝕃 (𝕃.conjugateOn U) (arc n R g ∪ K) := by
  let part (t : ℕ) := K ∩ progression n (finrank 𝔽₂ U) t
  have cover : K ⊆ (Icc 1 T).biUnion part := fun j hj => by
    obtain ⟨t, ht, mem⟩ := progressions_cover dim ((outside j hj).2.trans_le (le_self_add.trans h.gap_ge))
    exact mem_biUnion.2 ⟨t, ht, mem_inter.2 ⟨hj, mem⟩⟩
  have each (t) (ht : t ∈ Icc 1 T) : #(arc n R g) + #(part t) ≤ rk 𝕃 (𝕃.conjugateOn U) (arc n R g ∪ K) := by
    have disjoint : Disjoint (arc n R g) (part t) := disjoint_left.2 fun j inside hj => by
      have := (mem_filter.1 inside).2
      have := outside j (mem_inter.1 hj).1
      omega
    rw [← card_union_of_disjoint disjoint, (linearIndepOn_iff_rk 𝕃 _ _).1 ((h.independent 𝕃 U ht).mono
      (union_subset (h.arc_subset_progression dim (mem_Icc.1 ht).2) inter_subset_right))]
    exact (isSubmodular_rk 𝕃 _).mono (union_subset_union_right inter_subset_left)
  have total := sum_le_sum each
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at total
  exact (Nat.add_le_add_left ((card_le_card cover).trans card_biUnion_le) _).trans total

end AffineExtractors

import AC0OfParities.Blocks
import AC0OfParities.Matching.OnePart
import AC0OfParities.Matching.TwoParts

/-!
# Why the advantage is exponentially small

Group the blocks into parts. Each part has a switch that leaves over only the basis vectors whose walk ends near zero
(`OnePart`). Together they leave over only those for which *all* the walks end near zero (`TwoParts`). Half of the rest are
errors (`Switch`).
-/

namespace AC0OfParities.AdaptedBasis

open Submodule

variable {X : Type} [Fintype X] [DecidableEq X] {D κ θ m n : ℕ} {f : X → ZMod 2} {δ : X → ℤ}

/-- The ring of two parts is spanned by the products of members of their rings. -/
theorem product_subset (b : Fin (m + n) → AdaptedBasis D f) : ((product b).Λ : Set ((Fin (m + n) → X) → ℝ)) ⊆
    span (𝓡 D) (Set.image2 (times (Fin.appendEquiv (α := X) m n).symm)
      (product fun i => b (Fin.castAdd n i)).Λ (product fun i => b (Fin.natAdd m i)).Λ) := by
  refine span_mono (R := 𝓡 D) ?_
  rintro _ ⟨τ, rfl⟩
  exact ⟨_, u_mem _ fun i => τ (Fin.castAdd n i), _, u_mem _ fun i => τ (Fin.natAdd m i),
    funext fun z => (Fin.prod_univ_add fun i => (b i).u (τ i) (z i)).symm⟩

variable [Nonempty X] [NeZero D]

/-- The probability that a walk of `n` steps ends within `θ` of zero. -/
noncomputable def nearZero (δ : X → ℤ) (θ n : ℕ) : ℝ := (unif (Fin n → X)).pr fun τ => |∑ i, δ (τ i)| ≤ θ

/-- The switch for many parts, of the given lengths. -/
theorem exists_switch (far : 2 * κ + 1 ≤ θ + D) (parts : List ℕ) (total : parts.sum = m) (b : Fin m → AdaptedBasis D f)
    (steps : ∀ i, (b i).δ = δ) : Nonempty (Switch D (ϖ D ^ (κ + 1)) ((product b).Λ : Set ((Fin m → X) → ℝ))
      (fun z => ∑ i, f (z i)) (parts.map (nearZero δ θ)).prod) := by
  induction parts generalizing m with
  | nil =>
    obtain rfl : 0 = m := total
    convert Nonempty.intro ((product b).switch θ far) using 2
    simp [product]
  | cons n parts ih =>
    obtain rfl : n + parts.sum = m := total
    have first := (product fun i => b (Fin.castAdd parts.sum i)).switch θ far
    obtain ⟨rest⟩ := ih rfl (fun i => b (Fin.natAdd n i)) fun _ => steps _
    have both := (first.twoParts (Fin.appendEquiv n parts.sum).symm rest fun z => Fin.sum_univ_add (f <| z ·)).ofSpan
      (product_subset b)
    convert Nonempty.intro both using 2
    simp only [List.map_cons, List.prod_cons, nearZero, product, steps]

variable (b : Fin m → AdaptedBasis D f) (steps : ∀ i, (b i).δ = δ) {P : (Fin m → X) → ℝ}
include steps

/-- The advantage is at most half the probability that all the walks end near zero. -/
theorem pr_eq_bit_le (far : 2 * κ + 1 ≤ θ + D) (hP : ϖ D ^ κ • P ∈ (product b).Λ) {parts : List ℕ} (total : parts.sum = m) :
    ((unif _).pr fun z => P z = (∑ i, f (z i)).val) ≤ 1 / 2 + (parts.map (nearZero δ θ)).prod / 2 := by
  obtain ⟨s⟩ := exists_switch far parts total b steps
  exact s.pr_eq_bit_le hP

/-- If walks of `L` or more steps end far from zero at least half of the time, each further `L` blocks halve the advantage. -/
theorem pr_eq_bit_le_half_pow (far : 2 * κ + 1 ≤ θ + D) (hP : ϖ D ^ κ • P ∈ (product b).Λ) {L k : ℕ}
    (long : ∀ n, L ≤ n → nearZero δ θ n ≤ 1 / 2) (enough : k * L ≤ m) :
    ((unif _).pr fun z => P z = (∑ i, f (z i)).val) ≤ 1 / 2 + 1 / 2 ^ (1 + k) := by
  obtain _ | k := k
  · exact (Law.pr_le_one _ _).trans (by norm_num)
  rw [Nat.succ_mul] at enough
  calc _ ≤ 1 / 2 + nearZero δ θ (m - k * L) * nearZero δ θ L ^ k / 2 := by
        simpa only [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate] using
          pr_eq_bit_le b steps far hP (parts := (m - k * L) :: .replicate k L) (by simp; omega)
    _ ≤ 1 / 2 + 1 / 2 * (1 / 2) ^ k / 2 := by
        have : 0 ≤ nearZero δ θ L := Law.pr_nonneg _ _
        gcongr
        exacts [long _ (by omega), long L le_rfl]
    _ = _ := by rw [one_div_pow]; ring

end AC0OfParities.AdaptedBasis

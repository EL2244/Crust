import RandomShortening.Fixed.Uniform
import RandomShortening.NextRow

/-!
# From the next row to the whole minor (Section 11)

Since the next row looks uniform, the last rows of the pool can be replaced by uniform vectors, one at a time. Those
already replaced count as further kept vectors. When enough have been replaced, the easy case applies.

What kept vectors with span `Y` see of a pool with span `U` is the intersection `U ⊓ Y`.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Finite V]

variable (F) in
/-- The span of `b` rows and `j` uniform vectors. -/
def mixedSpan (ν : Law V) (b j : ℕ) : Law (Submodule F V) :=
  (randomSpan F (unif V) j).bind fun S => (randomSpan F ν b).map (· ⊔ S)

/-- A code is suitable if it is large, and its bias is small enough for the parameters and for its dimension. -/
structure Suitable (p : Params F) {k₀ : ℕ} (β : ℝ) (ν : Law (Fin k₀ → F)) : Prop where
  smallBias : SmallBias F β ν
  β_nonneg : 0 ≤ β
  β_le : β ≤ p.β
  independent : k₀ * β ≤ 1 / p.N
  large : 2 ^ p.κ ≤ k₀

variable {p : Params F} {k₀ : ℕ} {β : ℝ} {ν : Law (Fin k₀ → F)}

theorem Suitable.flat (h : Suitable p β ν) : Flat F β ν := h.smallBias.flat h.β_nonneg

omit [Fintype F] in
theorem Suitable.mul_bias_le (h : Suitable p β ν) {b : ℕ} (hb : b ≤ k₀) : b * β ≤ 1 / p.N :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) h.β_nonneg).trans h.independent

/-- One more row can be replaced by a uniform vector. -/
theorem Suitable.replace_one (h : Suitable p β ν) {b j : ℕ} (hb : b ≤ k₀) (late : 2 * (k₀ - b) ≤ p.N)
    (Y : Submodule F (Fin k₀ → F)) (hY : finrank F Y + j ≤ p.N) :
    Close (9 / p.N) ((mixedSpan F ν (b + 1) j).map (· ⊓ Y)) ((mixedSpan F ν b (j + 1)).map (· ⊓ Y)) := by
  simp only [mixedSpan, randomSpan_succ, Law.bind_map, Law.bind_bind]
  refine Close.bind_support _ fun S hS => ?_
  have small := (finrank_add_le_finrank_add_finrank Y S).trans
    ((Nat.add_le_add_left (finrank_le_of_mem_randomSpan hS) _).trans hY)
  have seen (U : Submodule F (Fin k₀ → F)) : ((U.comap (Y ⊔ S).subtype).map (Y ⊔ S).subtype ⊔ S) ⊓ Y = (U ⊔ S) ⊓ Y := by
    rw [map_comap_subtype]
    refine le_antisymm (inf_le_inf_right _ (sup_le_sup_right inf_le_right _)) fun y ⟨hy, inY⟩ => ⟨?_, inY⟩
    obtain ⟨u, hu, s, hs, rfl⟩ := mem_sup.1 hy
    exact add_mem_sup ⟨add_sub_cancel_right u s ▸ sub_mem (mem_sup_left inY) (mem_sup_right hs), hu⟩ hs
  have := (next_row_looks_uniform p h.smallBias h.β_nonneg h.β_le h.independent h.large late small (Y ⊔ S).subtype).map
    fun R => (R.map (Y ⊔ S).subtype ⊔ S) ⊓ Y
  simp only [Nat.sub_sub_self hb, Law.bind_map, Law.map_map, seen] at this
  have reorder : ((randomSpan F ν b).bind fun U => (unif _).map fun x => (U ⊔ span F {x} ⊔ S) ⊓ Y) =
      (unif _).bind fun x => (randomSpan F ν b).map fun U => (U ⊔ (S ⊔ span F {x})) ⊓ Y := by
    simp only [sup_assoc, fun x => sup_comm (span F {x}) S]
    exact Law.bind_comm ..
  rwa [reorder] at this

/-- **The last rows of the pool are as good as uniform vectors.** -/
theorem Suitable.replace (h : Suitable p β ν) {b j : ℕ} (hb : b + j ≤ k₀) (late : 2 * (k₀ - b) ≤ p.N)
    (Y : Submodule F (Fin k₀ → F)) (hY : finrank F Y + j ≤ p.N) :
    Close (j * (9 / p.N)) ((randomSpan F ν (b + j)).map (· ⊓ Y)) ((mixedSpan F ν b j).map (· ⊓ Y)) := by
  have := Close.hybrid (fun i => (mixedSpan F ν (b + j - i) i).map (· ⊓ Y)) (e := fun _ => 9 / p.N) (n := j) fun i hi => by
    rw [show b + j - i = b + j - (i + 1) + 1 by omega]
    exact h.replace_one (by omega) (by omega) Y (by omega)
  simpa [show mixedSpan F ν (b + j) 0 = randomSpan F ν (b + j) by simp [mixedSpan, randomSpan_zero]] using this

/-- If the rows of the pool leave dimension `k + j`, comfortably above the number of kept vectors, then these stay
linearly independent and the `j` uniform vectors that follow make the minor random. -/
theorem minor_of_mixed_pool (flat : Flat F β ν) (hβ : 0 ≤ β) {n b j k z : ℕ} (size : b + (k + j) = k₀)
    (room : n + z ≤ k + j) {J : Fin n → Fin k₀ → F} (independent : LinearIndependent F J) :
    Close (2 / (Nat.card F : ℝ) ^ (k + 1) + 2⁻¹ ^ j + 2 * (2⁻¹ ^ z + b * β))
      ((mixedSpan F ν b j).map (minorOfSpan J)) (randomCode F n k) := by
  have rank : finrank F (rowSpan F J) = n := (finrank_span_eq_card independent).trans (Fintype.card_fin n)
  have dependent := flat.pr_dependent_le (ι := Fin b) hβ (rowSpan F J) (room := z) (by simp [codim]; omega)
  rw [Fintype.card_fin] at dependent
  rw [show mixedSpan F ν b j = (ν.iid (Fin b)).bind fun u => (randomSpan F (unif _) j).map (rowSpan F u ⊔ ·) from
    Law.bind_comm .., Law.bind_map, ← (ν.iid (Fin b)).bind_const (randomCode F n k)]
  refine (Close.bind_of_bad _ (by positivity) fun u generic => ?_).mono (add_le_add le_rfl dependent)
  have h₁ := finrank_sup_add_finrank_inf_eq (rowSpan F J) (rowSpan F u)
  have h₂ : finrank F (rowSpan F u) ≤ b := (finrank_range_le_card u).trans (Fintype.card_fin b).le
  obtain ⟨ψ, onto, ker⟩ := exists_onto_ker_eq (ω := k + j) (rowSpan F u) (by omega)
  have still : LinearIndependent F (ψ ∘ J) :=
    independent.map (ker ▸ disjoint_iff.2 (finrank_eq_zero.1 (by change finrank F ↥(rowSpan F J ⊓ _) = 0; omega)))
  have easy := minor_of_uniform_pool still rfl
  rw [← unif_map_onto onto, randomSpan_map] at easy
  have kept : Fintype.linearCombination F (ψ ∘ J) = ψ ∘ₗ Fintype.linearCombination F J :=
    LinearMap.ext fun c => by simp [Fintype.linearCombination_apply]
  simpa only [Law.map_map, minorOfSpan, relationsMod, kept, relations_map, ker] using easy

/-- **The minor is random.** -/
theorem Suitable.minor (h : Suitable p β ν) {n n' k : ℕ} (hN : 6 * n ≤ p.N) (hk : k ≤ n) (hn' : n' ≤ n)
    {J : Fin n' → Fin k₀ → F} (independent : LinearIndependent F J) :
    Close ((18 * n + 2) / p.N + 3 * 2⁻¹ ^ n + 2 / (Nat.card F : ℝ) ^ (k + 1))
      ((randomSpan F ν (k₀ - k)).map (minorOfSpan J)) (randomCode F n' k) := by
  have large : p.N ≤ k₀ := p.N_le_two_pow.trans h.large
  obtain ⟨b, size⟩ : ∃ b, b + (k + 2 * n) = k₀ := ⟨k₀ - (k + 2 * n), by omega⟩
  have rank : finrank F (rowSpan F J) ≤ n' := (finrank_range_le_card J).trans (Fintype.card_fin n').le
  have seen (U : Submodule F (Fin k₀ → F)) : minorOfSpan J (U ⊓ rowSpan F J) = minorOfSpan J U :=
    congrArg perp (Submodule.ext fun c => and_iff_left ((Fintype.range_linearCombination F J).le ⟨c, rfl⟩))
  have replaced := (h.replace (b := b) (j := 2 * n) (by omega) (by omega) (rowSpan F J) (by omega)).map (minorOfSpan J)
  simp only [Law.map_map, seen, show b + 2 * n = k₀ - k by omega] at replaced
  refine (replaced.trans (minor_of_mixed_pool h.flat h.β_nonneg size (z := n) (by omega) independent)).mono ?_
  have h₁ := h.mul_bias_le (b := b) (by omega)
  have h₂ : (2⁻¹ : ℝ) ^ (2 * n) ≤ 2⁻¹ ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [show (18 * n + 2 : ℝ) / p.N = (2 * n : ℕ) * (9 / p.N) + 2 * (1 / p.N) by push_cast; ring]
  linarith only [h₁, h₂]

end RandomShortening

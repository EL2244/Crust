import Mathlib

/-!
# Cutting few wires to make a circuit shallow

Write the levels of the nodes in base `B`, and sort the wires by the highest digit in which the levels of their two ends
differ. If we cut the wires of one digit, that digit can be deleted from all the levels. Some digit has few wires.
-/

namespace RigidMatrices

open Finset

/-- **Depth reduction.** Let each wire `w` lead from the level `low w` to a higher level `high w`. Cutting a fraction
`1 / j` of the wires reduces the depth from `D ≥ B ^ j` to `2 D / B`. -/
theorem depth_reduction {Wire : Type} [Fintype Wire] (low high : Wire → ℕ) (rises : ∀ w, low w < high w) {B D j : ℕ}
    (base : 0 < B) (digits : 0 < j) (deep : B ^ j ≤ D) :
    ∃ (cut : Finset Wire) (relabel : ℕ → ℕ), j * #cut ≤ Fintype.card Wire ∧ (∀ a ≤ D, relabel a ≤ 2 * D / B) ∧
      ∀ w ∉ cut, relabel (low w) < relabel (high w) := by
  classical
  let cut (t : ℕ) : Finset Wire := {w | low w / B ^ (t + 1) = high w / B ^ (t + 1) ∧ low w / B ^ t ≠ high w / B ^ t}
  have once {w t t'} (h : w ∈ cut t) (h' : w ∈ cut t') : t' ≤ t := by
    by_contra! lt
    apply (mem_filter.1 h').2.2
    rw [← Nat.add_sub_of_le (show t + 1 ≤ t' from lt), Nat.pow_add, ← Nat.div_div_eq_div_mul, (mem_filter.1 h).2.1,
      Nat.div_div_eq_div_mul]
  obtain ⟨t, ht, least⟩ := (range j).exists_min_image (fun t => #(cut t)) ⟨0, mem_range.2 digits⟩
  have pos : 0 < B ^ t := Nat.pow_pos base
  refine ⟨cut t, fun a => B ^ t * (a / B ^ (t + 1)) + a % B ^ t, ?_, fun a ha => ?_, fun w uncut => ?_⟩
  · calc j * #(cut t) = ∑ _t' ∈ range j, #(cut t) := by simp
      _ ≤ ∑ t' ∈ range j, #(cut t') := sum_le_sum least
      _ = #((range j).biUnion cut) :=
        (card_biUnion fun _ _ _ _ ne => disjoint_left.2 fun _ h h' => ne (le_antisymm (once h' h) (once h h'))).symm
      _ ≤ Fintype.card Wire := card_le_univ _
  · have : B ^ t * B ≤ D := (Nat.pow_le_pow_right base (mem_range.1 ht)).trans deep
    have : B ^ t * B * (a / B ^ (t + 1)) ≤ a := Nat.mul_div_le a _
    have := Nat.mul_le_mul_right B (Nat.mod_lt a pos).le
    exact (Nat.le_div_iff_mul_le base).2 (by linarith)
  · dsimp only
    rcases (Nat.div_le_div_right (c := B ^ (t + 1)) (rises w).le).lt_or_eq with lt | e
    · linarith [Nat.mul_le_mul_left (B ^ t) (show _ + 1 ≤ _ from lt), Nat.mod_lt (low w) pos,
        Nat.zero_le (high w % B ^ t)]
    · have same : low w / B ^ t = high w / B ^ t := by simpa [cut, e] using uncut
      have := same ▸ Nat.div_add_mod (low w) (B ^ t)
      have := Nat.div_add_mod (high w) (B ^ t)
      have := rises w
      rw [e]
      omega

end RigidMatrices

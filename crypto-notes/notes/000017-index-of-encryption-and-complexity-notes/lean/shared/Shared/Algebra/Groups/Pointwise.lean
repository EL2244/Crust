import Shared.Algebra.Groups.Actions

/-!
# The symmetric group acting on subsets

After `open Pointwise`, `σ • s` is the image of `s` under `σ`, and so `stabilizer (Perm α) s` is the setwise stabilizer.
-/

open Finset MulAction Nat Pointwise

variable {α : Type*} [DecidableEq α]

namespace Equiv.Perm

theorem mem_orbit_finset_iff {s t : Finset α} : t ∈ orbit (Perm α) s ↔ #t = #s :=
  ⟨fun ⟨σ, e⟩ => e ▸ card_smul_finset σ s,
    fun h => (exists_map_finset_eq s t h.symm).imp fun σ e => (map_eq_image σ.toEmbedding s).symm.trans e⟩

variable [Fintype α]

/-- The setwise stabilizer of `k` out of `n` points has order `k! (n - k)!`. -/
theorem card_stabilizer_finset (s : Finset α) :
    Nat.card (stabilizer (Perm α) s) = (#s)! * (Fintype.card α - #s)! := by
  have h := ncard_orbit_mul_card_stabilizer (Perm α) s
  have e : orbit (Perm α) s = ↑(powersetCard #s (univ : Finset α)) := by ext; simp [mem_orbit_finset_iff]
  rw [e, Set.ncard_coe_finset, card_powersetCard, Finset.card_univ, Nat.card_eq_fintype_card (α := Perm α),
    Fintype.card_perm, ← choose_mul_factorial_mul_factorial s.card_le_univ, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (choose_pos s.card_le_univ) h

/-- A uniform permutation sends a set to a uniform set of the same size. -/
theorem sum_image {M : Type*} [AddCommMonoid M] (s : Finset α) (f : Finset α → M) :
    ∑ σ : Perm α, f (s.image σ) = ((#s)! * (Fintype.card α - #s)!) • ∑ t ∈ powersetCard #s univ, f t := by
  refine (sum_smul_eq_sum_orbit (Perm α) s f).trans ?_
  rw [card_stabilizer_finset]
  congr 2
  ext t
  simpa [mem_orbit_iff] using mem_orbit_finset_iff (s := s) (t := t)

end Equiv.Perm

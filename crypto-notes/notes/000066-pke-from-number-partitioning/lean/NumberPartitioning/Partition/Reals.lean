import NumberPartitioning.Partition.Signs
import NumberPartitioning.Background.UniformReals
import NumberPartitioning.Background.Translation
import NumberPartitioning.Background.Polynomial

/-! # From the grid to real numbers -/

namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum

/-- A circuit that partitions numbers of `3m` bits partitions real numbers, if it is given their leading digits. Truncation
adds at most `N` steps of the grid to the discrepancy. -/
theorem from_grid_to_reals (a : ℕ) : ∃ c : ℕ, ∀ {N m d : ℕ} {p : ℝ}, PartitionsGrid N (3 * m) d p (N * m ^ a) →
    2 ≤ m → 1 ≤ N → N ≤ 2 ^ m → CanPartition N (3 * m + 1) (N * m ^ c) ((d + N) / 2 ^ (3 * m)) (p - 1 / 2 ^ (2 * m)) := by
  obtain ⟨b, reading⟩ : ∃ b : ℕ, ∀ {N m : ℕ} {F : (Fin N → ZMod (2 ^ (3 * m))) → Law (Fin N → Coeff 1)},
      HasQuantumCirc F (N * m ^ a) → 2 ≤ m → 1 ≤ N →
        HasQuantumCirc (fun d : Fin N → Str (3 * m + 1) => F fun i => numberOf (d i)) (N * m ^ b) := by
    apply Exists.intro
    intro N m F size hm hN
    apply (size.comp enoughGates (hasCirc_family fun i => hasCirc_numberOf (Nat.pow_le_pow_right two_pos (3 * m).le_succ)
      (3 * m).lt_add_one (hasCirc_wiring (IsProj.apply i)))).mono
    rw [Nat.succ_eq_add_one]
    polynomial [len_zmod_le (le_refl (2 ^ (3 * m)))]
  obtain ⟨c, translate⟩ := translating_gates b
  refine ⟨c, fun {N m d p} ⟨F, size, often⟩ hm hN short => ?_⟩
  obtain ⟨A, size', close⟩ := translate (reading size hm hN) hm hN short
  refine ⟨A, size', (sub_le_sub_right often _).trans ?_⟩
  rw [experiment, Law.pr_bind, ← Law.ex_const (unif (Fin N → ZMod (2 ^ (3 * m)))) (1 / 2 ^ (2 * m)), ← Law.ex_sub]
  refine ex_le_integral (integrable_success A _) (fun _ => Law.pr_nonneg _ _) fun grid a mem leading => ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat] at leading
  have near := close fun i => leadingDigits (3 * m + 1) (a i)
  simp only [numberOf_digits (mem _), leading, ZMod.natCast_zmod_val] at near
  rw [sub_le_iff_le_add, Law.pr_map]
  refine le_trans (Law.pr_mono _ fun x ⟨signed, small⟩ => ?_) (near.pr_le _)
  exact ⟨signed, abs_combination_le x (fun i => (mem i).1) (by simpa only [leading, signedSum] using small)⟩

end NumberPartitioning

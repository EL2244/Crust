import NumberPartitioning.Partition.SignedSums
import NumberPartitioning.Background.Retry
import NumberPartitioning.Background.Polynomial

/-! # Making a correction term reliably

The size of a signed sum can be checked, so a circuit can try many fresh blocks and keep the first success. -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset
variable {κ : Type} [Fintype κ] {G T : ℕ}

/-- The signs `x` on the block `t`, with the other blocks left out. -/
def onBlock (t : Fin T) (x : κ → Coeff 1) (p : Fin T × κ) : Coeff 1 := if p.1 = t then x p.2 else 0

theorem signedSum_onBlock (t : Fin T) (x : κ → Coeff 1) (A : Fin T × κ → ZMod G) :
    signedSum (onBlock t x) A = signedSum x fun k => A (t, k) := by
  rw [signedSum, Fintype.sum_prod_type, sum_eq_single_of_mem t (mem_univ t) fun t' _ ne => by simp [onBlock, ne]]
  simp only [onBlock, ite_true, signedSum]

/-- If one trial succeeds with probability `p ≥ n / T`, then `T` trials on fresh blocks fail with probability at most
`2 ^ (-n)`. Here `Z` bounds the number of numbers used, and the gates outside the trials are counted generously. -/
theorem repeating_trials : ∃ c : ℕ, ∀ {κ : Type} [Fintype κ] {G τ u s : ℕ} [NeZero G] {p : ℝ} (m T n Z : ℕ),
    FindsSum G κ τ u p s → n ≤ T * p → 2 ≤ m → 1 ≤ Z → T ≤ Z → Fintype.card κ ≤ Z → T * Fintype.card κ ≤ Z →
      2 * (Z * G) < 2 ^ m → FindsSum G (Fin T × κ) τ u (1 - 1 / 2 ^ n) (T * s + Z ^ 2 * m ^ c) := by
  apply Exists.intro
  rintro κ _ G τ u s _ p m T n Z ⟨F, size, often⟩ enough hm hZ hT hκ length room
  refine ⟨withCalls F (fun A t k => A (t, k)) fun A x =>
    firstSuccess (fun z => IsAbout τ u (signedSum z A)) fun t => onBlock t (x t), ?_, ?_⟩
  · have hq : 2 ^ m ≤ 2 ^ m := le_rfl
    have hG : G ≤ 2 ^ m := by have := Nat.le_mul_of_pos_left G hZ; omega
    have small (z : Fin T × κ → Coeff 1) (A : Fin T × κ → ZMod G) : 2 * (signedSum z A).natAbs < 2 ^ m := by
      have := (natAbs_signedSum_le z A).trans (Nat.mul_le_mul_right G (le_trans (by simp) length))
      omega
    apply Shared.Quantum.HasQCirc.mono
    · apply hasQuantumCirc_withCalls size
      · circuit []
      · apply hasCirc_firstSuccess
        · intro t
          apply hasTest_isAbout hq fun _ => small _ _
          simp only [cast_signedSum, onBlock]
          circuit [hasCirc_natCast_val]
        · unfold onBlock
          circuit []
    · rw [Fintype.card_fin]
      apply Nat.add_le_add_left
      polynomial [length, hT, hκ, len_zmod_le hG, Coeff.len_le 1]
  · have all_fail := pr_all_fail_le (experiment F) (fun e => IsAbout τ u (signedSum e.2 e.1))
      (enough.trans (mul_le_mul_of_nonneg_left often (Nat.cast_nonneg T)))
    rw [Law.iid, ← experiments_on_blocks Function.injective_id fun _ => F] at all_fail
    rw [sub_le_comm, ← Law.pr_not]
    refine le_trans (Law.ex_mono (unif (Fin T × κ → ZMod G)) fun A => ?_) all_fail
    exact Law.pr_mono (Law.pi fun t => F fun k => A (t, k)) fun x fails t succeeds =>
      fails (firstSuccess_spec (ok := fun z => IsAbout τ u (signedSum z A)) t (by rwa [signedSum_onBlock]))

end NumberPartitioning

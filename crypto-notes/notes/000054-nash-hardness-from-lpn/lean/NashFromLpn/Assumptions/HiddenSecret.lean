import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Noise.Local
import Shared.Probability.Fourier.Bias
import Shared.Probability.Part

/-!
# What Goldreich's function and sparse LPN have in common

Under either assumption, the outputs of some predicate, with or without noise, hide the secret. Unlike one-wayness, this plainly
stays true if we drop outputs or add noise.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

variable {k n m m' S T : ℕ} {P : Str k → F2} {μ μ' : ℝ}

/-- The guess is the secret `x`, or its complement if `P` cannot tell a string from its complement. -/
def IsSecret (P : Str k → F2) (x guess : Str n) : Prop := guess = x ∨ (∀ z, P (z + 1) = P z) ∧ guess = x + 1

/-- From `m` outputs of `P` on uniform tuples, each flipped with probability `μ`, circuits of size `S` find the secret with
probability at most 1/2. -/
def SecretIsHidden (P : Str k → F2) (μ : ℝ) (n m S : ℕ) [NeZero n] : Prop :=
  ∀ A : Tuples n m k × Str m → Str n, HasCirc A S → ((unif (Tuples n m k)).ex fun G => (unif (Str n)).ex fun x =>
    (bernoulliBits (Fin m) μ).pr fun e => IsSecret P x (A (G, localFunction P G x + e))) ≤ 1 / 2

variable [NeZero n]

/-! ## The two assumptions -/

/-- The secret is a preimage. -/
theorem secretIsHidden_of_oneWay (h : OneWayFamily (unif (Tuples n m k)) (localFunction P) S (1 / 2)) :
    SecretIsHidden P 0 n m S := fun A small => by
  have noiseless : bernoulliBits (Fin m) 0 = .pure 0 := by rw [bernoulliBits, bernoulliBit, coin_zero]; exact Law.pi_pure 0
  rw [noiseless]
  refine le_trans (Law.ex_mono _ fun G => Law.pr_mono (unif (Str n)) fun x found => ?_) (h A small)
  beta_reduce at found
  rw [add_zero] at found
  rcases found with same | ⟨even, complement⟩
  · rw [same]
  · rw [complement]
    exact funext fun i => even fun j => x (G i j)

/-- For a constant predicate, every string is a preimage. -/
theorem not_constant_of_oneWay (h : OneWayFamily (unif (Tuples n m k)) (localFunction P) S (1 / 2)) : ∃ z z', P z ≠ P z' := by
  by_contra! constant
  have inverts (G : Tuples n m k) (x : Str n) : localFunction P G 0 = localFunction P G x ↔ True :=
    iff_true_intro (funext fun _ => constant ..)
  have := h (fun _ => 0) (IsProj.const _).hasCirc
  norm_num [inverts] at this

/-- Sparse LPN is the case where the predicate is the parity. -/
theorem secretIsHidden_of_sparseLpn (h : ∀ A : Tuples n m k × Str m → Str n, HasCirc A S →
    ((plantedLocal (unif _) (noisyXor μ)).pr fun (seen, x) => A seen = x ∨ A seen = x + 1) ≤ 1 / 2) :
    SecretIsHidden (fun z : Str k => ∑ j, z j) μ n m S := fun A small => by
  refine le_trans ?_ (h A small)
  simp only [plantedLocal_noisyXor, incidence_mulVec, Law.pr_bind, Law.pr_map]
  exact Law.ex_mono _ fun G => Law.ex_mono _ fun x => Law.pr_mono _ fun e => Or.imp_right And.right

/-! ## Making the problem harder -/

namespace SecretIsHidden

theorem fewer (h : SecretIsHidden P μ n m S) (le : m' ≤ m) : SecretIsHidden P μ n m' S := fun A small => by
  rw [← law_restrict (Ω := Fin k → Fin n) (Fin.castLE_injective le), bernoulliBits, Law.iid,
    ← Law.pi_map_comp (fun _ => bernoulliBit μ) (Fin.castLE_injective le)]
  exact h (fun p => A (fun i => p.1 (i.castLE le), fun i => p.2 (i.castLE le))) (small.comp_proj (by fun_prop))

theorem noisier (h : SecretIsHidden P μ n m T) (nonneg : 0 ≤ μ) (le : μ ≤ μ') (half : μ' ≤ 1 / 2) (size : S + m ≤ T) :
    SecretIsHidden P μ' n m S := fun A small => by
  obtain ⟨extra, -, -, sum⟩ := exists_bernoulli_add (ι := Fin m) nonneg le half
  simp only [sum, Law.pr_bind, Law.pr_map, Law.ex_comm _ (bernoulliBits (Fin m) extra), ← add_assoc]
  have shift (e : Str m) : HasCirc (fun p : Tuples n m k × Str m => (p.1, p.2 + e)) m :=
    ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((IsProj.id.snd.hasCirc (s := 0)).add ((IsProj.const e).hasCirc (s := 0)))).mono
      (by simp)
  exact Law.ex_le_const _ fun e => h (fun p => A (p.1, p.2 + e)) ((small.comp (shift e)).mono size)

end SecretIsHidden
end NashFromLpn

import MinRankToLPN.Ending.Coordinates
import Shared.Probability.Concentration.Binomial

/-!
# The right hyperplane and the right number of errors

Suppose that each equation is uniform in a subspace, that all these subspaces contain `U`, and that most are equal to it. Adding the first
few vectors of a basis enlarges `U` to a hyperplane, after which every equation is correct or uniform. Overwriting the first few
equations raises the number of uniform ones to any value that we like, and a shuffle erases everything but that number. The reduction
has to guess both lengths.
-/

noncomputable section
namespace MinRankToLPN.Ending
open PlainMinRank Conditioning Submodule Module

variable {K R : Type} [Field K] [AddCommGroup R] [Module K R] [Finite R] {D : ℕ} {π : ℝ}

/-- Add a uniform element of `U ω` to the equation at `ω`. -/
def blur (U : Fin D → Submodule K R) (v : Fin D → R) : Law (Fin D → R) := Law.pi fun ω => coset (U ω) (v ω)

theorem blur_bind (U U' : Fin D → Submodule K R) (v : Fin D → R) :
    (blur U v).bind (blur U') = blur (fun ω => U ω ⊔ U' ω) v := by
  simp only [blur, ← coset_bind, Law.pi_bind]
  rfl

theorem blur_isReduction (U : Fin D → Submodule K R) : IsReduction (blur U) :=
  ⟨.pi fun ω => .coset _ ((AffineIn.refl _).additive (fun v : Fin D → R => v ω) fun _ _ => rfl),
    by simpa only [blur, top_sup_eq, coset_top, ← unif_pi] using blur_bind (fun _ => ⊤) U 0⟩

/-- Permute the positions uniformly. -/
def shuffle (v : Fin D → R) : Law (Fin D → R) := law fun (σ : Equiv.Perm (Fin D)) ω => v (σ ω)

omit [AddCommGroup R] [Finite R] in
theorem pi_shuffle (μ : Fin D → Law R) :
    (Law.pi μ).bind shuffle = (unif (Equiv.Perm (Fin D))).bind fun σ => Law.pi fun ω => μ (σ ω) :=
  (Law.bind_comm (Law.pi μ) (unif (Equiv.Perm (Fin D))) _).trans (Law.bind_congr _ fun σ => Law.pi_map_comp μ σ.injective)

omit [AddCommGroup R] [Finite R] in
/-- A shuffle erases the order of independent samples. -/
theorem pi_shuffle_congr {μ ν : Fin D → Law R} (σ : Equiv.Perm (Fin D)) (h : ∀ ω, μ ω = ν (σ ω)) :
    (Law.pi μ).bind shuffle = (Law.pi ν).bind shuffle := by
  rw [pi_shuffle, pi_shuffle, ← bind_unif_comp (law_mul_left σ) fun τ => Law.pi fun ω => ν (τ ω)]
  exact (unif (Equiv.Perm (Fin D))).bind_congr fun τ => congrArg Law.pi (funext fun ω => by rw [h, Equiv.Perm.mul_apply])

theorem shuffle_isReduction : IsReduction (shuffle (R := R) (D := D)) where
  affine := RandomAffine.of_coins (unif (Equiv.Perm (Fin D))) (fun (v : Fin D → R) (σ : Equiv.Perm (Fin D)) ω => v (σ ω)) fun σ =>
    (AffineIn.refl _).additive (fun (v : Fin D → R) ω => v (σ ω)) fun _ _ => rfl
  uniform := by rw [unif_pi, pi_shuffle, Law.bind_const]

/-- Some initial segment of a basis completes `U` to a hyperplane, which misses the next vector of the basis. -/
theorem exists_hyperplane {n : ℕ} (b : Basis (Fin n) K R) {U : Submodule K R} (proper : U ≠ ⊤) :
    ∃ (j : Fin n) (θ : Dual K R), θ (b j) = 1 ∧ U ⊔ b.flag j.castSucc = LinearMap.ker θ := by
  obtain ⟨j, before, after⟩ : ∃ j : Fin n, U ⊔ b.flag j.castSucc ≠ ⊤ ∧ U ⊔ b.flag j.succ = ⊤ := by
    by_contra! step
    exact Fin.induction (motive := fun j => U ⊔ b.flag j ≠ ⊤) (by simpa) step (Fin.last n) (by simp)
  rw [b.flag_succ, sup_left_comm] at after
  obtain ⟨θ, one, zero⟩ := exists_dual_eq_one_of_notMem (S := U ⊔ b.flag j.castSucc) (v := b j) fun mem =>
    before (by rwa [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 mem)] at after)
  refine ⟨j, θ, one, le_antisymm zero fun r hr => ?_⟩
  obtain ⟨_, multiple, u, hu, rfl⟩ := mem_sup.1 (after.ge (mem_top (x := r)))
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 multiple
  obtain rfl : c = 0 := by simpa [zero u hu, one] using hr
  simpa using hu

open Finset in
/-- Adding the positions `0, 1, 2, …` to a set passes through every larger size. -/
theorem exists_prefix (N : Finset (Fin D)) {w : ℕ} (low : #N ≤ w) (high : w ≤ D) :
    ∃ p : Fin (D + 1), #{ω | ω ∈ N ∨ ω.val < p.val} = w := by
  have reach (n : ℕ) (hn : n ≤ D) (h : w ≤ #{ω | ω ∈ N ∨ ω.val < n}) : ∃ p : Fin (D + 1), #{ω | ω ∈ N ∨ ω.val < p.val} = w := by
    induction n with
    | zero => exact ⟨0, le_antisymm (by simpa using low) h⟩
    | succ n ih =>
      by_cases earlier : w ≤ #{ω | ω ∈ N ∨ ω.val < n}
      · exact ih (by omega) earlier
      refine ⟨⟨n + 1, by omega⟩, le_antisymm (le_trans ?_ (not_le.1 earlier)) h⟩
      refine (card_le_card fun ω => ?_).trans (card_insert_le ⟨n, hn⟩ _)
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      grind
  exact reach D le_rfl (by simpa using high)

/-- The equations in `N` are uniform, and the others are uniform in `H`. -/
def noisyAt (H : Submodule K R) (N : Finset (Fin D)) : Law (Fin D → R) := blur (fun ω => if ω ∈ N then ⊤ else H) 0

theorem noisyAt_shuffle (H : Submodule K R) {N N' : Finset (Fin D)} (same : N.card = N'.card) :
    (noisyAt H N).bind shuffle = (noisyAt H N').bind shuffle := by
  obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq N N' same
  have maps (ω : Fin D) : σ ω ∈ N.map σ.toEmbedding ↔ ω ∈ N := Finset.mem_map' σ.toEmbedding
  unfold noisyAt blur
  exact pi_shuffle_congr σ fun ω => by simp only [maps, Pi.zero_apply]

/-- With the right law for the number of overwritten equations, the errors become independent. -/
theorem exists_overwrite (H : Submodule K R) (N : Finset (Fin D)) (low : 0 ≤ π) (high : π ≤ 1) (few : N.card ≤ D * (π - π / 2)) :
    ∃ guess : Law (Fin (D + 1)), Close (Real.exp (-(2 * D * (π / 2) ^ 2)))
      (guess.bind fun p => (noisyAt H (Finset.univ.filter fun ω => ω ∈ N ∨ ω.val < p.val)).bind shuffle)
      ((noisyElement H π).iid (Fin D)) := by
  choose! p hp using fun (S : Finset (Fin D)) (le : N.card ≤ S.card) => exists_prefix N le (by simpa using S.card_le_univ)
  have target : (noisyElement H π).iid (Fin D) = (randomSubset (Fin D) π).bind (noisyAt H) := by
    simp [noisyElement, Law.iid, Law.pi_bind, randomSubset, noisyAt, blur]
  have symmetric : ((noisyElement H π).iid (Fin D)).bind shuffle = (noisyElement H π).iid (Fin D) := by
    rw [pi_shuffle, Law.bind_const]
  refine ⟨(randomSubset (Fin D) π).map p, ?_⟩
  rw [← symmetric, target, Law.map_bind, Law.bind_bind]
  refine (Close.of_bad _ (bad := fun S : Finset (Fin D) => S.card ≤ D * (π - π / 2)) fun S many => ?_).mono
    (hoeffding_binomial_lower low high D (by linarith))
  exact noisyAt_shuffle H (hp S (Nat.cast_le.1 (few.trans (not_le.1 many).le)))

/-- The subspaces `V ω` contain one proper subspace, and all but a fraction `α` of them are equal to it. -/
def MostlyEqual [NeZero D] (V : Fin D → Submodule K R) (α : ℝ) : Prop :=
  ∃ U ≠ ⊤, (∀ ω, U ≤ V ω) ∧ ((unif (Fin D)).pr fun ω => V ω ≠ U) ≤ α

/-- **Polynomially many reductions suffice to turn such equations into LPN.** -/
theorem exists_reductions [Finite K] [NeZero D] {k D' : ℕ} (dim : finrank K R ≤ k + 1) (le : D' ≤ D) (low : 0 ≤ π) (high : π ≤ 1) :
    ∃ κ : Fin (finrank K R) × Fin (D + 1) → (Fin D → R) → Law ((Fin D' → Fin k → K) × (Fin D' → K)),
      (∀ i, IsReduction (κ i)) ∧ ∀ V : Fin D → Submodule K R, MostlyEqual V (π / 2) → ∃ guess : Law _,
        Close (Real.exp (-(2 * D * (π / 2) ^ 2))) (guess.bind fun i => (blur V 0).bind (κ i)) (fieldLPN K k D' π) := by
  classical
  let b := Module.finBasis K R
  choose toLPN reduction correct using fun j => exists_toLPN (b.ne_zero j) dim le π
  let enlarge (j : Fin (finrank K R)) (p : ℕ) := blur fun ω : Fin D => if ω.val < p then ⊤ else b.flag j.castSucc
  refine ⟨fun i v => ((enlarge i.1 i.2 v).bind shuffle).bind (toLPN i.1),
    fun i => ((blur_isReduction _).comp shuffle_isReduction).comp (reduction i.1), ?_⟩
  rintro V ⟨U, proper, above, few⟩
  obtain ⟨j, θ, one, kernel⟩ := exists_hyperplane b proper
  let N : Finset (Fin D) := {ω | V ω ⊔ b.flag j.castSucc ≠ LinearMap.ker θ}
  have maximal : IsCoatom (LinearMap.ker θ) := θ.isCoatom_ker_of_surjective fun c => ⟨c • b j, by simp [one]⟩
  have enlarged (p : ℕ) :
      (blur V 0).bind (enlarge j p) = noisyAt (LinearMap.ker θ) (Finset.univ.filter fun ω => ω ∈ N ∨ ω.val < p) := by
    refine (blur_bind _ _ _).trans (congrArg (blur · 0) (funext fun ω => ?_))
    by_cases early : ω.val < p
    · simp [early]
    by_cases same : V ω ⊔ b.flag j.castSucc = LinearMap.ker θ
    · simp [early, N, same]
    · simpa [early, N, same] using maximal.2 _ ((kernel.ge.trans (sup_le_sup_right (above ω) _)).lt_of_ne' same)
  have differs (ω : Fin D) (h : ω ∈ N) : V ω ≠ U := fun equal => by simp [N, equal, kernel] at h
  have small : (unif (Fin D)).pr (· ∈ N) ≤ π / 2 := (Law.pr_mono _ differs).trans few
  rw [pr_unif_mem, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos D))] at small
  obtain ⟨guess, close⟩ := exists_overwrite (LinearMap.ker θ) N low high (by linarith)
  simp only [← enlarged] at close
  exact ⟨guess.map (j, ·), correct j θ one ▸ close.bind_left (toLPN j)⟩

end MinRankToLPN.Ending

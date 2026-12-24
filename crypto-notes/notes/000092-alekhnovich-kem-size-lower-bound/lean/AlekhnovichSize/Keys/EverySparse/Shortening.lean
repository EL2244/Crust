import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Keys.EverySparse.Variance

/-!
# The circuit of Lemma B.2

The decoder is shown a smaller matrix, made of random sums of the rows with a random set of columns deleted. If the deleted columns
hold no error, the same sums of the syndrome's bits are a syndrome for the smaller matrix. For a fixed error, the chance of finding
it is then a test on the sums of rows that ignores the deleted columns.
-/

noncomputable section
namespace AlekhnovichSize.EverySparse
open Complexity Cryptography Cube Finset Matrix

variable {m n N r t δ S : ℕ} {η : ℝ}

/-- A list of the columns that are kept. -/
private theorem exists_keep (split : n + δ = N) (D : Finset (Fin N)) :
    ∃ keep : Fin n → Fin N, keep.Injective ∧ (#D = δ → ∀ c, c ∉ D ↔ ∃ i, keep i = c) := by
  by_cases h : #D = δ
  · let e : Fin n ≃ {c // c ∉ D} := Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl]; omega)
    exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun _ c =>
      ⟨fun hc => ⟨e.symm ⟨c, hc⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩⟩
  · exact ⟨Fin.castLE (by omega), Fin.castLE_injective _, fun h' => (h h').elim⟩

/-- The deleted columns hold no error with noticeable probability. -/
private theorem le_pr_error_free (split : n + δ = N) (lt : t < n) {e : Str N} (light : hammingNorm e ≤ t) :
    (1 - t / n : ℝ) ^ δ ≤ (unifOn _ (subsets_nonempty (Nat.le.intro ((add_comm δ n).trans split)))).pr (· ⊆ (ones e)ᶜ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt lt
  rw [pr_powersetCard_subset _ (subset_univ _), card_compl, card_ones, card_univ, Fintype.card_fin]
  refine le_trans (le_of_eq ?_) ((ratio_pow_le_choose_div_choose (t := δ) (r := N - t) (n := N) (by omega) (by omega)).trans ?_)
  · rw [Nat.cast_sub (by omega), ← split, Nat.cast_add, add_sub_cancel_right, one_sub_div n0.ne']
    ring
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.choose_mono δ (by omega))) (Nat.cast_nonneg _)

/-- Even if they hold no error, the deleted columns seldom miss a heavy vector. -/
private theorem pr_misses_le {e ζ : Str N} (light : 20 * hammingNorm e ≤ N) (heavy : N < 10 * hammingNorm ζ)
    (h : ((ones e)ᶜ.powersetCard δ).Nonempty) : (unifOn _ h).pr (Disjoint · (ones ζ)) ≤ 0.95 ^ δ := by
  have sub : ones ζ \ ones e ⊆ (ones e)ᶜ := fun c hc => mem_compl.2 (mem_sdiff.1 hc).2
  refine (Law.pr_mono _ fun D hD => Disjoint.mono_right sdiff_subset hD).trans ((pr_powersetCard_disjoint_le h sub).trans ?_)
  have many : (#(ones e)ᶜ : ℝ) ≤ 20 * #(ones ζ \ ones e) := by
    have := le_card_sdiff (ones e) (ones ζ)
    simp only [card_compl, card_ones, Fintype.card_fin] at this ⊢
    exact_mod_cast (by omega : N - hammingNorm e ≤ 20 * #(ones ζ \ ones e))
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (card_le_card sub))) (Nat.cast_nonneg _))
    (div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith)) δ

/-- Let `R₀` find each light error with probability `η` when the `r × n` matrix is uniform. From it we build a circuit for `m × N`
matrices, whose chance of finding a light error is bounded below by a test of mean at least `η`, applied to sums of rows. -/
theorem exists_shortening {R₀ : Randomized (Matrix (Fin r) (Fin n) F2 × Str r) (Str n)} (gates : HasGates R₀ S)
    (finds : ∀ e, hammingNorm e ≤ t → η ≤ (unif _).ex fun H => R₀.pr fun f => f (H, H *ᵥ e) = e)
    (split : n + δ = N) (hr : r ≤ N) (hm : m ≤ N) (lt : t < n) (sparse : 20 * t ≤ N) :
    ∃ R : Randomized (Matrix (Fin m) (Fin N) F2 × Str m) (Str N), HasGates R (5 * (N ^ 5 + S)) ∧
      ∀ e, hammingNorm e ≤ t → ∃ g : RowTest r N, g.Hits (0.95 ^ δ) ∧ η ≤ (unif _).ex g.mean ∧
        ∀ H, (1 - t / n : ℝ) ^ δ * ((unif _).ex fun U => g.mean (rowSums U H)) ≤ R.pr fun f => f (H, H *ᵥ e) = e := by
  choose keep injective lists using exists_keep split
  let deleted := unifOn _ (subsets_nonempty (Nat.le.intro ((add_comm δ n).trans split)))
  let attempt (D) (U : Fin r → Str m) (f : Matrix (Fin r) (Fin n) F2 × Str r → Str n) (p : Matrix (Fin m) (Fin N) F2 × Str m) :=
    Function.extend (keep D) (f ((of U * p.1).submatrix id (keep D), of U *ᵥ p.2)) 0
  refine ⟨deleted.bind fun D => (unif _).bind fun U => R₀.map (attempt D U), fun F hF => ?_, fun e light => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map] at hF
    obtain ⟨D, -, U, -, f, hf, rfl⟩ := hF
    refine (IsProj.extend (keep D) .id (.const (0 : Str N))).comp_circ ?_
    have small := gates f hf
    circuit [small]
  have room : ((ones e)ᶜ.powersetCard δ).Nonempty := powersetCard_nonempty.2 (by simp [card_compl, card_ones]; omega)
  let success (D) (A : Matrix (Fin r) (Fin n) F2) := R₀.pr fun f => f (A, A *ᵥ e ∘ keep D) = e ∘ keep D
  let g : RowTest r N :=
    { deleted := unifOn _ room
      value := fun D P => success D ((of P).submatrix id (keep D))
      nonneg := fun _ _ => Law.pr_nonneg ..
      le_one := fun _ _ => Law.pr_le_one ..
      ignores := fun D hD P P' agree => congrArg (success D) (Matrix.ext fun i c => agree i _
        ((lists D (mem_powersetCard.1 (support_unifOn _ room ▸ hD)).2 _).2 ⟨c, rfl⟩)) }
  refine ⟨g, fun ζ heavy => pr_misses_le (by omega) heavy room, ?_, fun H => ?_⟩
  · -- On uniform rows, the smaller matrix is uniform.
    refine le_trans (Law.const_le_ex _ fun D => ?_) (Law.ex_comm ..).le
    refine (finds (e ∘ keep D) (le_trans ?_ light)).trans
      (ex_unif_comp (Noise.law_submatrix Function.injective_id (injective D)) (success D)).ge
    exact card_le_card_of_injOn (keep D) (fun i hi => by simpa using hi) (injective D).injOn
  -- If the deleted columns hold no error, then a right answer for the smaller matrix gives the error.
  have right (D) (size : #D = δ) (free : D ⊆ (ones e)ᶜ) (U) :
      g.value D (rowSums U H) ≤ R₀.pr fun f => attempt D U f (H, H *ᵥ e) = e := by
    have zero (c) (hc : ¬∃ i, keep D i = c) : e c = 0 :=
      F2.ne_one_iff.1 (by simpa using free (not_not.1 (mt (lists D size c).1 hc)))
    have syndrome (A : Matrix (Fin r) (Fin N) F2) : A.submatrix id (keep D) *ᵥ e ∘ keep D = A *ᵥ e := funext fun i =>
      Fintype.sum_of_injective (keep D) (injective D) _ _ (fun c hc => by simp [zero c hc]) fun _ => rfl
    refine Law.pr_mono _ fun f (hf : f ((of U * H).submatrix id (keep D), (of U * H).submatrix id (keep D) *ᵥ _) = _) => ?_
    rw [syndrome, ← mulVec_mulVec] at hf
    simp only [attempt, hf]
    funext c
    by_cases hc : ∃ i, keep D i = c
    · obtain ⟨i, rfl⟩ := hc
      exact (injective D).extend_apply ..
    · exact (Function.extend_apply' _ _ _ hc).trans (zero c hc).symm
  have conditioned : deleted.cond (· ⊆ (ones e)ᶜ) = g.deleted := by
    have : {D ∈ (univ : Finset (Fin N)).powersetCard δ | D ⊆ (ones e)ᶜ} = (ones e)ᶜ.powersetCard δ := by ext; simp [and_comm]
    simp only [deleted, g, unifOn_cond _ _ _ (this ▸ room), this]
  calc _ ≤ deleted.pr (· ⊆ (ones e)ᶜ) * g.deleted.ex fun D => (unif _).ex fun U => g.value D (rowSums U H) := by
        rw [Law.ex_comm g.deleted]
        exact mul_le_mul_of_nonneg_right (le_pr_error_free split lt light)
          (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => g.nonneg ..)
    _ ≤ _ := by
        rw [← conditioned, Law.pr_mul_ex_cond]
        refine Law.ex_mono_support _ fun D hD => ?_
        split_ifs with free
        · exact Law.ex_mono _ (right D (mem_powersetCard.1 (support_unifOn _ _ ▸ hD)).2 free)
        · exact Law.pr_nonneg ..

end AlekhnovichSize.EverySparse

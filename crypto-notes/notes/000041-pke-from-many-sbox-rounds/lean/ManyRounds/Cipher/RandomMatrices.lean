import ManyRounds.Cipher.Subfields
import ManyRounds.Statements
import Shared.Probability.Part

/-! # Random matrices are suitable

In a field with h elements, a given square submatrix is singular with probability at most D/h. A cross ratio of nonzero
entries lies in a proper subfield with probability O(1/√h). -/

noncomputable section
namespace ManyRounds
open Finset Filter Function Classical

variable {D : ℕ}

/-- Each row avoids the span of the earlier ones with probability at least 1 - 1/h. -/
theorem pr_singular_le (K : Type) [Field K] [Fintype K] (n : ℕ) :
    (unif (Matrix (Fin n) (Fin n) K)).pr (fun M => ¬IsUnit M) ≤ n / Fintype.card K := by
  have units : Nat.card {M : Matrix (Fin n) (Fin n) K // IsUnit M} = _ :=
    (Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv).symm.trans (Matrix.card_GL_field n)
  have all : Nat.card (Matrix (Fin n) (Fin n) K) = ∏ _ : Fin n, Fintype.card K ^ n :=
    (Nat.card_congr Matrix.of).symm.trans (by simp)
  have pos : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Law.pr_not, pr_unif', units, all, sub_le_comm, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  generalize Fintype.card K = h at *
  have one : (1 : ℝ) ≤ h := mod_cast pos
  have small : (1 / h : ℝ) ≤ 1 := div_le_one_of_le₀ one (by positivity)
  calc (1 - n / h : ℝ) = 1 + n * -(1 / h) := by ring
    _ ≤ ∏ _ : Fin n, (1 + -(1 / h) : ℝ) := (one_add_mul_le_pow (by linarith) n).trans (by simp)
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => by
      rw [Nat.cast_sub (Nat.pow_le_pow_right pos i.2.le), Nat.cast_pow, Nat.cast_pow, sub_div, div_self (by positivity),
        ← sub_eq_add_neg, sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
      exact pow_le_pow_right₀ one i.2

/-- An event about a D × D matrix that has probability O(2^(-u/2)). -/
private def Unlikely (E : ∀ {u} (K : BinaryField u), (Fin D × Fin D → K) → Prop) : Prop :=
  ∃ c : ℝ, ∀ u (K : BinaryField u), (unif _).pr (E K) ≤ c / 2 ^ (u / 2)

private theorem Unlikely.or {E E' : ∀ {u} (K : BinaryField u), (Fin D × Fin D → K) → Prop} :
    Unlikely E → Unlikely E' → Unlikely fun K M => E K M ∨ E' K M
  | ⟨c, h⟩, ⟨c', h'⟩ => ⟨c + c', fun u K => (Law.pr_or_le _ _ _).trans ((add_le_add (h u K) (h' u K)).trans (add_div ..).ge)⟩

private theorem Unlikely.any {ι : Type} [Fintype ι] {E : ι → ∀ {u} (K : BinaryField u), (Fin D × Fin D → K) → Prop}
    (h : ∀ i, Unlikely (E i)) : Unlikely fun K M => ∃ i, E i K M := by
  choose c h using h
  exact ⟨∑ i, c i, fun u K => (Law.pr_exists_le _ _).trans ((sum_le_sum fun i _ => h i u K).trans (sum_div ..).ge)⟩

private def asMatrix (n : ℕ) (K : Type) : (Fin n × Fin n → K) ≃ Matrix (Fin n) (Fin n) K := (Equiv.curry ..).trans Matrix.of

private theorem unlikely_singular {n : ℕ} (rows columns : Fin n ↪ Fin D) :
    Unlikely fun K M => ¬IsUnit ((asMatrix D K M).submatrix rows columns) := by
  refine ⟨n, fun u K => ?_⟩
  have uniform := (law_comp (law_restrict (rows.prodMap columns).injective) _).trans (law_bijective (asMatrix n K).bijective)
  refine (pr_unif_comp uniform fun M => ¬IsUnit M).trans_le ((pr_singular_le K n).trans ?_)
  rw [K.card, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  exacts [one_le_two, Nat.div_le_self u 2]

private theorem unlikely_subfield {i i' k k' : Fin D} (hi : i ≠ i') (hk : k ≠ k') : Unlikely fun K M => (∀ p, M p ≠ 0) ∧
    ∃ F : Subfield K, M (i, k) * M (i', k') / (M (i, k') * M (i', k)) ∈ F ∧ F ≠ ⊤ := by
  -- Given the other three entries, the cross ratio determines the first.
  refine ⟨2, fun u K => (isPart_update (K := fun _ => K) (i, k)).pr_le fun M => ?_⟩
  have a : (i', k') ≠ (i, k) := by simp [hi.symm]
  have b : (i, k') ≠ (i, k) := by simp [hk.symm]
  have c : (i', k) ≠ (i, k) := by simp [hi.symm]
  calc _ ≤ (unif K).pr (· ∈ image (· * (M (i, k') * M (i', k)) / M (i', k')) {x : K | ∃ F : Subfield K, x ∈ F ∧ F ≠ ⊤}) := by
        refine Law.pr_mono _ fun x ⟨nonzero, small⟩ => ?_
        have ha := nonzero (i', k'); have hb := nonzero (i, k'); have hc := nonzero (i', k)
        simp only [update_self, update_of_ne a, update_of_ne b, update_of_ne c] at small ha hb hc
        exact mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, small⟩, by field⟩
    _ ≤ _ := by
        grw [pr_unif_mem, card_image_le, card_proper_subfields, K.card, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        rw [mul_assoc, ← pow_add]
        gcongr
        exacts [one_le_two, by omega]

theorem random_matrices_are_suitable : Statements.RandomMatricesAreSuitable := by
  intro D
  obtain ⟨c, unlikely⟩ :=
    (Unlikely.any fun n : Fin (D + 1) => Unlikely.any fun rows : Fin n ↪ Fin D => Unlikely.any (unlikely_singular rows)).or
    (Unlikely.any fun x : {i : Fin D × Fin D // i.1 ≠ i.2} × {k : Fin D × Fin D // k.1 ≠ k.2} => unlikely_subfield x.1.2 x.2.2)
  refine ⟨c, fun u K => le_trans ?_ (unlikely u K)⟩
  rw [← pr_unif_equiv (asMatrix D K)]
  refine Law.pr_mono _ fun M unsuitable => by_contra fun fine => unsuitable ?_
  have mds (n) (rows columns : Fin n → Fin D) (hr : Injective rows) (hc : Injective columns) :
      IsUnit ((asMatrix D K M).submatrix rows columns) :=
    by_contra fun singular =>
      fine (.inl ⟨⟨n, Nat.lt_succ_of_le (Fin.le_of_injective _ hr)⟩, ⟨rows, hr⟩, ⟨columns, hc⟩, singular⟩)
  have nonzero (p : Fin D × Fin D) : M p ≠ 0 := by
    simpa [Matrix.isUnit_iff_isUnit_det, asMatrix] using
      mds 1 (fun _ => p.1) (fun _ => p.2) (injective_of_subsingleton _) (injective_of_subsingleton _)
  exact ⟨mds, fun i i' k k' hi hk F mem => by_contra fun proper =>
    fine (.inr ⟨(⟨(i, i'), hi⟩, ⟨(k, k'), hk⟩), nonzero, F, mem, proper⟩)⟩

/-- Take a suitable matrix, and the addition table as the Latin square. -/
theorem designs_exist : Statements.DesignsExist := by
  intro D
  obtain ⟨c, unlikely⟩ := random_matrices_are_suitable D
  obtain ⟨n, hn⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop (2 * n + 1)] with u large
  obtain ⟨K⟩ := BinaryField.nonempty (show u ≠ 0 by omega)
  obtain ⟨M, suitable⟩ : ∃ M : Matrix (Fin D) (Fin D) K, IsSuitable M := by
    by_contra! none
    have : c < 2 ^ (u / 2) := hn.trans (by exact_mod_cast lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := u / 2)))
    simpa [none] using (unlikely u K).trans_lt ((div_lt_one (by positivity)).2 this)
  refine ⟨⟨K, fun _ β => β 0 + β 1, fun _ s => ?_, fun _ _ _ => M, fun _ _ _ => suitable⟩⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun β β' h => ?_, by simp [pow_two]⟩
  obtain ⟨half, sum⟩ := Prod.mk.inj h
  refine funext (Fin.forall_fin_two.2 ?_)
  fin_cases s <;> simp_all

end ManyRounds

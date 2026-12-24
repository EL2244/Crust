import Superquadratic.Noticing
import Superquadratic.LocalLines.Basic
/-!
# A short proof has few nonlocal lines

A line is nonlocal if one of its nodes notices two distant places. Up to the one digit that matters there are few places,
and by Proposition 10.6 a node of size ℓ notices a given two of them with probability about ℓ / N². Being linear in ℓ,
this bound adds up over the nodes of a line and over the lines of a proof, whatever their lengths.
-/
namespace Superquadratic

section
variable [Parameters] (T : Tables) (I : Finset Index) {E : Expression Variable}

/-- At each site only |I| r states need to be tried, one for each index and each value of a digit. -/
theorem exists_few_states (level : E.level ≤ s) (x : Site) :
    ∃ A : Finset (Index × Word), A.card ≤ I.card * r ∧
      ∀ W : World, W.NoticesHigh I E x → ∃ c ∈ A, W.scene.Notices E (W.version ⟨x.zone, c.1, c.2⟩) x := by
  refine ⟨I ×ˢ Finset.univ.image (digitNear x), ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul_left I.card (card_digitNear_le x)
  · rintro W ⟨-, j, hj, P, α, hα, flips⟩
    exact ⟨(j, digitNear x P), Finset.mem_product.2 ⟨hj, Finset.mem_image_of_mem _ (Finset.mem_univ P)⟩,
      α, hα, (World.flips_digitNear ((Expression.level_le_of_mem_atoms hα).trans level) _ j P x).2 flips⟩

/-- A union bound over the states of two sites, and Proposition 10.6 in case (iii). -/
theorem pr_split_at_le (level : E.level ≤ s) (x y : Site) :
    ((unif Seeds).pr fun σ =>
      3 * ρ E.level < x.dist y ∧ World.NoticesHigh (T, σ) I E x ∧ World.NoticesHigh (T, σ) I E y) ≤
        ((I.card : ℝ) * r) ^ 2 * noticeSquare T E := by
  by_cases apart : 3 * ρ E.level < x.dist y ∧ 3 * ρ E.level < x.height.val ∧ 3 * ρ E.level < y.height.val
  swap
  · exact (Law.pr_eq_zero _ fun _ h => apart ⟨h.1, h.2.1.1, h.2.2.1⟩).trans_le
      (mul_nonneg (sq_nonneg _) noticeSquare_nonneg)
  obtain ⟨far, high, high'⟩ := apart
  obtain ⟨A, few, enough⟩ := exists_few_states I level x
  obtain ⟨A', few', enough'⟩ := exists_few_states I level y
  let Sees (σ : Seeds) (x : Site) (c : Index × Word) :=
    (World.scene (T, σ)).Notices E (version T σ.2 ⟨x.zone, c.1, c.2⟩) x
  calc _ ≤ (unif Seeds).pr fun σ => ∃ c ∈ A, ∃ c' ∈ A', Sees σ x c ∧ Sees σ y c' :=
        Law.pr_mono _ fun σ ⟨_, hx, hy⟩ =>
          let ⟨c, hc, sees⟩ := enough _ hx
          let ⟨c', hc', sees'⟩ := enough' _ hy
          ⟨c, hc, c', hc', sees, sees'⟩
    _ ≤ A.card * (A'.card * noticeSquare T E) := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun c _ => Law.pr_exists_mem_le_card_mul _ _ fun c' _ => ?_
        have both := pr_notices_both_le (likeTwoDecoys_versions T level far high high' c.1 c'.1 c.2 c'.2)
        simpa only [Law.pr, Law.ex_const] using both
    _ ≤ _ := by
        rw [← mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul few few') noticeSquare_nonneg

/-- A union bound over the two sites. -/
theorem pr_split_le (level : E.level ≤ s) :
    ((unif Seeds).pr fun σ => World.Split (T, σ) I E) ≤ ((area : ℝ) * I.card * r) ^ 2 * noticeSquare T E := by
  refine (Law.pr_exists_le_card_mul_const _ fun x =>
    Law.pr_exists_le_card_mul_const _ (pr_split_at_le T I level x)).trans_eq ?_
  rw [card_site]
  ring

/-- A union bound over the nodes of a line, whose sizes add up to at most s + 1 times its own. -/
theorem pr_not_local_le {L : Expression Variable} (balanced : L.Balanced u s) {c : ℝ} (hc : 0 ≤ c)
    (split : ∀ E, E.Balanced u s → ((unif Seeds).pr fun σ => World.Split (T, σ) I E) ≤ c * E.size) :
    ((unif Seeds).pr fun σ => ¬World.Local (T, σ) I L) ≤ c * ((s + 1) * L.size) := by
  have total : ∑ F ∈ insert L L.enclosed, F.size ≤ (s + 1) * L.size := by
    rw [Finset.sum_insert fun h => (Expression.level_lt_of_mem_enclosed h).false]
    linarith [L.sum_size_enclosed_le, Nat.mul_le_mul_right L.size balanced.level_le]
  calc _ = (unif Seeds).pr fun σ => ∃ F ∈ insert L L.enclosed, World.Split (T, σ) I F :=
        Law.pr_congr _ fun σ => by simp only [World.Local, not_forall, not_not, exists_prop]
    _ ≤ ∑ F ∈ insert L L.enclosed, c * F.size :=
        (Law.pr_exists_mem_le _ _ _).trans <| Finset.sum_le_sum <| (Finset.forall_mem_insert _ _ _).2
          ⟨split L balanced, fun F hF => split F (balanced.of_mem_enclosed hF)⟩
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast total) hc

end

/-- **A line of size ℓ is nonlocal with probability at most about ℓ / N²**, for any tables and any O(u) indices. -/
theorem line_rarely_nonlocal : for_large_b ∀ (T : Tables) (I : Finset Index) (L : Expression Variable),
    I.card ≤ 9 * u → L.Balanced u s →
      ((unif Seeds).pr fun σ => ¬World.Local (T, σ) I L) ≤ (u : ℝ) ^ 4 * r * L.size / (N : ℝ) ^ 2 := by
  filter_upwards [polylog_le_r (fun _ => (area * 9 * 23) ^ 2 * noticeFactor ^ (s + 1) * (s + 1)) 2, large_μ_pos]
    with _ constant μ_pos T I L card balanced
  have card : (I.card : ℝ) ≤ 9 * u := by exact_mod_cast card
  have buckets : (21 * μ + 2 : ℝ) ≤ 23 * μ := by exact_mod_cast (by omega : 21 * μ + 2 ≤ 23 * μ)
  calc _ ≤ ((area : ℝ) * (9 * u) * r) ^ 2 * (noticeFactor ^ (s + 1) * (u * (23 * μ / (N : ℝ)) ^ 2)) *
        ((s + 1) * L.size) := by
        refine pr_not_local_le T I balanced (by positivity) fun E hE => (pr_split_le T I hE.level_le).trans ?_
        rw [mul_assoc _ _ (E.size : ℝ)]
        exact mul_le_mul (by gcongr) ((noticeSquare_le hE).trans (by unfold noticeUnit; gcongr)) noticeSquare_nonneg
          (sq_nonneg _)
    _ = (u : ℝ) ^ 4 * ((area * 9 * 23) ^ 2 * noticeFactor ^ (s + 1) * (s + 1) * μ ^ 2 : ℕ) * L.size / (N : ℝ) ^ 2 := by
        rw [u_eq]; push_cast; ring
    _ ≤ _ := by gcongr

/-- **The second statement of the introduction** (Lemma 11.4). Up to a small power of N, a refutation has on average at
most one nonlocal line for every N² symbols. -/
theorem few_nonlocal_lines : for_large_b ∀ π : Refutation, meanNonlocal π ≤ (u : ℝ) ^ 4 * r * π.size / (N : ℝ) ^ 2 := by
  classical
  filter_upwards [line_rarely_nonlocal] with _ rarely π
  have card (ι : Indices) : ι.toFinset.card ≤ 9 * u := by
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    linarith [u_pos]
  calc meanNonlocal π = ∑ i, (unif (World × Indices)).pr fun ω => ¬ω.1.Local ω.2.toFinset (π.line i) :=
        Law.ex_card_filter _ _ fun i (ω : World × Indices) => ¬ω.1.Local ω.2.toFinset (π.line i)
    _ ≤ ∑ i, (u : ℝ) ^ 4 * r * (π.line i).size / (N : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
        -- Fix the indices and the tables.
        rw [← unif_prod_unif, Law.pr_prod']
        refine Law.ex_le_const _ fun ι => ?_
        rw [pr_unif_prod]
        exact Law.ex_le_const _ fun T => rarely T _ _ (card ι) (π.balanced i)
    _ = _ := by rw [BalancedRefutation.size, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]

end Superquadratic

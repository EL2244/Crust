import ParityThreshold.Subcube.Allocation
import ParityThreshold.Subcube.Parameters

/-!
# The input and the candidates (Section 3.3)

Each gate is offered dials with batches of doubling size. Beyond the largest that it buys, all its dials are off, so it has few
unsold heavy bits at every level. It strikes out the heaviest, about twice as many as it has bought. Since few bits are
sold, half of all bits survive as candidates, and they take only small shares of every margin.

Unlike the paper, we choose the input first and the candidates second, and we count heavy bits instead of ranking them.
-/

noncomputable section

namespace ParityThreshold

open Finset

variable {ι γ : Type} [DecidableEq ι]

/-- Let the numbers `r j` double, and for each `j ≥ j₀` let at most `r j` of the values `y i` reach `θ j`. Strike out the
`r j₀` largest values. The rest fall into groups of `r j` values below `θ j`. -/
theorem strike_out_largest (y : ι → ℝ) {r : ℕ → ℕ} {θ : ℕ → ℝ} (double : ∀ j, r (j + 1) = 2 * r j) (hθ : ∀ j, 0 ≤ θ j)
    {j₀ N : ℕ} (le : j₀ ≤ N) (U : Finset ι) (hU : #U ≤ r N) (few : ∀ j, j₀ ≤ j → j < N → #{i ∈ U | θ j ≤ y i} ≤ r j) :
    ∃ T ⊆ U, #T ≤ r j₀ ∧ (∀ i ∈ U \ T, ∃ j, y i ≤ θ j) ∧ ∑ i ∈ U \ T, y i ≤ ∑ j ∈ range N, r j * θ j := by
  induction N, le using Nat.le_induction generalizing U with
  | base =>
    refine ⟨U, subset_rfl, hU, by simp, ?_⟩
    rw [Finset.sdiff_self, sum_empty]
    exact sum_nonneg fun j _ => mul_nonneg (r j).cast_nonneg (hθ j)
  | succ N le ih =>
    -- The last group is what remains after the `r N` largest values, which form `V`.
    obtain ⟨V, large, hVU, card⟩ := exists_subsuperset_card_eq (filter_subset (θ N ≤ y ·) U)
      (le_min (few N le N.lt_succ_self) (card_filter_le _ _)) (min_le_right (r N) #U)
    have small (i) (hi : i ∈ U \ V) : y i ≤ θ N :=
      le_of_not_ge fun h => (mem_sdiff.1 hi).2 (large (mem_filter.2 ⟨(mem_sdiff.1 hi).1, h⟩))
    have size : #(U \ V) ≤ r N := by have := card_sdiff_add_card_eq_card hVU; have := double N; omega
    have group : ∑ i ∈ U \ V, y i ≤ r N * θ N := (sum_le_sum small).trans <| by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 size) (hθ N)
    obtain ⟨T, hTV, hT, each, total⟩ := ih V (by omega) fun j h h' =>
      (card_le_card (filter_subset_filter _ hVU)).trans (few j h (by omega))
    refine ⟨T, hTV.trans hVU, hT, fun i hi => ?_, ?_⟩
    · by_cases hV : i ∈ V
      exacts [each i (mem_sdiff.2 ⟨hV, (mem_sdiff.1 hi).2⟩), ⟨N, small i (mem_sdiff.2 ⟨(mem_sdiff.1 hi).1, hV⟩)⟩]
    · rw [sum_range_succ]
      linarith [sum_sdiff (f := y) hTV, sum_sdiff (f := y) hVU, sum_sdiff (f := y) (hTV.trans hVU)]

variable [Fintype ι] (P : Parameters) (G : γ → StrictGate ι)

/-- There is a dial `(g, j)` for each gate `g` and each `j < J`. -/
def offers (p : γ × Fin P.J) : Offer ι where
  gate := G p.1
  size := P.r p.2
  power := P.u p.2
  size_pos := P.r_pos _
  seven_le_power := P.seven_le_u _

/-- At the input `x`, the bits of `C` take small shares of a gate's margin, both singly and in total. -/
structure SmallShares (gate : StrictGate ι) (x : ι → Bool) (C : Finset ι) : Prop where
  each : ∀ i ∈ C, gate.share x i ≤ 1 / (4 * P.L)
  total : ∑ i ∈ C, gate.share x i ≤ P.n / (4 * P.k)

variable {P G} {A : γ × Fin P.J → Finset ι}

omit [DecidableEq ι] in
theorem SmallShares.mono {gate : StrictGate ι} {x : ι → Bool} {C C' : Finset ι} (h : SmallShares P gate x C)
    (sub : C' ⊆ C) : SmallShares P gate x C' :=
  ⟨fun i hi => h.each i (sub hi), (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => gate.share_nonneg x i).trans h.total⟩

omit [DecidableEq ι] in
/-- The dial just after the largest that a gate has on needs either the smallest batch, or twice a batch that it has bought. -/
theorem IsAllocation.exists_declined (hA : IsAllocation (offers P G) A) (g : γ) :
    ∃ j₀ ≤ P.J, (∀ j : Fin P.J, j₀ ≤ j → A (g, j) = ∅) ∧ P.r j₀ ≤ P.r 0 + 2 * ∑ j, #(A (g, j)) := by
  by_cases bought : {j | (A (g, j)).Nonempty}.Nonempty
  · obtain ⟨j, isOn, largest⟩ := Set.exists_max_image _ Fin.val (Set.toFinite _) bought
    refine ⟨j + 1, j.2, fun j' h => not_nonempty_iff_eq_empty.1 fun h' => absurd (largest j' h') (by omega), ?_⟩
    have size : #(A (g, j)) = P.r j := hA.card_eq _ isOn
    have : #(A (g, j)) ≤ ∑ j, #(A (g, j)) := single_le_sum (f := fun j => #(A (g, j))) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [P.r_succ]
    omega
  · exact ⟨0, Nat.zero_le _, fun j _ => not_nonempty_iff_eq_empty.1 fun h => bought ⟨j, h⟩, Nat.le_add_right _ _⟩

variable [Fintype γ]

theorem sum_offers (hm : Fintype.card γ = P.m) (F : ℕ → ℝ) :
    ∑ p : γ × Fin P.J, F p.2 = P.m * ∑ j ∈ range P.J, F j := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, hm, nsmul_eq_mul, sum_range]

/-- **The input.** At some input, each gate can strike out a few unsold bits so that the others take small shares. -/
theorem MostProfitable.exists_struck (hA : MostProfitable (offers P G) A) (hn : Fintype.card ι = P.n)
    (hm : Fintype.card γ = P.m) :
    ∃ x, ∀ g, ∃ T, #T ≤ P.r 0 + 2 * ∑ j, #(A (g, j)) ∧ SmallShares P (G g) x ((sold A)ᶜ \ T) := by
  obtain ⟨x, fewHeavy⟩ := hA.exists_input ((sum_offers hm fun j => (2 / 5) ^ P.u j).trans_lt P.exceptions)
  refine ⟨x, fun g => ?_⟩
  obtain ⟨j₀, le, off, size⟩ := hA.toIsAllocation.exists_declined g
  obtain ⟨T, -, hT, each, total⟩ := strike_out_largest ((G g).share x) (θ := fun j => 40 / P.u j) P.r_succ
    (fun j => by positivity) le (sold A)ᶜ (((card_le_univ _).trans hn.le).trans P.lt_r_J.le)
    fun j h hj => (fewHeavy (g, ⟨j, hj⟩) (off _ h)).le
  exact ⟨T, hT.trans size, fun i hi => (each i hi).elim fun j h => h.trans (P.each_share j), total.trans P.total_share⟩

variable (P G) in
/-- **The candidates.** At some input, half of the bits take small shares of every gate's margin. -/
theorem exists_candidates (hn : Fintype.card ι = P.n) (hm : Fintype.card γ = P.m) :
    ∃ (x : ι → Bool) (C : Finset ι), (P.n : ℝ) / 2 ≤ #C ∧ ∀ g, SmallShares P (G g) x C := by
  have : Nonempty γ := Fintype.card_pos_iff.1 (hm ▸ P.m_pos)
  have : Nonempty (Fin P.J) := ⟨⟨0, P.J_pos⟩⟩
  obtain ⟨A, hA⟩ := exists_mostProfitable (offers P G)
  obtain ⟨x, hx⟩ := hA.exists_struck hn hm
  choose T hT small using hx
  refine ⟨x, (sold A ∪ univ.biUnion T)ᶜ, ?_, fun g => (small g).mono fun i => by simp +contextual⟩
  have fewSold : (#(sold A) : ℝ) ≤ 6 * (P.m * ∑ j ∈ range P.J, (P.u j : ℝ)) :=
    hA.few_sold.trans_eq (by rw [Nat.cast_sum, ← sum_offers hm]; rfl)
  -- No bit is sold twice, so the purchases of the gates add up to the number sold.
  have purchases : #(sold A) = ∑ g, ∑ j, #(A (g, j)) :=
    (card_biUnion fun p _ q _ => hA.disjoint p q).trans (Fintype.sum_prod_type _)
  have struck : #(univ.biUnion T) ≤ P.m * P.r 0 + 2 * #(sold A) :=
    card_biUnion_le.trans ((sum_le_sum fun g _ => hT g).trans_eq <| by
      rw [sum_add_distrib, ← mul_sum, ← purchases, sum_const, card_univ, hm, smul_eq_mul])
  have count : P.n ≤ #(sold A ∪ univ.biUnion T)ᶜ + P.m * P.r 0 + 3 * #(sold A) := by
    have := card_union_le (sold A) (univ.biUnion T)
    rw [card_compl]
    omega
  rify at count
  linarith [P.total_degree, P.r_zero_le, P.m_le, P.n_pos]

end ParityThreshold

import EarlyWarning.Definitions.MergeTrees
import EarlyWarning.Background.Columns
import EarlyWarning.MergeTrees.Norms

/-!
# A few short lists cannot have many sums

On the information set, the list of the leftmost leaf does not depend on the syndrome, and neither do the lists that are merged with
it on the way to the root. So the error vector can be found only if, on the information set, it lies in a small set that is fixed
in advance.
-/

noncomputable section
namespace EarlyWarning.Merging
open Matrix WithLp

/-- Two lists of total length `n` have at most `(n / 2) ^ (d + 1)` sums. -/
theorem mul_le_half_pow (a b : ℕ) {d : ℕ} (hd : 1 ≤ d) : (a * b : ℝ) ≤ ((a + b) / 2) ^ (d + 1) := by
  rcases a.eq_zero_or_pos with rfl | ha
  · rw [Nat.cast_zero, zero_mul]; positivity
  rcases b.eq_zero_or_pos with rfl | hb
  · rw [Nat.cast_zero, mul_zero]; positivity
  have : (2 : ℝ) ≤ a + b := by exact_mod_cast add_le_add (α := ℕ) ha hb
  calc (a * b : ℝ) ≤ ((a + b) / 2) ^ 2 := by linarith [four_mul_le_sq_add (a : ℝ) b]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- One more list adds its length to the total, and one to the exponent. -/
theorem half_pow_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : (a / 2) ^ (d + 1) * b ≤ ((a + b) / 2) ^ (d + 2) := by
  rw [pow_succ, mul_assoc, pow_add]
  gcongr ?_ ^ d * ?_ <;> linarith [sq_nonneg a, sq_nonneg b]

/-- If `restrict` forgets what the leaves add to their vectors, then it maps the root's list into a fixed set `S`. With `n` the total
length of the leftmost leaf's list and of the lists that are merged with it, `S` has at most `(n / 2) ^ (d + 1)` elements. -/
theorem exists_few_sums {V W : Type} [Add V] [Add W] {extend : Syndrome → V → V} (restrict : V → W)
    (additive : ∀ a b, restrict (a + b) = restrict a + restrict b) (forgets : ∀ y u, restrict (extend y u) = restrict u)
    (tree : MergeTree V) :
    ∃ (S : Finset W) (n : ℕ), (∀ y, ∀ a ∈ tree.list extend y, restrict a ∈ S) ∧ (∀ y, n ≤ tree.totalLength extend y) ∧
      (tree.depth = 0 → S.card ≤ n) ∧ (1 ≤ tree.depth → ∀ d, tree.depth ≤ d → (S.card : ℝ) ≤ (n / 2) ^ (d + 1)) := by
  classical
  induction tree with
  | leaf base =>
    refine ⟨(base.map restrict).toFinset, base.length, fun y a ha => ?_, fun _ => le_rfl,
      fun _ => (List.toFinset_card_le _).trans (by simp), nofun⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨u, hu, (forgets y u).symm⟩)
  | node left right z keep ih _ =>
    obtain ⟨S, n, mem, length, leaf, node⟩ := ih
    let R := right.list extend z
    let sums := Finset.image₂ (· + restrict ·) S R.toFinset
    have few : (sums.card : ℝ) ≤ S.card * R.length := by
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ R.toFinset_card_le)
    refine ⟨sums, n + R.length, fun y c hc => ?_, fun y => ?_, nofun, fun _ d hd => few.trans ?_⟩
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact Finset.mem_image₂.2 ⟨_, mem _ a ha, b, List.mem_toFinset.2 (List.mem_filter.1 hb).1, (additive a b).symm⟩
    · have : R.length ≤ right.totalLength extend z := by
        cases right
        exacts [(List.length_map _).le, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)]
      exact add_le_add ((length (y - z)).trans (Nat.le_add_left _ _)) this
    rw [MergeTree.depth] at hd
    rw [Nat.cast_add]
    rcases left.depth.eq_zero_or_pos with h | h
    · grw [leaf h, mul_le_half_pow _ _ (d := d) (by omega)]
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      grw [node h d (by omega), half_pow_mul_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- Any `n - r` entries have the distribution `μ_v`. -/
theorem χ_map_entries (places : Fin (k - 24) ↪ Position) (v : ℕ) : ((χ v).map fun e i => e (places i)) = firstEntries v := by
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair (fun i => (.inl (Fin.castLE (Nat.sub_le k 24) i) : Position)) places
    (Sum.inl_injective.comp (Fin.castLE_injective _)) places.injective
  conv_rhs => rw [firstEntries, ← χ_map_monomial σ fun _ => one_ne_zero]
  simp only [Law.map_map, h, one_mul]

/-- The information set contains `n - r` of the original positions. -/
theorem exists_information_positions {H : ParityCheck} (m : MergeChoices H) :
    ∃ places : Fin (k - 24) ↪ Position, ∀ i, Sum.inl (places i) ∉ Set.range m.chosen := by
  let used := (Finset.univ.map m.chosen).toLeft
  have few : used.card ≤ 32792 := Finset.card_toLeft_le.trans (by rw [Finset.card_map, Finset.card_univ, card_row])
  obtain ⟨places, free⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (k - 24)) (s := usedᶜ) (by
    rw [Finset.card_compl, card_position, Fintype.card_fin]
    have := k_eq
    omega)
  refine ⟨places, fun i ⟨r, hr⟩ => Finset.mem_compl.1 (free ⟨i, rfl⟩) ?_⟩
  exact Finset.mem_toLeft.2 (Finset.mem_map.2 ⟨r, Finset.mem_univ r, hr⟩)

/-- Theorem 7.2 for one iteration with fixed coins. -/
theorem pr_found_le {H : ParityCheck} (m : MergeChoices H) {d : ℕ} (depth : m.tree.depth ≤ d) (v : ℕ) :
    ((χ v).pr fun e => Sum.elim e 0 ∈ m.tree.list m.extend (H *ᵥ e)) ≤
      ((χ v).ex fun e => m.tree.totalLength m.extend (H *ᵥ e)) / 2 * ‖toLp (1 + 1 / d) (firstEntries v).mass‖ := by
  obtain ⟨places, free⟩ := exists_information_positions m
  obtain ⟨S, n, mem, length, -, few⟩ := exists_few_sums (extend := m.extend) (fun u i => u (.inl (places i))) (fun _ _ => rfl)
    (fun y u => funext fun i => by rw [MergeChoices.extend, Pi.add_apply, solveOn_eq_zero _ _ (free i), add_zero]) m.tree
  calc _ ≤ (firstEntries v).pr (· ∈ S) := by rw [← χ_map_entries places]; exact Law.pr_mono (χ v) fun e => mem _ _
    _ ≤ n / 2 * ‖toLp (1 + 1 / d) (firstEntries v).mass‖ :=
      pr_mem_le _ (by positivity) (m.two_leaves.trans depth) (few m.two_leaves d depth)
    _ ≤ _ := by gcongr; exact Law.const_le_ex _ fun e => Nat.cast_le.2 (length _)

end EarlyWarning.Merging

import SuperlinearShares.Selectors.Membership
import SuperlinearShares.Selectors.Parameters

/-!
# Doing without the random table

Theorem 10.1 (b). Once a random half of the new parties has been revealed, the access structure of sums behaves like
a table with one coin for each sum. The blocks are shrunk until the entries that we compress have different sums,
which costs one more factor of `log log n`.
-/

namespace SuperlinearShares

open Filter Finset Equiv
open Real (log log_pow log_pos)

variable {m d : ℕ}

/-! ## Sums rarely collide -/

/-- Under a random numbering, two different sets have the same sum with probability at most one over the number of
places that neither uses: exchanging `j` with each of those places gives a different sum. -/
theorem card_mul_pr_sum_eq_le {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {Z Z' unused : Finset G} {j : G}
    (hj : j ∈ Z) (hj' : j ∉ Z') (hZ : Disjoint Z unused) (hZ' : Disjoint Z' unused) :
    #unused * ((unif (Perm G)).pr fun π => ∑ i ∈ Z, π i = ∑ i ∈ Z', π i) ≤ 1 := by
  have exchange (k) (hk : k ∈ unused) : ((unif (Perm G)).pr fun π => ∑ i ∈ Z, π i = ∑ i ∈ Z', π i) =
      (unif (Perm G)).pr fun π => π k + ∑ i ∈ Z.erase j, π i = ∑ i ∈ Z', π i := by
    have fixed (π : Perm G) {s : Finset G} (hj : j ∉ s) (hk : k ∉ s) : ∑ i ∈ s, (π * swap j k) i = ∑ i ∈ s, π i :=
      sum_congr rfl fun i hi => congrArg π <|
        swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hj) (ne_of_mem_of_not_mem hi hk)
    rw [← pr_unif_comp (law_mul_right (swap j k))]
    refine Law.pr_congr _ fun π => ?_
    rw [← add_sum_erase _ _ hj, fixed π hj' (disjoint_right.1 hZ' hk),
      fixed π (notMem_erase j Z) fun h => disjoint_right.1 hZ hk (mem_of_mem_erase h), Perm.mul_apply, swap_apply_left]
  rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl exchange, ← Law.ex_card_filter]
  refine Law.ex_le_const _ fun π => Nat.cast_le_one.2 (card_le_one.2 fun k hk k' hk' => π.injective ?_)
  exact add_right_cancel ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm)

theorem sums_rarely_collide [NeZero m] : CollidesAtMost (m := m) (fun Z => ∑ j ∈ Z, j) (1 / m) := by
  intro s s' ne
  wlog more : ¬s ⊆ s' generalizing s s'
  · simpa only [eq_comm] using this s' s ne.symm fun h => ne (Subset.antisymm (not_not.1 more) h)
  obtain ⟨x, hx, hx'⟩ := not_subset.1 more
  have sum (Ξ : Configuration m) (s) :
      ∑ j ∈ Ξ.entry s, j = ∑ i ∈ s.image seat, Ξ.2.2 i + ∑ i ∈ firstPlaces (Ξ.1 + Ξ.2.1).val, Ξ.2.2 i := by
    rw [Configuration.entry, sum_image fun _ _ _ _ h => Ξ.2.2.injective h, sum_union (Configuration.disjoint_seats s _)]
  have unused (s : Finset (Fin m)) : Disjoint (s.image seat) (firstPlaces m) := by simp [disjoint_left, seat]
  have rare := card_mul_pr_sum_eq_le (mem_image_of_mem seat hx) (mt seat_injective.mem_finset_image.1 hx')
    (unused s) (unused s')
  rw [card_firstPlaces (by omega), ← le_div_iff₀' (Nat.cast_pos.2 (NeZero.pos m))] at rare
  simpa only [sum, add_left_inj, pr_unif_prod, Law.ex_const] using rare

/-! ## A hard table of sums -/

/-- The size of a block, about `m^{1/3d}`. -/
def smallBlock (m : ℕ) : ℕ := 2 ^ (Nat.log 2 m / (36 * loglog m))

/-- The number `N = u^d` of entries lies between `m^{1/4}` and `m^{1/3}`. -/
theorem eventually_entries : ∀ᶠ m in atTop,
    (smallBlock m ^ (12 * loglog m)) ^ 3 ≤ m ∧ m ≤ (smallBlock m ^ (12 * loglog m)) ^ 4 := by
  filter_upwards [show ∀ᶠ m in atTop, 0 < m ∧ 0 < loglog m ∧ 144 * loglog m ≤ Nat.log 2 m by growth]
    with m ⟨hm, hℓ, large⟩
  have quotient := Nat.div_add_mod (Nat.log 2 m) (36 * loglog m)
  have remainder := Nat.mod_lt (Nat.log 2 m) (show 0 < 36 * loglog m by omega)
  simp only [smallBlock, ← pow_mul]
  exact ⟨(Nat.pow_le_pow_right two_pos (by linarith [Nat.zero_le (Nat.log 2 m % (36 * loglog m))])).trans
      (Nat.pow_log_le_self 2 hm.ne'),
    (Nat.lt_pow_succ_log_self one_lt_two m).le.trans (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt (by linarith)))⟩

/-- For large `m`, some table of sums needs shares of total entropy `Ω(γ² m² log m / (log log m)²)`. -/
theorem eventually_exists_hardTable_of_sums {γ : ℝ} (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∃ (_ : NeZero m) (coins : Fin (2 * m) → Bool),
      HardTable (12 * loglog m) (fun Z => coins (∑ j ∈ Z, j)) γ
        (γ ^ 2 * (m ^ 2 * log (smallBlock m) / loglog m) / 6291456) := by
  filter_upwards [eventually_proportions (η := γ / 16) (by linarith) (by linarith), eventually_entries,
    eventually_few_sets (C := 4) (by norm_num) 4,
    show ∀ᶠ m in atTop, 0 < m ∧ 0 < loglog m ∧ (48 * loglog m) ^ 4 ≤ m by growth]
    with m proportions ⟨cube, fourth⟩ few_sets ⟨hm, hℓ, few_blocks⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hu : 0 < smallBlock m := Nat.two_pow_pos _
  have fits : 48 * loglog m * smallBlock m ≤ m :=
    calc _ ≤ smallBlock m ^ (12 * loglog m) * smallBlock m ^ (12 * loglog m) := Nat.mul_le_mul
          ((Nat.pow_le_pow_iff_left (by norm_num)).1 (few_blocks.trans fourth)) (Nat.le_self_pow (by omega) _)
      _ ≤ _ := le_trans (sq (smallBlock m ^ _) ▸ Nat.pow_le_pow_right (pow_pos hu _) (by norm_num)) cube
  refine ⟨this, (exists_hardTable hℓ hu fits {()} (gap := fun _ => γ)
    (fun _ _ => proportions _ hu ((Nat.le_mul_of_pos_left _ (by omega)).trans fits) fourth)
    (by rw [sum_singleton]; linarith) sums_rarely_collide (by positivity) ?_).imp fun _ hard =>
      hard () (mem_singleton_self _)⟩
  have cube' : ((smallBlock m : ℝ) ^ (12 * loglog m)) ^ 3 ≤ m := by exact_mod_cast cube
  have few : 4 * 4 ^ loglog m ≤ (smallBlock m : ℝ) ^ (12 * loglog m) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (few_sets.trans (by exact_mod_cast fourth))
  generalize (smallBlock m : ℝ) ^ (12 * loglog m) = N at cube' few
  rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.2 hm)]
  linarith [mul_le_mul_of_nonneg_right few (sq_nonneg N)]

/-! ## The explicit family -/

/-- **Lemma 10.4 (b).** The new parties that are present act as a table. -/
theorem sumStructure_authorized_iff [NeZero m] (A : Finset (Party m (2 * m) ⊕ Fin (2 * m))) :
    (sumStructure m d).Authorized A ↔
      (tableStructure m d fun Z => .inr (∑ j ∈ Z, j) ∈ A).Authorized {v | .inl v ∈ A} := by
  have sum (Z : Finset (Fin (2 * m))) : (∑ j ∈ Z, j.val) % (2 * m) = (∑ j ∈ Z, j).val := by
    induction Z using Finset.induction with
    | empty => rfl
    | insert j Z new ih => rw [sum_insert new, sum_insert new, Fin.val_add, ← ih, Nat.add_mod_mod]
  simp only [sumStructure, tableStructure, sum, Fin.val_inj, subset_iff, mem_filter, mem_univ, true_and,
    decide_eq_true_eq, exists_and_left, exists_eq_left']

/-- The `6 ⌊n / 6⌋` parties are numbered in order. -/
def number (n : ℕ) (v : Party (n / 6) (2 * (n / 6)) ⊕ Fin (2 * (n / 6))) : Fin n :=
  .castLE (by omega) (finSumFinEquiv (v.map (fun v => finSumFinEquiv (v.map id fun v => finSumFinEquiv v)) id))

theorem number_injective (n : ℕ) : (number n).Injective :=
  (Fin.castLE_injective _).comp <| finSumFinEquiv.injective.comp <| Function.Injective.sumMap
    (finSumFinEquiv.injective.comp (Function.injective_id.sumMap finSumFinEquiv.injective)) Function.injective_id

/-- `Γ⁽ⁿ⁾` of Theorem 10.1. -/
def explicitStructure (n : ℕ) : AccessStructure (Fin n) := (sumStructure (n / 6) (12 * loglog (n / 6))).pad (number n)

theorem explicit_explicitStructure : Explicit explicitStructure := by
  simp only [Explicit, explicitStructure, AccessStructure.pad]
  polytime [polyDecidable_sumStructure]

/-- **Theorem 10.1 (b).** -/
theorem explicit_bound_with_errors : ExplicitBoundWithErrors := by
  have log_two : 0 < log 2 := log_pos one_lt_two
  refine ⟨explicitStructure, explicit_explicitStructure, log 2 / 2048 / 6291456, by linarith, fun γ pos le_one => ?_⟩
  have sixth : Tendsto (fun n : ℕ => n / 6) atTop atTop := by growth
  have order : ∀ᶠ n : ℕ in atTop, log 2 / 2048 * (n ^ 2 * log₂ n / log₂ (log₂ n) ^ 2) ≤
      (n / 6 : ℕ) ^ 2 * log (smallBlock (n / 6)) / loglog (n / 6) := by
    simp only [smallBlock, Nat.cast_pow, log_pow]
    growth
  filter_upwards [sixth.eventually (eventually_exists_hardTable_of_sums pos le_one), order]
    with n ⟨_, coins, hard⟩ order
  refine (hard.needsInTotal pos.le ⟨fun v => number n (.inl v), (number_injective n).comp Sum.inl_injective⟩
    (({c | coins c} : Finset _).image fun c => number n (.inr c)) fun a b Z size => ?_).mono ?_
  · rw [← tableStructure_authorized_iff (f := fun Z => coins (∑ j ∈ Z, j)) size]
    refine (sumStructure_authorized_iff _).trans ?_
    simp [(number_injective n).eq_iff, -Sum.exists]
  · linarith [mul_le_mul_of_nonneg_left order (sq_nonneg γ)]

end SuperlinearShares

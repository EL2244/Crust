import ThresholdCircuits.Explicit.Moves
import ThresholdCircuits.Explicit.Merged
import ThresholdCircuits.Statements

/-!
# The crossing identity is an explicit reduction

The summands of the crossing identity have arbitrary tables. So we apply it at one large constant width, and take a
power. A part of the power has two total ranks, and it can be drawn in either of two ways. This is the paper's lemma
that exact reductions are reductions, in the one case in which we need it.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Finset Shared Counters

/-- The Euclidean norm of a pair of ranks. -/
def hypot (a b : ℕ) : ℝ := √(a ^ 2 + b ^ 2)

theorem le_hypot_left (a b : ℕ) : a ≤ hypot a b := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem le_hypot_right (a b : ℕ) : b ≤ hypot a b := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem hypot_add_le (a b c d : ℕ) : hypot (a + c) (b + d) ≤ hypot a b + hypot c d := by
  simp only [hypot, ← Complex.norm_add_mul_I]
  exact le_trans (le_of_eq (congrArg _ (by push_cast; ring))) (norm_add_le _ _)

theorem hypot_sum_le {α : Type} (I : Finset α) (a b : α → ℕ) {x : ℝ} (h : ∀ i, hypot (a i) (b i) ≤ x) :
    hypot (∑ i ∈ I, a i) (∑ i ∈ I, b i) ≤ #I * x := by
  simp only [hypot, ← Complex.norm_add_mul_I] at h ⊢
  simpa [sum_add_distrib, sum_mul] using norm_sum_le_of_le I fun i _ => h i

theorem hypot_div_le {a b N : ℕ} {x : ℝ} (hN : 0 < N) (h : hypot a b ≤ N * x) :
    hypot (a / N + 2) (b / N + 2) ≤ x + 3 := by
  refine (hypot_add_le _ _ 2 2).trans (add_le_add (le_of_mul_le_mul_left (le_trans ?_ h) (Nat.cast_pos.2 hN))
    (Real.sqrt_le_iff.2 (by norm_num)))
  refine Real.le_sqrt_of_sq_le ?_
  rw [hypot, mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_pow, ← mul_pow]
  exact_mod_cast add_le_add (Nat.pow_le_pow_left (Nat.mul_div_le a N) 2) (Nat.pow_le_pow_left (Nat.mul_div_le b N) 2)

variable {V : Type}

/-- Bundles of `m₁` and `m₂` wires, as a sum of at most `2 ^ ρ` terms. Each term can be drawn merged in either
direction, and the pair of its two ranks has norm at most `x`. -/
structure CrossingGadget [DecidableEq V] (ρ m₁ m₂ : ℕ) (x : ℝ) (a b c d o o' w w' : V) where
  count : ℕ
  term : Fin count → ((Fin m₁ ⊕ Fin m₂) ⊕ (Fin m₁ ⊕ Fin m₂) → Bool) → ℤ
  rank : Fin count → Bool → ℕ
  sum_eq : ∀ z, ∑ j, term j z = wireTensor _ z
  across : ∀ j, ∃ cost, Net {a, b, c, d, o, o'} (endLoc (twoBundles m₁ m₂ a b c d))
    (merged m₁ m₂ (rank j true) a b c d o o') cost (term j)
  down : ∀ j, ∃ cost, Net {a, d, c, b, w, w'} (endLoc (twoBundles m₁ m₂ a b c d))
    (merged m₁ m₂ (rank j false) a d c b w w') cost (term j)
  hypot_le : ∀ j, hypot (rank j true) (rank j false) ≤ x
  count_le : count ≤ 2 ^ ρ
  norm_lt : x < 2 ^ ρ
  one_le : 1 ≤ ρ

/-- At the width `32 ρ`, for a large `ρ`, the lower-order terms of the crossing identity are negligible. -/
theorem CrossingIdentity.exists_gadget [DecidableEq V] (identity : CrossingIdentity) (n₁ n₂ : ℕ)
    (a b c d o o' w w' : V) : ∃ ρ, Nonempty (CrossingGadget ρ (32 * ρ * n₁) (32 * ρ * n₂)
      (32 * ρ * (√(2 * (n₁ ^ 2 + n₂ ^ 2)) + 1 / 2)) a b c d o o' w w') := by
  obtain ⟨C, identity⟩ := identity
  obtain ⟨k, k0, k₁, k₂⟩ : ∃ k, 0 < k ∧ n₁ ≤ k ∧ n₂ ≤ k := ⟨n₁ + n₂ + 1, by omega, by omega, by omega⟩
  have few : ∀ᶠ ρ : ℕ in atTop, C * (32 * ρ * k) ^ 2 ≤ 2 ^ ρ := by clear identity; growth
  have slack : ∀ᶠ ρ : ℕ in atTop, C * Real.logb 2 (2 * (32 * ρ * k)) ≤ 16 * ρ := by clear identity few; growth
  have small (x : ℝ) : ∀ᶠ ρ : ℕ in atTop, 32 * ρ * x < (2 : ℝ) ^ ρ := by clear identity few slack; growth
  obtain ⟨ρ, hρ, few, slack, small⟩ :=
    ((eventually_ge_atTop 1).and (few.and (slack.and (small (√(2 * (n₁ ^ 2 + n₂ ^ 2)) + 1 / 2))))).exists
  obtain ⟨m, hm, T, sum, ranks⟩ := identity (32 * ρ * k) (32 * ρ * n₁) (32 * ρ * n₂) (Nat.mul_pos (by omega) k0)
    (Nat.mul_le_mul_left _ k₁) (Nat.mul_le_mul_left _ k₂)
  choose r r' hr hr' norm using ranks
  refine ⟨ρ, ⟨{
    count := m
    term := fun j z => T j (fun i => z (.inl (.inl i))) (fun i => z (.inl (.inr i))) (fun i => z (.inr (.inl i)))
      fun i => z (.inr (.inr i))
    rank := fun j s => bif s then r j else r' j
    sum_eq := fun z => (sum ..).trans (if_congr (by simp [funext_iff]) rfl rfl)
    across := fun j => Net.merged (hr j) a b c d o o'
    down := fun j => (Net.merged (hr' j) a d c b w w').imp fun _ net =>
      net.rename (loc' := endLoc (twoBundles _ _ a b c d))
        (Sum.elim (Sum.map .inl .inr) (Sum.swap ∘ Sum.map .inl .inr)) (by rintro ((_ | _) | (_ | _)) <;> rfl)
    hypot_le := fun j => (norm j).trans ?_
    count_le := hm.trans few, norm_lt := small, one_le := hρ }⟩⟩
  push_cast
  rw [show (2 : ℝ) * ((32 * ρ * n₁) ^ 2 + (32 * ρ * n₂) ^ 2) = (32 * ρ) ^ 2 * (2 * (n₁ ^ 2 + n₂ ^ 2)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  linarith only [slack]

/-- `n` copies of the gadget have polynomially many parts, which are explicit and can be drawn in both ways. -/
theorem CrossingGadget.power [DecidableEq V] {ρ m₁ m₂ : ℕ} {x : ℝ} {a b c d o o' w w' : V}
    (g : CrossingGadget ρ m₁ m₂ x a b c d o o' w w') :
    ∃ budget : Budget, ∀ N, ∀ n ≤ N,
      ExpandsInto 0 (wireTensor ((Fin m₁ ⊕ Fin m₂) × Fin n)) 1 (budget.size N) fun κ G =>
        κ = 0 ∧ ∃ r r', hypot r r' ≤ n * x ∧
          Net {a, b, c, d, o, o'} (endLoc fun p => twoBundles m₁ m₂ a b c d p.1)
            (merged (n * m₁ + 16 * ρ * n) (n * m₂ + 16 * ρ * n) (r + 16 * ρ * n) a b c d o o') (budget.cost 1 N) G ∧
          Net {a, d, c, b, w, w'} (endLoc fun p => twoBundles m₁ m₂ a b c d p.1)
            (merged (n * m₁ + 16 * ρ * n) (n * m₂ + 16 * ρ * n) (r' + 16 * ρ * n) a d c b w w')
            (budget.cost 1 N) G := by
  have card : Fintype.card (Fin g.count) ≤ 2 ^ ρ := by simpa using g.count_le
  have lt (j s) : g.rank j s < 2 ^ ρ := by
    have : (g.rank j s : ℝ) ≤ hypot (g.rank j true) (g.rank j false) := by
      cases s; exacts [le_hypot_right .., le_hypot_left ..]
    exact_mod_cast (this.trans (g.hypot_le j)).trans_lt g.norm_lt
  obtain ⟨b₁, across⟩ := power_merged true g.one_le card lt g.across
  obtain ⟨b₂, down⟩ := power_merged false g.one_le card lt g.down
  refine ⟨(b₁.add b₂).addSize fun N => (N * 2 ^ ρ + 1) ^ 3, fun N n hn =>
    ⟨totals (rankStat g.rank) (Fin n), inferInstance, fun _ => 0,
      fun t z => powerPart (rankStat g.rank) g.term (Fin n) t fun p => z (p.2.map (·, p.1) (·, p.1)),
      le_add_left (card_totals_le (rankStat_lt g.one_le lt) (by simpa using hn)),
      fun z => .zero_rounds zero_le_one ?_, ?_⟩⟩
  · rw [sum_powerPart, wireTensor_prod]
    exact prod_congr rfl fun i _ => g.sum_eq _
  rintro ⟨t, ht⟩
  obtain ⟨j, -, rfl⟩ := mem_image.1 ht
  refine ⟨rfl, _, _, by simpa using hypot_sum_le univ _ _ fun i => g.hypot_le (j i), ?_, ?_⟩
  · exact ((across N n hn j).rename _ (by rintro ⟨_, _ | _⟩ <;> rfl)).mono subset_rfl le_rfl
      (Budget.le_add_right.trans Budget.le_addSize)
  · exact ((down N n hn j).rename _ (by rintro ⟨_, _ | _⟩ <;> rfl)).mono subset_rfl le_rfl
      (Budget.le_add_left.trans Budget.le_addSize)

/-- **The crossing move is explicit.** The extra bits of the power fit into one more wire in each bundle. -/
theorem Achieves.crossing (identity : CrossingIdentity) (n₁ n₂ : ℕ) (a b c d o o' w w' : V) {B : Set (Load V)}
    (hB : ∀ r r' : ℕ, √(r ^ 2 + r' ^ 2) ≤ √(2 * (n₁ ^ 2 + n₂ ^ 2)) + 4 →
      merged (n₁ + 1) (n₂ + 1) r a b c d o o' ∈ B ∨ merged (n₁ + 1) (n₂ + 1) r' a d c b w w' ∈ B) :
    Achieves (n₁ • {(a, c)} + n₂ • {(b, d)}) {o | o.1 ∈ B} := by
  classical
  obtain ⟨ρ, ⟨g⟩⟩ := identity.exists_gadget n₁ n₂ a b c d o o' w w'
  have x0 := Real.sqrt_nonneg (2 * (n₁ ^ 2 + n₂ ^ 2))
  generalize √(2 * ((n₁ : ℝ) ^ 2 + n₂ ^ 2)) = x at hB g x0
  obtain ⟨budget, power⟩ := g.power
  have hρ := g.one_le
  let outcomes (r : ℕ) : Finset (Load V × ℕ) :=
    {(merged (n₁ + 1) (n₂ + 1) r a b c d o o', 0), (merged (n₁ + 1) (n₂ + 1) r a d c b w w', 0)}
  let B₀ := ((range (⌊x + 4⌋₊ + 1)).biUnion outcomes).filter (·.1 ∈ B)
  have listed {r : ℕ} {β} (hr : r ≤ x + 4) (mem : (β, 0) ∈ outcomes r) (hβ : β ∈ B) : (β, 0) ∈ B₀ :=
    mem_filter.2 ⟨mem_biUnion.2 ⟨r, mem_range_succ_iff.2 (Nat.le_floor hr), mem⟩, hβ⟩
  refine ⟨{a, b, c, d, o, o'} ∪ {a, d, c, b, w, w'}, B₀, fun _ h => (mem_filter.1 h).2,
    fun γ hγ => ⟨.free 0, budget, ?_⟩⟩
  filter_upwards [wide_one_le, wide_le (.const (64 * (ρ * n₁) + 64 * (ρ * n₂) + 32 * ρ)),
    wide_le (.const ⌈64 * ρ * (x + 1 / 2)⌉₊)]
  rintro ⟨K, N⟩ (hK : 1 ≤ K) (large : _ + _ ≤ N) (large' : ⌈_⌉₊ ≤ N)
  -- Take just enough copies of the gadget.
  obtain ⟨n, ge, le⟩ : ∃ n, N ≤ 32 * ρ * n ∧ 32 * ρ * n ≤ N + 32 * ρ :=
    ⟨N / (32 * ρ) + 1, (Nat.lt_mul_div_succ _ (by omega)).le, by linarith only [Nat.mul_div_le N (32 * ρ)]⟩
  have hn : n ≤ N := by have := Nat.mul_le_mul_right n hρ; rw [mul_assoc] at le; omega
  have N0 : 0 < N := by omega
  have fits (r : ℕ) (a b c d o o' : V) : merged (n * (32 * ρ * n₁) + 16 * ρ * n) (n * (32 * ρ * n₂) + 16 * ρ * n)
      (r + 16 * ρ * n) a b c d o o' ≤ N • merged (n₁ + 1) (n₂ + 1) (r / N + 2) a b c d o o' := by
    have side {l} (hl : 64 * (ρ * l) + 32 * ρ ≤ N) : n * (32 * ρ * l) + 16 * ρ * n ≤ N * (l + 1) := by
      linarith only [Nat.mul_le_mul_right l le, le, hl]
    have middle : r + 16 * ρ * n ≤ N * (r / N + 2) := by
      linarith only [Nat.lt_mul_div_succ r N0, side (l := 0) (by omega)]
    refine (merged_mono (side (by omega)) (side (by omega)) middle ..).trans_eq ?_
    simp only [merged, nsmul_add, smul_smul]
  refine .of_wires (fun p : _ × Fin n => twoBundles _ _ a b c d p.1) ?_ ((power N n hn).mono le_rfl le_rfl ?_)
  · rw [loadOf_fst]
    simp only [twoBundles, loadOf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, nsmul_add, smul_smul]
    refine add_le_add ?_ ?_ <;>
      exact nsmul_le_nsmul_left (Multiset.zero_le _) ((Nat.mul_le_mul_right _ ge).trans_eq (by ring))
  rintro _ G ⟨rfl, r, r', norm, across, down⟩
  have bound : hypot (r / N + 2) (r' / N + 2) ≤ x + 4 := by
    have := mul_le_mul_of_nonneg_right (mod_cast le : (32 * ρ * n : ℝ) ≤ N + 32 * ρ) (by positivity : 0 ≤ x + 1 / 2)
    linarith only [hypot_div_le (x := x + 1) N0 (norm.trans (by linarith only [this, Nat.ceil_le.1 large']))]
  obtain mem | mem := hB _ _ bound
  · exact .exact hγ (listed ((le_hypot_left ..).trans bound) (mem_insert_self ..) mem)
      (across.mono subset_union_left (fits ..) (budget.cost_mono hK N))
  · exact .exact hγ (listed ((le_hypot_right ..).trans bound) (mem_insert_of_mem (mem_singleton_self _)) mem)
      (down.mono subset_union_right (fits ..) (budget.cost_mono hK N))

end ThresholdCircuits

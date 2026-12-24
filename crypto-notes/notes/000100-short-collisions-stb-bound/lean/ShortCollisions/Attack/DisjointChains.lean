import ShortCollisions.Runs.Model

/-!
# Hellman's table

If `m t²` is well below `N`, then of `m` chains of `t` steps in a random function, half on average meet neither themselves nor an
earlier chain.
-/

noncomputable section
namespace ShortCollisions.Attack
open Fintype

variable {V : Type} {f f' : V → V} {s : V} {n t : ℕ}

theorem iterate_congr (agree : ∀ i < n, f' (f^[i] s) = f (f^[i] s)) {i : ℕ} (le : i ≤ n) : f'^[i] s = f^[i] s := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), agree i le]

/-- The chains of `t` steps from `starts` repeat no point. -/
def DisjointChains (f : V → V) (t : ℕ) (starts : Finset V) : Prop :=
  Set.InjOn (fun p : V × ℕ => f^[p.2] p.1) (starts ×ˢ Set.Iic t)

variable [DecidableEq V] {starts : Finset V}

/-- The points of the chains from `starts`, and the first `n` points of the chain from `s`. -/
def visited (t : ℕ) (starts : Finset V) (s : V) (n : ℕ) (f : V → V) : Finset V :=
  (starts ×ˢ Finset.range (t + 1)).image (fun p => f^[p.2] p.1) ∪ (Finset.range n).image (f^[·] s)

theorem mem_visited_of_start {s' : V} (h : s' ∈ starts) {i : ℕ} (le : i ≤ t) : f^[i] s' ∈ visited t starts s n f :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(s', i), Finset.mem_product.2 ⟨h, Finset.mem_range.2 (Nat.lt_succ_of_le le)⟩, rfl⟩)

theorem mem_visited_of_lt {i : ℕ} (lt : i < n) : f^[i] s ∈ visited t starts s n f :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 lt, rfl⟩)

theorem card_visited_le (le : n ≤ t + 1) : (visited t starts s n f).card ≤ (starts.card + 1) * (t + 1) :=
  (Finset.card_union_le _ _).trans <| (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans <| by
    simpa [Nat.succ_mul] using le

variable [Fintype V] [Nonempty V]

theorem pr_visited_le (le : n ≤ t + 1) : (unif V).pr (· ∈ visited t starts s n f) ≤ (starts.card + 1) * (t + 1) / card V := by
  rw [pr_unif_mem]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_visited_le le) (Nat.cast_nonneg _)

/-- A step from a new point rarely leads to an old one. -/
theorem pr_first_repeat_le (s : V) (le : n ≤ t) :
    ((unif (V → V)).pr fun f => f^[n] s ∉ visited t starts s n f ∧ f (f^[n] s) ∈ visited t starts s (n + 1) f) ≤
      2 * ((starts.card + 1) * (t + 1) / card V) := by
  refine ((randomFunction V V).ex_fresh_le (visited t starts s n) (·^[n] s)
    (fun f v => ind (f^[n] s ∉ visited t starts s n f ∧ v ∈ visited t starts s (n + 1) f)) (by simp) (fun _ => Finset.card_le_univ _)
    (fun _ _ => ind_nonneg _) ?known ?new).trans (mul_le_mul_of_nonneg_left
      (Law.ex_le_const _ fun f => (Law.pr_mono _ fun _ h => h.2).trans (pr_visited_le (Nat.succ_le_succ le))) zero_le_two)
  case new => exact fun f v k hk same => ind_of_not fun h => h.1 ((Model.sameEdge_function _ _ _).1 same ▸ hk)
  intro f f' agree
  have own {i} (le : i ≤ n) : f'^[i] s = f^[i] s := iterate_congr (fun _ lt => agree _ (mem_visited_of_lt lt)) le
  have same {k} (le : k ≤ n + 1) : visited t starts s k f' = visited t starts s k f := by
    refine congrArg₂ (· ∪ ·) (Finset.image_congr fun p hp => ?_) (Finset.image_congr fun i hi => own ?_)
    · obtain ⟨start, step⟩ := Finset.mem_product.1 hp
      exact iterate_congr (n := t) (fun _ lt => agree _ (mem_visited_of_start start lt.le))
        (Nat.le_of_lt_succ (Finset.mem_range.1 step))
    · have := Finset.mem_range.1 hi; omega
  exact ⟨same n.le_succ, own le_rfl, by simp only [own le_rfl, same n.le_succ, same le_rfl]⟩

/-- So a chain from a uniform start rarely meets itself or the earlier chains. -/
theorem pr_repeats_le (starts : Finset V) (le : n ≤ t) :
    ((unif V).ex fun s => (unif (V → V)).pr fun f => ¬∀ i < n + 1, f^[i] s ∉ visited t starts s i f) ≤
      (2 * n + 1) * ((starts.card + 1) * (t + 1) / card V) := by
  induction n with
  | zero =>
    simp only [← ex_ind, Law.ex_comm (unif V), Nat.zero_add, Nat.lt_one_iff, forall_eq, not_not, Nat.cast_zero, mul_zero,
      zero_add, one_mul]
    refine Law.ex_le_const _ fun f => le_trans ?_ (pr_visited_le (f := f) (s := Classical.arbitrary V) (Nat.zero_le _))
    simp only [ex_ind, visited, Finset.range_zero, Finset.image_empty, Function.iterate_zero, id_eq, le_refl]
  | succ n ih =>
    refine (Law.ex_mono _ fun s =>
      (Law.pr_le_add _ (F := fun f : V → V => ¬∀ i < n + 1, f^[i] s ∉ visited t starts s i f) ?split).trans
        (add_le_add le_rfl (pr_first_repeat_le (starts := starts) s (Nat.le_of_succ_le le)))).trans ?_
    case split =>
      exact fun f repeats => not_or_of_imp fun free => ⟨free n n.lt_succ_self, not_not.1 fun h =>
        repeats (Nat.forall_lt_succ_right.2 ⟨free, by rwa [Function.iterate_succ_apply']⟩)⟩
    rw [Law.ex_add, Law.ex_const]
    push_cast
    linarith [ih (by omega)]

/-- **There are `m` starts of which half, on average, give disjoint chains.** -/
theorem exists_disjointChains (t m : ℕ) (sparse : 2 * ((2 * t + 1) * (m * (t + 1))) ≤ card V) :
    ∃ (starts : Finset V) (kept : (V → V) → Finset V), starts.card ≤ m ∧ (∀ f, kept f ⊆ starts ∧ DisjointChains f t (kept f)) ∧
      m / 2 ≤ (unif (V → V)).ex fun f => (kept f).card := by
  induction m with
  | zero => exact ⟨∅, fun _ => ∅, le_rfl, by simp [DisjointChains], by simp⟩
  | succ m ih =>
    obtain ⟨starts, kept, few, good, many⟩ := ih (le_trans (by gcongr; omega) sparse)
    -- By averaging, some further start has a chain that is free of the others half of the time.
    let free (s : V) (f : V → V) : Prop := ∀ i < t + 1, f^[i] s ∉ visited t starts s i f
    obtain ⟨s, best⟩ := (unif V).exists_le_ex fun s => (unif (V → V)).pr fun f => ¬free s f
    have half : 1 - (unif (V → V)).pr (free s) ≤ 1 / 2 := by
      refine (Law.pr_not _ _).ge.trans (best.trans ((pr_repeats_le starts le_rfl).trans ?_))
      rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 card_pos) two_pos, one_mul, mul_comm]
      exact_mod_cast le_trans (by gcongr) sparse
    -- Keep it whenever it is.
    refine ⟨insert s starts, fun f => if free s f then insert s (kept f) else kept f,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ few), fun f => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      swap
      · exact ⟨(good f).1.trans (Finset.subset_insert _ _), (good f).2⟩
      refine ⟨Finset.insert_subset_insert _ (good f).1, ?_⟩
      rintro ⟨u, i⟩ ⟨hu : u ∈ _, hi : i ≤ t⟩ ⟨u', i'⟩ ⟨hu' : u' ∈ _, hi' : i' ≤ t⟩ (e : f^[i] u = f^[i'] u')
      obtain rfl | old := Finset.mem_insert.1 hu <;> obtain rfl | old' := Finset.mem_insert.1 hu'
      · exact congrArg _ (le_antisymm (not_lt.1 fun lt => h i (by omega) (e ▸ mem_visited_of_lt lt))
          (not_lt.1 fun lt => h i' (by omega) (e ▸ mem_visited_of_lt lt)))
      · exact (h i (by omega) (e ▸ mem_visited_of_start ((good f).1 old') hi')).elim
      · exact (h i' (by omega) (e ▸ mem_visited_of_start ((good f).1 old) hi)).elim
      · exact (good f).2 (Set.mk_mem_prod old hi) (Set.mk_mem_prod old' hi') e
    · have grows (f : V → V) : ((if free s f then insert s (kept f) else kept f).card : ℝ) = (kept f).card + ind (free s f) := by
        split_ifs with h
        · rw [ind_of h, Finset.card_insert_of_notMem fun old => h 0 t.succ_pos (mem_visited_of_start ((good f).1 old) t.zero_le),
            Nat.cast_succ]
        · rw [ind_of_not h, add_zero]
      simp only [grows, Law.ex_add, ex_ind, Nat.cast_succ]
      linarith

end ShortCollisions.Attack

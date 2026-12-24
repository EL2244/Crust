import AdviceCollisions.ClassicalBounds.OneRun

/-!
# What the earlier runs have seen

With two blocks, the old edges can serve only as the second edges of the walks. They help if a vertex has a loop or a pair of
edges with a common head, or if two vertices have edges with a common head. This file shows that `k` runs of `t` queries find only
`O(k)` vertices of the first kind, and `O(k t lg N + k²)` pairs of the second.
-/

noncomputable section
namespace AdviceCollisions.ClassicalBounds
open Finset
variable {V Block : Type} [Fintype V] [DecidableEq V] {k t j L : ℕ}

/-! ## Edges with a common head -/

/-- The number of edges with the head `w`. -/
def inDegree (G : Finset (Edge V Block)) (w : V) : ℕ := #{e ∈ G | e.2 = w}

/-- The number of ordered pairs of edges, equal or not, with a common head. -/
def claws (G : Finset (Edge V Block)) : ℕ := ∑ w, inDegree G w ^ 2

/-- The vertices from which `w` is at most one edge away. -/
def behind (G : Finset (Edge V Block)) (w : V) : Finset V := insert w (tails {e ∈ G | e.2 = w})

/-- Walks of at most one edge lead from `u` and from `v` to the same vertex. -/
def Meet (G : Finset (Edge V Block)) (u v : V) : Prop := ∃ w, u ∈ behind G w ∧ v ∈ behind G w

/-- If there are few claws, then two uniform vertices rarely meet. -/
theorem pr_meet_le [Nonempty V] (G : Finset (Edge V Block)) {c : ℕ} (few : claws G ≤ c) :
    ((unif V).ex fun u => (unif V).pr (Meet G u)) ≤ (Fintype.card V + 3 * c) / Fintype.card V ^ 2 := by
  have pairs : ∑ w, #(behind G w) ^ 2 ≤ Fintype.card V + 3 * c := calc
    _ ≤ ∑ w, (1 + 3 * inDegree G w ^ 2) := sum_le_sum fun w _ => by
        have size : #(behind G w) ≤ inDegree G w + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
        linarith [Nat.pow_le_pow_left size 2, Nat.le_self_pow two_ne_zero (inDegree G w)]
    _ ≤ _ := by simpa [sum_add_distrib, ← mul_sum, claws] using few
  calc _ = ((unif V).prod (unif V)).pr fun p => ∃ w, p.1 ∈ behind G w ∧ p.2 ∈ behind G w := rfl
    _ ≤ ∑ w, ((unif V).prod (unif V)).pr fun p => p.1 ∈ behind G w ∧ p.2 ∈ behind G w := Law.pr_exists_le _ _
    _ = ∑ w, (#(behind G w) : ℝ) ^ 2 / Fintype.card V ^ 2 := sum_congr rfl fun w _ => by
        rw [Law.pr_prod_and _ _ (· ∈ behind G w) (· ∈ behind G w), pr_unif_mem, ← sq, div_pow]
    _ ≤ _ := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast pairs) (sq_nonneg _)

/-- If no `j` vertices receive `j L` edges, then fewer than `j L` edges lead to a vertex of degree `L` or more. -/
theorem claws_le {G : Finset (Edge V Block)} (hj : j ≤ Fintype.card V)
    (spread : ∀ s : Finset V, #s = j → #{e ∈ G | e.2 ∈ s} < j * L) : claws G ≤ L * #G + (j * L) ^ 2 := by
  have received (s : Finset V) : ∑ w ∈ s, inDegree G w = #{e ∈ G | e.2 ∈ s} := sum_card_fiberwise_eq_card_filter G s _
  let heavy : Finset V := {w | L ≤ inDegree G w}
  have few : ∑ w ∈ heavy, inDegree G w ≤ j * L := by
    rcases le_total #heavy j with small | large
    · obtain ⟨s, subset, size⟩ := exists_superset_card_eq small hj
      exact (sum_le_sum_of_subset subset).trans ((received s).trans_le (spread s size).le)
    · obtain ⟨s, subset, rfl⟩ := exists_subset_card_eq large
      have crowded := sum_le_sum fun w (mem : w ∈ s) => (mem_filter.1 (subset mem)).2
      exact absurd (spread s rfl) (by simpa [received] using crowded)
  calc claws G ≤ ∑ w, (L * inDegree G w + j * L * if L ≤ inDegree G w then inDegree G w else 0) := sum_le_sum fun w _ => by
        rw [sq]
        split_ifs with large
        · exact le_add_left (Nat.mul_le_mul_right _
            ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ w, large⟩)).trans few))
        · exact le_add_right (Nat.mul_le_mul_right _ (by omega))
    _ = L * #G + j * L * ∑ w ∈ heavy, inDegree G w := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, received univ, filter_true_of_mem fun _ _ => mem_univ _]
    _ ≤ _ := by rw [sq]; gcongr

variable [Fintype Block] [DecidableEq Block]

/-- **The earlier runs find few claws.** A union bound over the sets of `j` vertices costs a factor of two for each of the
`k = j L` runs. -/
theorem few_claws [Nonempty V] (t : ℕ) (hj : j ≤ Fintype.card V) (hL : Fintype.card V ≤ 2 ^ L) :
    HardToFind (j * L * t) (fun G : Finset (Edge V Block) => L * (j * L * t) + (j * L) ^ 2 < claws G)
      ((2 * (3 * t * (j / Fintype.card V))) ^ (j * L)) := by
  have each (s : Finset V) (mem : s ∈ powersetCard j univ) :=
    hardToFind_count (j * L) t j (count := fun G : Finset (Edge V Block) => #{e ∈ G | e.2 ∈ s}) rfl fun G x =>
      ⟨s, (mem_powersetCard.1 mem).2.le, fun v => by rw [filter_insert]; split_ifs; exacts [card_insert_le _ _, le_rfl]⟩
  refine (HardToFind.exists_mem each).mono (fun G small many => ?_) ?_
  · by_contra! spread
    exact many.not_ge ((claws_le hj fun s size => spread s (mem_powersetCard.2 ⟨subset_univ s, size⟩)).trans (by gcongr))
  have sets : #(powersetCard j (univ : Finset V)) ≤ 2 ^ (j * L) := by
    rw [card_powersetCard, card_univ, pow_mul']
    exact (Nat.choose_le_pow _ j).trans (Nat.pow_le_pow_left hL j)
  rw [mul_pow 2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sets) (by positivity)

/-! ## Loops and pairs -/

/-- The vertices from which one more block finishes a collision: those with a loop, or with two edges that have a common head. -/
def targets (G : Finset (Edge V Block)) : Finset V := {v | ∃ m w, ((v, m), w) ∈ G ∧ (w = v ∨ ∃ m' ≠ m, ((v, m'), w) ∈ G)}

/-- The edges with the tail `v`. -/
def edgesFrom (G : Finset (Edge V Block)) (v : V) : Finset (Edge V Block) := {e ∈ G | e.1.1 = v}

/-- An edge can make only its tail a target, and only if it leads back there or to the head of another edge from there. -/
theorem new_target {G : Finset (Edge V Block)} {u v w : V} {m : Block} (after : u ∈ targets (insert ((v, m), w) G))
    (before : u ∉ targets G) : u = v ∧ w ∈ insert v ((edgesFrom G v).image Prod.snd) := by
  suffices u = v ∧ (w = v ∨ ∃ m', ((v, m'), w) ∈ G) from this.imp_right fun h =>
    mem_insert.2 (h.imp_right fun ⟨_, mem⟩ => mem_image.2 ⟨_, mem_filter.2 ⟨mem, rfl⟩, rfl⟩)
  simp only [targets, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq] at after before
  grind

/-- The targets with fewer than `t` edges. -/
def cheapTargets (t : ℕ) (G : Finset (Edge V Block)) : Finset V := {v ∈ targets G | #(edgesFrom G v) < t}

/-- A query has at most `t` answers that make a cheap target. -/
theorem exists_lucky (t : ℕ) (G : Finset (Edge V Block)) (v : V) (m : Block) : ∃ lucky : Finset V, #lucky ≤ t ∧
    ∀ w, #(cheapTargets t (insert ((v, m), w) G)) ≤ #(cheapTargets t G) + if w ∈ lucky then 1 else 0 := by
  obtain ⟨lucky, few, holds⟩ : ∃ lucky : Finset V, #lucky ≤ t ∧
      (#(edgesFrom G v) < t → lucky = insert v ((edgesFrom G v).image Prod.snd)) := by
    by_cases low : #(edgesFrom G v) < t
    exacts [⟨_, (card_insert_le _ _).trans (card_image_le.trans_lt low), fun _ => rfl⟩, ⟨∅, t.zero_le, (absurd · low)⟩]
  have only_tail {u w : V} (after : u ∈ cheapTargets t (insert ((v, m), w) G)) (before : u ∉ cheapTargets t G) :
      u = v ∧ w ∈ lucky := by
    have low : #(edgesFrom G u) < t := (card_le_card (filter_subset_filter _ (subset_insert _ G))).trans_lt (mem_filter.1 after).2
    obtain ⟨rfl, hit⟩ := new_target (mem_filter.1 after).1 fun mem => before (mem_filter.2 ⟨mem, low⟩)
    exact ⟨rfl, holds low ▸ hit⟩
  refine ⟨lucky, few, fun w => ?_⟩
  split_ifs with hit
  · exact (card_le_card fun u mem => mem_insert.2 (or_iff_not_imp_right.2 fun new => (only_tail mem new).1)).trans
      (card_insert_le v _)
  · exact card_le_card fun u mem => by_contra fun new => hit (only_tail mem new).2

/-- **The earlier runs find few targets.** They have enough queries for only `k` targets that are not cheap. -/
theorem few_targets [Nonempty V] (k : ℕ) (ht : 0 < t) :
    HardToFind (k * t) (fun G : Finset (Edge V Block) => 2 * k ≤ #(targets G)) ((3 * t * (t / Fintype.card V)) ^ k) := by
  refine (hardToFind_count k t t (count := fun G => #(cheapTargets t G)) (by simp [cheapTargets, targets])
    fun G x => exists_lucky t G x.1 x.2).mono (fun G small many => ?_) le_rfl
  let costly := {v ∈ targets G | ¬#(edgesFrom G v) < t}
  have spent : #costly * t ≤ k * t := calc
    _ ≤ ∑ v ∈ costly, #(edgesFrom G v) := by simpa using sum_le_sum fun v (mem : v ∈ costly) => not_lt.1 (mem_filter.1 mem).2
    _ ≤ _ := (sum_card_fiberwise_eq_card_filter G costly _).trans_le ((card_filter_le _ _).trans small)
  have total : #(cheapTargets t G) + #costly = #(targets G) := card_filter_add_card_filter_not _
  linarith [Nat.le_of_mul_le_mul_right spent ht]

end AdviceCollisions.ClassicalBounds

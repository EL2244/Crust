import ReversibleCircuits.BackToGates
/-!
# Gates on a line, and brickwork (Section 3)

In the folded ring every gate lies within 17 consecutive wires. A few SWAP gates walk its outer wires inwards and make it a gate
on adjacent wires, so it removes little from any function from which those gates remove little. That gives the gap on a line,
and the detectability lemma turns it into a constant gap for brickwork.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n m t : ℕ} {f : Tuple n t → ℝ}

/-- The group of the gates on the wires `l`, `l + 1` and `l + 2`. The paper's `ε_{Iₗ}` is `loss (brick l) f`. -/
def brick (l : Fin (n - 2)) : Subgroup (Perm (Str n)) := actingOn (wires (adjacent l))

/-- The sum of `ε²` over the bricks that lie between the wires `a` and `c`. -/
def lossBetween (f : Tuple n t → ℝ) (a c : ℕ) : ℝ := ∑ l : Fin (n - 2) with a ≤ l.val ∧ l.val + 2 ≤ c, loss (brick l) f ^ 2

theorem lossBetween_nonneg (f : Tuple n t → ℝ) (a c : ℕ) : 0 ≤ lossBetween f a c := sum_nonneg fun _ _ => sq_nonneg _

/-! ## Walking the wires together -/

/-- The Cauchy–Schwarz inequality, one term at a time. -/
theorem sq_add_two_mul_le {e ε K S : ℝ} (hK : 0 < K) (h : e ^ 2 ≤ K * S) : (e + 2 * ε) ^ 2 ≤ (K + 4) * (ε ^ 2 + S) := by
  refine le_of_mul_le_mul_left ?_ hK
  linarith [sq_nonneg (2 * e - K * ε), mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K + 4)]

/-- One SWAP gate in the brick `l` takes the wires `S`, which lie between `a` and `c`, to wires `S'` that lie between `a'` and `c'`.
If that brick lies in the first interval and not in the second, a bound for `S'` gives one for `S`. -/
theorem sq_loss_le_of_swap {S S' : Finset (Fin n)} {a c a' c' k : ℕ} (l : Fin (n - 2)) (u v : Fin n)
    (within : (l.val ≤ u ∧ u ≤ l.val + 2) ∧ l.val ≤ v ∧ v ≤ l.val + 2) (takes : ∀ x ∈ S, Equiv.swap u v x ∈ S')
    (shrinks : a ≤ a' ∧ c' ≤ c ∧ (a ≤ l.val ∧ l.val + 2 ≤ c) ∧ ¬(a' ≤ l.val ∧ l.val + 2 ≤ c'))
    (bound : loss (actingOn S') f ^ 2 ≤ (1 + 4 * k) * lossBetween f a' c') :
    loss (actingOn S) f ^ 2 ≤ (1 + 4 * (k + 1 : ℕ)) * lossBetween f a c := by
  have swap : relabel (Equiv.swap u v) ∈ brick l :=
    relabel_swap_mem (mem_wires_adjacent.2 within.1) (mem_wires_adjacent.2 within.2)
  calc loss (actingOn S) f ^ 2 ≤ (loss (actingOn S') f + 2 * loss (brick l) f) ^ 2 :=
        pow_le_pow_left₀ (loss_nonneg ..) (loss_le_of_conj swap (conj_mem_actingOn takes)) 2
    _ ≤ (1 + 4 * k + 4) * (loss (brick l) f ^ 2 + lossBetween f a' c') := sq_add_two_mul_le (by positivity) bound
    _ ≤ (1 + 4 * k + 4) * lossBetween f a c := by
        gcongr
        rw [lossBetween, ← sum_insert (f := fun l => loss (brick l) f ^ 2) fun h => shrinks.2.2.2 (mem_filter.1 h).2]
        refine sum_le_sum_of_subset_of_nonneg (fun j => ?_) fun _ _ _ => sq_nonneg _
        simp only [mem_insert, mem_filter, mem_univ, true_and]
        omega
    _ = _ := by push_cast; ring

/-- Three wires `a < b < c` become adjacent after `⌊(b - a) / 2⌋ + ⌊(c - b) / 2⌋` SWAP gates, all in different bricks. -/
theorem sq_loss_le_lossBetween (k : ℕ) {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (swaps : (b - a : ℕ) / 2 + (c - b : ℕ) / 2 = k) : loss (actingOn {a, b, c}) f ^ 2 ≤ (1 + 4 * k) * lossBetween f a c := by
  induction k generalizing a c with
  | zero =>
    let l : Fin (n - 2) := ⟨a, by omega⟩
    have : {a, b, c} = wires (adjacent l) := by
      ext u
      simp only [mem_insert, mem_singleton, mem_wires_adjacent, l]
      omega
    rw [this, Nat.cast_zero, mul_zero, add_zero, one_mul]
    exact single_le_sum (f := fun l => loss (brick l) f ^ 2) (fun _ _ => sq_nonneg _) (by simp [l]; omega)
  | succ k ih =>
    by_cases far : a.val + 2 ≤ b
    · obtain ⟨a', ha'⟩ : ∃ a' : Fin n, a'.val = min (a.val + 2) (b - 1) := ⟨⟨_, by omega⟩, rfl⟩
      obtain ⟨l, hl⟩ : ∃ l : Fin (n - 2), l.val = a := ⟨⟨a, by omega⟩, rfl⟩
      have : b ≠ a ∧ b ≠ a' ∧ c ≠ a ∧ c ≠ a' := by omega
      exact sq_loss_le_of_swap l a a' (by omega) (by simp [swap_apply_def, this]) (by omega) (ih (a := a') (by omega) hbc (by omega))
    · obtain ⟨c', hc'⟩ : ∃ c' : Fin n, c'.val = max (c.val - 2) (b + 1) := ⟨⟨_, by omega⟩, rfl⟩
      obtain ⟨l, hl⟩ : ∃ l : Fin (n - 2), l.val = c - 2 := ⟨⟨c - 2, by omega⟩, rfl⟩
      have : a ≠ c ∧ a ≠ c' ∧ b ≠ c ∧ b ≠ c' := by omega
      exact sq_loss_le_of_swap l c c' (by omega) (by simp [swap_apply_def, this]) (by omega) (ih (c := c') hab (by omega) (by omega))

theorem exists_sorted_wires (w : Triple n) : ∃ a b c, a < b ∧ b < c ∧ wires w = {a, b, c} := by
  have card : #(wires w) = 3 := by simp [wires]
  let e := (wires w).orderEmbOfFin card
  refine ⟨e 0, e 1, e 2, by simp, by simp, ?_⟩
  simpa [Fin.univ_succ, -image_orderEmbOfFin_univ] using ((wires w).image_orderEmbOfFin_univ card).symm

namespace FoldedRing
variable [NeZero m] (R : FoldedRing n m)

/-- The moves whose interval `Jᵢ` contains the wire `u`. -/
def movesAt (u : ℕ) : Finset (ZMod m) := {i | R.left i ≤ u ∧ u < R.right i}

/-- A gate of the move `Xᵢ` needs at most 8 SWAP gates, and `1 + 4 · 8 = 33`. -/
theorem sq_loss_gate_le {i : ZMod m} {w : Triple n} (hw : w ∈ R.triples i) (G : Subgroup (Perm (Str 3))) :
    loss (gatesAt G w) f ^ 2 ≤ 33 * ∑ l : Fin (n - 2) with i ∈ R.movesAt l.val, loss (brick l) f ^ 2 := by
  obtain ⟨a, b, c, hab, hbc, h⟩ := exists_sorted_wires w
  have ha := R.inside i a (R.wires_subset i hw (by simp [h]))
  have hc := R.inside i c (R.wires_subset i hw (by simp [h]))
  have := R.short i
  refine (sq_loss_mono (h ▸ gatesAt_le_actingOn G w)).trans ((sq_loss_le_lossBetween _ hab hbc rfl).trans ?_)
  refine mul_le_mul (by norm_cast; omega) (sum_le_sum_of_subset_of_nonneg (fun l => ?_) fun _ _ _ => sq_nonneg _)
    (lossBetween_nonneg ..) (by norm_num)
  simp only [movesAt, mem_filter, mem_univ, true_and]
  omega

/-- Each brick serves at most `60 + 24 + 14` groups. -/
theorem sum_cost_movesAt_le (u : ℕ) : ∑ i ∈ R.movesAt u, R.cost i ≤ 98 := by
  have each (i) : R.cost i ≤ 14 + (if i = 1 then 46 else 0) + if i = 2 then 10 else 0 := by
    rcases eq_or_ne i 1 with rfl | ne
    · simp [R.cost_one]
    have cost := R.cost_le ne
    have := R.card_le_seven i
    by_cases two : i = 2
    · have := R.card_block_two
      subst two
      rw [ite_eq_left rfl] at cost ⊢
      omega
    · rw [ite_eq_right two] at cost
      omega
  have : #(R.movesAt u) ≤ 3 := R.overlap u
  refine (sum_le_sum fun i _ => each i).trans ?_
  simp only [sum_add_distrib, sum_ite_eq', sum_const, smul_eq_mul]
  split_ifs <;> omega

end FoldedRing

/-- The bricks remove a constant share of every bias between them. -/
theorem le_sum_loss_brick (hn : 14 ≤ n) (ht : t + 2 ≤ 2 ^ n) (hf : IsBias f) :
    1 / 10 ^ 4 * l2Norm f ^ 2 ≤ ∑ l, loss (brick l) f ^ 2 := by
  obtain ⟨m, _, ⟨R⟩⟩ := exists_foldedRing hn
  suffices 1 / 2 * l2Norm f ^ 2 ≤ 98 * (33 * ∑ l, loss (brick l) f ^ 2) by linarith [sq_nonneg (l2Norm f)]
  calc 1 / 2 * l2Norm f ^ 2 ≤ ∑ i, ∑ w ∈ R.triples i, loss (gatesAt (flipsOfDegree (degree i)) w) f ^ 2 :=
        R.half_le_sum_loss_gates ht hf
    _ ≤ ∑ i, R.cost i * (33 * ∑ l : Fin (n - 2) with i ∈ R.movesAt l.val, loss (brick l) f ^ 2) :=
        sum_le_sum fun i _ => R.sum_triples_le i (by positivity) fun w hw => R.sq_loss_gate_le hw _
    _ = ∑ l : Fin (n - 2), (∑ i ∈ R.movesAt l.val, R.cost i : ℝ) * (33 * loss (brick l) f ^ 2) := by
        simp only [mul_sum, sum_mul]
        exact sum_comm' (by simp)
    _ ≤ ∑ l, 98 * (33 * loss (brick l) f ^ 2) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (mod_cast R.sum_cost_movesAt_le l) (by positivity)
    _ = _ := by simp only [mul_sum]

/-- **The lower bound on the gap for gates on a line.** -/
theorem le_spectralGap_nearestNeighbour (hn : 14 ≤ n) (ht : t + 2 ≤ 2 ^ n) :
    1 / 10 ^ 4 / (n - 2) ≤ spectralGap (nearestNeighbour n) t := by
  have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
  have large : (14 : ℝ) ≤ n := mod_cast hn
  rw [nearestNeighbour_eq]
  refine le_spectralGap (div_le_one_of_le₀ (by linarith) (by linarith)) fun f hf => ?_
  rw [ex_unif, Fintype.card_fin, Nat.cast_sub (by omega), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_sum_loss_brick hn ht hf) (by linarith)

/-! ## Brickwork -/

/-- The transition operator of brickwork is the product of the projections of all the bricks. -/
theorem transition_brickwork (n t : ℕ) :
    transition (brickwork n) t = ((brickOrder n).reverse.map fun l => average (brick l) t).prod := by
  simp only [brickwork_eq, transition_inSequence, ← List.map_reverse, List.map_map, randomGateAt_eq]
  rfl

/-- **The constant gap for brickwork.** If a bias came through the three layers with nearly all its length, then the result
would be a bias that every brick almost fixes. -/
theorem sq_biasNorm_brickwork_le (hn : 14 ≤ n) (ht : t + 2 ≤ 2 ^ n) : biasNorm (brickwork n) t ^ 2 ≤ 1 / (1 + 1 / 10 ^ 4 / 16) := by
  let meets (i : Fin (n - 2)) : Finset (Fin (n - 2)) := {j | j ≠ i ∧ j.val ≤ i + 2 ∧ i.val ≤ j + 2}
  have mem (i j) : j ∈ meets i ↔ j ≠ i ∧ j.val ≤ i + 2 ∧ i.val ≤ j + 2 := by simp [meets]
  have few (i) : #(meets i) ≤ 4 :=
    (card_le_card_of_injOn (t := [i.val - 2, i - 1, i + 1, i + 2].toFinset) _
      (fun j hj => by have := (mem i j).1 hj; simp; omega) Fin.val_injective.injOn).trans (List.toFinset_card_le _)
  have comm (i j) (h : j ∉ meets i) : Commute (average (brick i) t) (average (brick j) t) := by
    rcases eq_or_ne j i with rfl | ne
    · rfl
    refine average_comm (actingOn_commute (disjoint_left.2 fun u => ?_))
    simp only [mem, mem_wires_adjacent] at h ⊢
    omega
  rw [← Real.le_sqrt (biasNorm_nonneg ..) (by norm_num), biasNorm_le_iff (Real.sqrt_nonneg _)]
  refine fun f hf => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have lower := le_sum_loss_brick hn ht (hf.step (brickwork n))
  have upper := detectability (fun l => isStarProjection_average (brick l) t) comm (fun i j => by simp only [mem]; omega) few
    (List.nodup_reverse.2 (nodup_brickOrder n)) (by simp [mem_brickOrder]) (congrArg (· *ᵥ f) (transition_brickwork n t))
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have := lower.trans upper
  norm_num at this ⊢
  linarith

end ReversibleCircuits

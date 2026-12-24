import MonotoneMatching.Statements
import MonotoneMatching.Graph.Hardness
import Shared.Algebra.Graphs.Matchings
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# With negations, matching is easy

Perfect matching is decided in polynomial time, and hence by circuits of polynomial size. The algorithm here was chosen for its
short proof. In each round, every left vertex adds one unit of load to its least loaded neighbor. If there is a perfect matching,
then after `t` rounds every load is within `O(√t)` of `t`. If there is none, then by Hall's theorem some set of right vertices has
too few neighbors to keep up.
-/

noncomputable section

namespace MonotoneMatching.LoadBalancing

open Finset

variable {n : ℕ} {x : Fin n × Fin n → Bool} {load : Fin n → ℕ} {u w : Fin n}

/-! ## The algorithm -/

/-- The right vertex `w` is the first among the least loaded neighbors of the left vertex `u`. -/
abbrev Picks (x : Fin n × Fin n → Bool) (load : Fin n → ℕ) (u w : Fin n) : Prop :=
  x (u, w) ∧ ∀ w', x (u, w') → load w ≤ load w' ∧ (load w' = load w → w ≤ w')

/-- The number of left vertices that pick `w`. -/
def gain (x : Fin n × Fin n → Bool) (load : Fin n → ℕ) (w : Fin n) : ℕ := #{u | Picks x load u w}

/-- The loads of the right vertices after `t` rounds. -/
def loads (x : Fin n × Fin n → Bool) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun w => loads x t w + gain x (loads x t) w

/-- After `(n + 1) ^ 5` rounds, every right vertex has received at least `n / (n + 1)` units per round. -/
def Balances (x : Fin n × Fin n → Bool) : Prop := ∀ w, n * (n + 1) ^ 4 ≤ loads x ((n + 1) ^ 5) w

/-! ## It is correct -/

theorem exists_picks (load : Fin n → ℕ) (edge : x (u, w)) : ∃ w, Picks x load u w := by
  obtain ⟨w₁, h₁, least⟩ := exists_min_image {w | x (u, w)} load ⟨w, by simpa⟩
  obtain ⟨w₂, h₂, first⟩ := exists_min_image {w | x (u, w) ∧ load w = load w₁} id ⟨w₁, by simpa using h₁⟩
  simp only [mem_filter, mem_univ, true_and] at least h₂ first
  exact ⟨w₂, h₂.1, fun w' edge => ⟨h₂.2 ▸ least w' edge, fun eq => first w' ⟨edge, eq.trans h₂.2⟩⟩⟩

/-- To bound a weighted sum of the gains, bound what each left vertex contributes. -/
theorem sum_mul_gain_le (weight bound : Fin n → ℤ) (picked : ∀ u w, Picks x load u w → weight w ≤ bound u)
    (isolated : ∀ u, (∀ w, ¬x (u, w)) → 0 ≤ bound u) : ∑ w, weight w * gain x load w ≤ ∑ u, bound u := by
  simp only [gain, card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  by_cases h : ∃ w, Picks x load u w
  · obtain ⟨w, hw⟩ := h
    have unique (w') (hw' : Picks x load u w') : w' = w := by have := hw.2 w' hw'.1; have := hw'.2 w hw.1; omega
    rw [Fintype.sum_eq_single w fun w' ne => by rw [ite_eq_right (mt (unique w') ne)]; simp, ite_eq_left hw]
    simpa using picked u w hw
  · rw [sum_eq_zero fun w _ => by rw [ite_eq_right fun hw => h ⟨w, hw⟩]; simp]
    exact isolated u fun w edge => h (exists_picks load edge)

/-- A set of right vertices receives at most one unit per round from each of its neighbors. -/
theorem sum_loads_le (S N : Finset (Fin n)) (neighbors : ∀ u, ∀ w ∈ S, x (u, w) → u ∈ N) (t : ℕ) :
    ∑ w ∈ S, loads x t w ≤ t * #N := by
  induction t with
  | zero => simp [loads]
  | succ t ih =>
    have round : (∑ w ∈ S, gain x (loads x t) w : ℤ) ≤ #N := by
      simpa using sum_mul_gain_le (x := x) (load := loads x t) (fun w => if w ∈ S then 1 else 0)
        (fun u => if u ∈ N then 1 else 0) (fun u w picks => by have := neighbors u w; have := picks.1; grind) (by grind)
    rw [loads, sum_add_distrib, add_one_mul]
    exact add_le_add ih (by exact_mod_cast round)

/-- If the loads keep up, then Hall's condition holds. -/
theorem Balances.hasPerfectMatching (h : Balances x) : HasPerfectMatching {e | x e} := by
  have hall (S N : Finset (Fin n)) (neighbors : ∀ u, ∀ w ∈ S, x (u, w) → u ∈ N) : #S ≤ #N := by
    have total : #S * (n * (n + 1) ^ 4) ≤ (n + 1) ^ 5 * #N :=
      (card_nsmul_le_sum S _ _ fun w _ => h w).trans (sum_loads_le S N neighbors _)
    have ratio : n * #S ≤ (n + 1) * #N := Nat.le_of_mul_le_mul_left (c := (n + 1) ^ 4) (by linarith) (by positivity)
    have fits : #S ≤ n := by simpa using card_le_univ S
    by_contra! fewer
    linarith [Nat.mul_le_mul_left n (show #N + 1 ≤ #S from fewer)]
  obtain ⟨mate, inj, edges⟩ := (all_card_le_biUnion_card_iff_exists_injective fun w => {u | x (u, w)}).1 fun S =>
    hall S _ fun u w hw edge => mem_biUnion.2 ⟨w, hw, by simpa⟩
  let σ := Equiv.ofBijective mate (Finite.injective_iff_bijective.1 inj)
  refine hasPerfectMatching_iff.2 ⟨σ.symm, σ.surjective.forall.2 fun w => ?_⟩
  rw [σ.symm_apply_apply]
  exact (mem_filter.1 (edges w)).2

/-- If there is a perfect matching, then the squares of the deviations grow only linearly, because each left vertex picks a
neighbor that is no more loaded than its partner. -/
theorem sum_sq_deviation_le (σ : Equiv.Perm (Fin n)) (edges : ∀ u, x (u, σ u)) (t : ℕ) :
    ∑ w, (loads x t w - t : ℤ) ^ 2 ≤ t * (n + 1) ^ 3 := by
  induction t with
  | zero => simp [loads]
  | succ t ih =>
    let d (w : Fin n) : ℤ := loads x t w - t
    let g (w : Fin n) : ℤ := gain x (loads x t) w
    have greedy : ∑ w, d w * g w ≤ ∑ w, d w :=
      (sum_mul_gain_le d (fun u => d (σ u)) (fun u w picks => by simpa [d] using (picks.2 _ (edges u)).1)
        fun u isolated => (isolated _ (edges u)).elim).trans_eq (Equiv.sum_comp σ d)
    have step (w) : (loads x (t + 1) w - (t + 1 : ℕ) : ℤ) ^ 2 ≤ d w ^ 2 + 2 * (d w * g w - d w) + (n + 1) ^ 2 := by
      have : 0 ≤ g w ∧ g w ≤ n := ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ((card_le_univ _).trans (by simp))⟩
      have : (g w - 1) ^ 2 ≤ (n + 1) ^ 2 := sq_le_sq' (by omega) (by omega)
      rw [show (loads x (t + 1) w - (t + 1 : ℕ) : ℤ) = d w + (g w - 1) by simp only [loads, d, g]; omega]
      linarith
    refine (sum_le_sum fun w _ => step w).trans ?_
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    linarith [show ∑ w, d w ^ 2 ≤ _ from ih, sq_nonneg (n + 1 : ℤ)]

/-- **The algorithm decides perfect matching.** -/
theorem hasPerfectMatching_iff_balances : HasPerfectMatching {e | x e} ↔ Balances x := by
  refine ⟨fun h w => ?_, Balances.hasPerfectMatching⟩
  obtain ⟨σ, edges⟩ := hasPerfectMatching_iff.1 h
  have deviation := (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ w)).trans (sum_sq_deviation_le σ edges ((n + 1) ^ 5))
  have := (abs_le_of_sq_le_sq' (b := (n + 1 : ℤ) ^ 4) (deviation.trans_eq (by push_cast; ring)) (by positivity)).1
  rw [← Int.ofNat_le]
  push_cast at this ⊢
  linarith

/-! ## It takes polynomial time -/

open Complexity

theorem loads_le (t : ℕ) (w : Fin n) : loads x t w ≤ t * n := by
  induction t with
  | zero => simp [loads]
  | succ t ih => exact (add_one_mul t n).ge.trans' (add_le_add ih ((card_le_univ _).trans (by simp)))

theorem polyTime_loads : PolyTime fun G : Σ n, Fin n × Fin n → Bool => loads G.2 ((G.1 + 1) ^ 5) := by
  -- A table of small numbers has the same code as a table with values in a small finite type.
  have small : SmallIf enc fun (G : Σ n, Fin n × Fin n → Bool) (load : Fin G.1 → ℕ) =>
      ∀ w, load w < (G.1 + 1) ^ 5 * G.1 + 1 := by
    obtain ⟨b, hb, le⟩ : Bounded enc fun G : Σ n, Fin n × Fin n → Bool => Fin G.1 → Fin ((G.1 + 1) ^ 5 * G.1 + 1) := by polytime
    refine ⟨b, hb, fun G load h => (le G fun w => ⟨load w, h w⟩).trans' (le_of_eq ?_)⟩
    show (Tree.ofList (.map enc (.map _ _))).size = (Tree.ofList (.map enc (.map _ _))).size
    rw [List.map_map, List.map_map]
    rfl
  exact PTime.polyTime <| .recursion (σ := fun G : Σ n, Fin n × Fin n → Bool => loads G.2) (n := fun G => (G.1 + 1) ^ 5)
    (fun G _ load w => load w + gain G.2 load w) (fun _ _ => rfl) small
    (fun G t ht w => Nat.lt_succ_of_le ((loads_le t w).trans (Nat.mul_le_mul_right _ ht))) (by polytime)
    (by simp only [loads]; polytime) (by polytime)

end LoadBalancing

open Complexity LoadBalancing

/-- **Perfect matching is decided in polynomial time.** -/
theorem matching_polyDecidable : PolyDecidable {G : Σ n, Fin n × Fin n → Bool | HasPerfectMatching {e | G.2 e}} := by
  simp only [hasPerfectMatching_iff_balances]
  polytime [polyTime_loads]

/-- **If negations are allowed, polynomial size is enough.** -/
theorem matching_with_negations : MatchingWithNegations := by
  classical
  obtain ⟨c, circuits⟩ := PolyTime.hasCirc (X := fun n => Fin n × Fin n → Bool) (Y := fun _ => Bool)
    (f := fun _ x => decide (HasPerfectMatching {e | x e})) matching_polyDecidable
  exact ⟨c, fun n => hasCirc_iff_inSize.1 (circuits n)⟩

end MonotoneMatching

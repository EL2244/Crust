import Shared.Quantum.Compressed.Outputs

/-! # Preimages and collisions of a random function

Finding a preimage takes about |Y|^(1/2) quantum queries, and finding a collision about |Y|^(1/3). -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {X Y : Type}

/-- Two entries have the same value. -/
def Database.HasCollision (D : Database X Y) : Prop := ∃ x x' y, x ≠ x' ∧ D x = some y ∧ D x' = some y

variable [Fintype X] [Fintype Y]

/-- A uniform value is unlikely to be among the values of a small database. -/
theorem Database.pr_mem_values_le [Nonempty Y] (D : Database X Y) :
    (unif Y).pr (fun y => ∃ x, D x = some y) ≤ D.size / Fintype.card Y := by
  rw [div_eq_mul_one_div]
  refine (Law.pr_mono _ fun y ⟨x, hx⟩ => ⟨x, by simp [hx], hx⟩).trans
    ((unif Y).pr_exists_mem_le_card_mul _ (E := fun x y => D x = some y) fun x hx => ?_)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hx).2
  exact (Law.pr_mono _ fun y hy => Option.some.inj (hy.symm.trans hv)).trans (pr_unif_eq v).le

variable [DecidableEq X]

theorem cellSensitivity_hasCollision_le [Nonempty Y] {D : Database X Y} (h : ¬D.HasCollision) (x : X) :
    cellSensitivity Database.HasCollision x D ≤ D.size / Fintype.card Y := by
  have new (c : Option Y) : Database.HasCollision (update D x c) → ∃ y, c = some y ∧ ∃ x', D x' = some y := by
    rintro ⟨a, b, y, ne, ha, hb⟩
    by_cases ax : a = x
    · subst ax; exact ⟨y, by simpa using ha, b, by rwa [update_of_ne ne.symm] at hb⟩
    rw [update_of_ne ax] at ha
    by_cases bx : b = x
    · subst bx; exact ⟨y, by simpa using hb, a, ha⟩
    · exact (h ⟨a, b, y, ne, ha, by rwa [update_of_ne bx] at hb⟩).elim
  rw [cellSensitivity_of_not fun hc => by simpa using new none hc]
  exact (Law.pr_mono _ fun y hy => by simpa using new _ hy).trans D.pr_mem_values_le

namespace QueryAlgorithm
variable [DecidableEq Y] [AddCommGroup Y]

/-- **Search.** If a uniform value makes any given point a solution with probability at most `p`, then `q` queries find a solution
with probability at most 2 (2q + 1)² p. -/
theorem prob_preimage_le (A : QueryAlgorithm (X × Y) X) (R : X → Y → Prop) {p : ℝ} (h : ∀ x, (unif Y).pr (R x) ≤ p) :
    (unif (X → Y)).ex (fun H => A.prob (standardOracle H) fun x => R x (H x)) ≤ 2 * (2 * A.queries + 1) ^ 2 * p := by
  obtain ⟨⟨x₀, -⟩, -⟩ := A.start_isState.nonempty
  have hp : 0 ≤ p := (Law.pr_nonneg _ _).trans (h x₀)
  have output := A.sqrt_prob_relation_le (fun x D => ∃ y, D x = some y ∧ R x y) (fun x => {x}) (k := 1) (p := p) (by simp)
    (fun o x hx D => by rw [mem_singleton.1 hx]; simpa [cellSensitivity] using h o)
    (fun o x hx D c => by rw [update_of_ne (Ne.symm (mt mem_singleton.2 hx))])
  have database := A.sqrt_memoryProb_compressed_le (P := fun D => ∃ x y, D x = some y ∧ R x y) (p := fun _ => p)
    (q := A.queries) (by simp [Database.empty]) fun t _ D _ hD x => by
      have new (c : Option Y) : (∃ a y, update D x c a = some y ∧ R a y) → ∃ y, c = some y ∧ R x y := by
        rintro ⟨a, y, ha, hR⟩
        by_cases ax : a = x
        · subst ax; exact ⟨y, by simpa using ha, hR⟩
        · exact (hD ⟨a, y, by rwa [update_of_ne ax] at ha, hR⟩).elim
      rw [cellSensitivity_of_not fun hc => by simpa using new none hc]
      exact (Law.pr_mono _ fun y hy => by simpa using new _ hy).trans (h x)
  have both := output.trans (add_le_add
    ((Real.sqrt_le_sqrt (A.databaseProb_le_memoryProb fun x D hx => ⟨x, hx⟩)).trans database) le_rfl)
  have root : √(8 * p) = 2 * √(2 * p) := by
    rw [show 8 * p = 2 ^ 2 * (2 * p) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  simp only [Function.comp_apply, Option.some.injEq, exists_eq_left', sum_const, card_range, nsmul_eq_mul, root,
    Nat.cast_one] at both
  refine (Real.sqrt_le_iff.1 both).2.trans_eq ?_
  linear_combination (2 * (A.queries : ℝ) + 1) ^ 2 * Real.sq_sqrt (show 0 ≤ 2 * p by positivity)

/-- After `q` queries the amplitude of a collision in the database is at most Σ √(8t/|Y|). -/
theorem sqrt_memoryProb_hasCollision_le {Out : Type} (A : QueryAlgorithm (X × Y) Out) (q : ℕ) :
    √(A.memoryProb (compressedOracle X Y) q Database.HasCollision) ≤ ∑ t ∈ range q, √(8 * (t / Fintype.card Y)) :=
  A.sqrt_memoryProb_compressed_le (by simp [Database.HasCollision, Database.empty]) fun _ _ _ size hD x =>
    (cellSensitivity_hasCollision_le hD x).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 size) (Nat.cast_nonneg _))

/-- **Collisions.** `q` queries find a collision of a random function with probability at most 8 (q + 1)³ / |Y|. -/
theorem prob_collision_le (A : QueryAlgorithm (X × Y) (X × X)) :
    (unif (X → Y)).ex (fun H => A.prob (standardOracle H) fun o => o.1 ≠ o.2 ∧ H o.1 = H o.2) ≤
      8 * (A.queries + 1) ^ 3 / Fintype.card Y := by
  have value (c : Option Y) : (unif Y).pr (fun y => c = some y) ≤ 1 / Fintype.card Y :=
    (Law.pr_mono _ fun y hy => by simp [hy]).trans (pr_unif_eq (c.getD 0)).le
  have output := A.sqrt_prob_relation_le (fun o D => ∃ y, o.1 ≠ o.2 ∧ D o.1 = some y ∧ D o.2 = some y)
    (fun o => {o.1, o.2}) (k := 2) (p := 1 / Fintype.card Y) (fun _ => card_le_two)
    (fun o x hx D => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [cellSensitivity_of_not (by simp)]
        exact (Law.pr_mono _ fun y ⟨v, ne, h₁, h₂⟩ => by
          rw [update_self] at h₁; rwa [update_of_ne ne.symm, ← h₁] at h₂).trans (value (D o.2))
      · rw [mem_singleton.1 hx, cellSensitivity_of_not (by simp)]
        exact (Law.pr_mono _ fun y ⟨v, ne, h₁, h₂⟩ => by
          rw [update_self] at h₂; rwa [update_of_ne ne, ← h₂] at h₁).trans (value (D o.1)))
    (fun o x hx D c => by
      rw [update_of_ne fun e => hx (by simp [e]), update_of_ne fun e => hx (by simp [e])])
  have database := (Real.sqrt_le_sqrt (A.databaseProb_le_memoryProb (P := Database.HasCollision)
    (R := fun o D => ∃ y, o.1 ≠ o.2 ∧ D o.1 = some y ∧ D o.2 = some y) fun o D h => ⟨o.1, o.2, h⟩)).trans
    (A.sqrt_memoryProb_hasCollision_le A.queries)
  -- Each of the q + 1 terms is at most `r`.
  obtain ⟨r, hr⟩ : ∃ r, r = √(8 * ((A.queries + 1) / Fintype.card Y)) := ⟨_, rfl⟩
  have term {t : ℝ} (ht : t ≤ A.queries + 1) : √(8 * (t / Fintype.card Y)) ≤ r := hr ▸ Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)) (by norm_num))
  have terms : ∑ t ∈ range A.queries, √(8 * (t / Fintype.card Y)) ≤ A.queries * r :=
    (sum_le_sum fun t ht => term (by exact_mod_cast (mem_range.1 ht).le.trans (Nat.le_succ _))).trans_eq (by simp)
  have last : ((2 : ℕ) : ℝ) * √(2 * (1 / Fintype.card Y)) ≤ r := by
    refine le_trans (le_of_eq ?_) (term (t := 1) (by simp))
    rw [show (8 : ℝ) * (1 / Fintype.card Y) = 2 ^ 2 * (2 * (1 / Fintype.card Y)) by ring,
      Real.sqrt_mul (x := 2 ^ 2) (by positivity), Real.sqrt_sq zero_le_two, Nat.cast_ofNat]
  have both := (Real.sqrt_le_iff.1 (output.trans (add_le_add (database.trans terms) last))).2
  refine (Law.ex_mono _ fun H => A.prob_mono _ fun o h => ⟨H o.1, h.1, rfl, congrArg some h.2.symm⟩).trans (both.trans_eq ?_)
  have square : r ^ 2 = 8 * ((A.queries + 1) / Fintype.card Y) := hr ▸ Real.sq_sqrt (by positivity)
  linear_combination ((A.queries : ℝ) + 1) ^ 2 * square

end QueryAlgorithm

end Shared.Quantum

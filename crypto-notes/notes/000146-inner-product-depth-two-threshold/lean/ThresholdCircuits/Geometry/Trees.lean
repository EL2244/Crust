import ThresholdCircuits.Geometry.Obstruction
import ThresholdCircuits.Geometry.TreePoincare

/-!
# The reductions that no tree forbids

If every obstruction is a tree metric, then by duality two wires can be uncrossed, and any load can be rerouted onto the
edges of a graph with a Poincaré inequality.
-/

namespace ThresholdCircuits.System

open Finset Filter Geometry

/-- Every obstruction is a tree metric. -/
def OnlyTrees (S : System) : Prop := ∀ (V : Type) (ρ : V → V → ℝ), S.IsObstruction ρ → FourPoint ρ

variable {S : System}

/-- In a tree, one of the two uncrossed pairings is at least as long as the crossed one. -/
theorem OnlyTrees.uncrosses (trees : S.OnlyTrees) : S.Uncrosses := by
  intro ε ε0
  obtain ⟨L, L0, hL⟩ : ∃ L, 0 < L ∧ L * (ε / 2) = 1 + ε / 4 :=
    ⟨(1 + ε / 4) / (ε / 2), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have cost : (S.game (Fin 4)).IsCost fun t => {β | ∃ (j j' : ℕ) (extra : Load (Fin 4)),
      j + j' + L * extra.card ≤ t ∧ β = j • {(0, 1), (2, 3)} + j' • {(0, 3), (1, 2)} + extra} := by
    refine ⟨⟨0, 0, 0, by simp⟩, fun s t le β ⟨j, j', x, h, eq⟩ => ⟨j, j', x, h.trans le, eq⟩, ?_,
      fun σ => ⟨_, S.of_mem ⟨0, 0, σ, le_rfl, by simp⟩⟩⟩
    rintro s t _ ⟨i, i', x, hs, rfl⟩ _ ⟨j, j', y, ht, rfl⟩
    refine ⟨i + j, i' + j', x + y, by rw [Multiset.card_add]; push_cast; linarith, ?_⟩
    rw [add_nsmul, add_nsmul, add_add_add_comm _ x, add_add_add_comm (i • _)]
  obtain ⟨r, r1, red⟩ := duality cost (σ := {(0, 2), (1, 3)}) (t := 1 + ε / 4) fun ρ h le => by
    have one := le 1 zero_le_one _ ⟨1, 0, 0, by simp, rfl⟩
    have other := le 1 zero_le_one _ ⟨0, 1, 0, by simp, rfl⟩
    simp at one other ⊢
    rcases trees _ ρ h 0 1 2 3 with four | four <;> linarith
  refine ⟨r, r1, S.trans red ?_⟩
  rintro _ ⟨j, j', x, le, rfl⟩
  -- The bits of the sides beyond `r` count as extra wires.
  refine S.pad ?_ ⟨min j r, min_le_right .., (j - r) • {(0, 1), (2, 3)} + (j' - (r - j)) • {(0, 3), (1, 2)} + x,
    ?_, rfl⟩
  · rw [← add_assoc, add_add_add_comm (min j r • _), ← add_nsmul, ← add_nsmul]
    exact add_le_add (add_le_add (nsmul_le_nsmul_left (Multiset.zero_le _) (by omega))
      (nsmul_le_nsmul_left (Multiset.zero_le _) (by omega))) le_rfl
  · have j0 := j.cast_nonneg (α := ℝ)
    have j0' := j'.cast_nonneg (α := ℝ)
    have few : (x.card : ℝ) ≤ r * (ε / 2) := le_of_mul_le_mul_left (by rw [mul_left_comm, hL]; linarith) L0
    have excess : ((j - r + (j' - (r - j)) : ℕ) : ℝ) ≤ r * (ε / 4) := by
      rcases le_total (j + j') r with h | h
      · rw [show j - r + (j' - (r - j)) = 0 by omega, Nat.cast_zero]
        positivity
      · rw [show j - r + (j' - (r - j)) = j + j' - r by omega, Nat.cast_sub h, Nat.cast_add]
        linarith [mul_nonneg L0.le x.card.cast_nonneg]
    simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_pair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      at excess ⊢
    linarith

variable {Γ Gen : Type} [Fintype Γ] [Fintype Gen] {step : Gen → Γ → Γ} {C₀ : ℕ}

/-- The loads on the edges with `ℓ₂`-norm at most `t`. -/
def edgeBall (step : Gen → Γ → Γ) (t : ℝ) : Set (Load Γ) :=
  {β | 0 ≤ t ∧ ∃ n : Gen × Γ → ℕ, ∑ e, (n e : ℝ) ^ 2 ≤ t ^ 2 ∧ β = ∑ e, n e • {(e.2, step e.1 e.2)}}

/-- A graph with a Poincaré inequality is connected, so every load can be moved onto its edges. -/
theorem isCost_edgeBall (S : System) (poincare : Poincare step C₀) : (S.game Γ).IsCost (edgeBall step) := by
  classical
  have zero : 0 ∈ edgeBall step 0 := ⟨le_rfl, fun _ => 0, by simp⟩
  have add : ∀ s t, ∀ σ ∈ edgeBall step s, ∀ τ ∈ edgeBall step t, σ + τ ∈ edgeBall step (s + t) := by
    rintro s t _ ⟨s0, m, hm, rfl⟩ _ ⟨t0, n, hn, rfl⟩
    refine ⟨add_nonneg s0 t0, fun e => m e + n e, ?_, by simp only [add_nsmul, sum_add_distrib]⟩
    have : ∑ e, (m e * n e : ℝ) ≤ s * t := le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans
      ((mul_le_mul hm hn (by positivity) (sq_nonneg s)).trans_eq (mul_pow ..).symm)) (mul_nonneg s0 t0)
    simp only [Nat.cast_add, add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
    linarith
  let Moves (σ : Load Γ) : Prop := ∃ t, S.Reduces σ (edgeBall step t)
  have both {σ τ} : Moves σ → Moves τ → Moves (σ + τ) := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨_, (S.game Γ).both hs ht (add s t)⟩
  have after {σ τ} (red : S.Reduces σ {τ}) : Moves τ → Moves σ := fun ⟨t, ht⟩ =>
    ⟨t, S.trans red (by rintro _ rfl; exact ht)⟩
  have empty : Moves 0 := ⟨0, S.of_mem zero⟩
  have edge (g : Gen) (a : Γ) : Moves {(a, step g a)} :=
    ⟨1, S.of_mem ⟨zero_le_one, fun e => if e = (g, a) then 1 else 0, by simp⟩⟩
  have wire (a b : Γ) : Moves {(a, b)} := by
    have closed (g : Gen) (c : Γ) : Moves {(c, b)} ↔ Moves {(step g c, b)} :=
      ⟨fun h => after (S.subdivide _ _ c) (both (edge g c) h),
        fun h => after (S.subdivide _ _ (step g c)) (both (after (S.flip _ _) (edge g c)) h)⟩
    have constant := poincare fun c => if Moves {(c, b)} then 1 else 0
    simp only [← closed, sub_self, zero_pow two_ne_zero, sum_const_zero, mul_zero] at constant
    by_contra no
    refine not_lt.2 constant (sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      ⟨a, mem_univ a, sum_pos' (fun _ _ => sq_nonneg _) ⟨b, mem_univ b, ?_⟩⟩)
    simp [no, after (S.loop b) empty]
  refine ⟨zero, fun s t le β ⟨s0, n, hn, eq⟩ => ⟨s0.trans le, n, hn.trans (pow_le_pow_left₀ s0 le 2), eq⟩, add,
    fun σ => ?_⟩
  exact Multiset.induction_on σ empty fun e _ => both (wire e.1 e.2)

/-- In a tree, the average distance is controlled by the lengths of the edges. Rerouting is the dual statement. -/
theorem OnlyTrees.reroutes (trees : S.OnlyTrees) : S.Reroutes := by
  refine ⟨576, fun Γ Gen _ _ step C₀ poincare y => ?_⟩
  obtain ⟨r, r1, red⟩ := duality (S.isCost_edgeBall poincare) (σ := ∑ a, ∑ b, y a b • {(a, b)})
    (t := √(576 * C₀ * Fintype.card Γ * ∑ a, ∑ b, (y a b : ℝ) ^ 2 + 1)) fun ρ h le => by
    -- Test `ρ` against an integer load that is proportional to it, up to a factor 2.
    have edges : ∑ e : Gen × Γ, ρ e.2 (step e.1 e.2) ^ 2 ≤ 4 := by
      have round {x : ℝ} (x0 : 0 ≤ x) : ∀ᶠ M : ℝ in atTop, ∃ n : ℕ, M * x ≤ n ∧ n ≤ 2 * M * x := by
        rcases x0.eq_or_lt with rfl | pos
        · exact .of_forall fun M => ⟨0, by simp⟩
        filter_upwards [eventually_ge_atTop (1 / x)] with M large
        rw [div_le_iff₀ pos] at large
        exact ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans large)]⟩
      obtain ⟨M, M0, hM⟩ := ((eventually_gt_atTop 0).and
        (eventually_all.2 fun e : Gen × Γ => round (h.metric.nonneg e.2 (step e.1 e.2)))).exists
      choose n lo hi using hM
      obtain ⟨R, R0, hR⟩ : ∃ R, 0 ≤ R ∧ R ^ 2 = ∑ e : Gen × Γ, ρ e.2 (step e.1 e.2) ^ 2 :=
        ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
      have upper := le (2 * M * R) (by positivity) _ ⟨by positivity, n, by
        rw [mul_pow, hR, mul_sum]
        exact sum_le_sum fun e _ => mul_pow (2 * M) _ 2 ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) (hi e) 2, rfl⟩
      simp only [len_sum, len_nsmul, len_singleton] at upper
      have lower : M * R ^ 2 ≤ ∑ e, n e * ρ e.2 (step e.1 e.2) := by
        rw [hR, mul_sum]
        exact sum_le_sum fun e _ => by linarith [mul_le_mul_of_nonneg_right (lo e) (h.metric.nonneg e.2 (step e.1 e.2))]
      have : R ^ 2 ≤ 2 * R := le_of_mul_le_mul_left (by linarith) M0
      linarith [sq_nonneg (R - 2)]
    have cauchy := sum_mul_sq_le_sq_mul_sq univ (fun p : Γ × Γ => (y p.1 p.2 : ℝ)) fun p => ρ p.1 p.2
    simp only [Fintype.sum_prod_type] at cauchy edges
    have pairs : ∑ a, ∑ b, ρ a b ^ 2 ≤ 144 * (C₀ * Fintype.card Γ * 4) :=
      ((trees _ ρ h).poincare h.metric poincare).trans (by gcongr)
    simp only [len_sum, len_nsmul, len_singleton]
    exact Real.lt_sqrt_of_sq_lt
      (by linarith [mul_le_mul_of_nonneg_left pairs (show 0 ≤ ∑ a, ∑ b, (y a b : ℝ) ^ 2 by positivity)])
  refine ⟨r, r1, S.mono red ?_⟩
  rintro _ ⟨-, n, hn, rfl⟩
  refine ⟨fun g a => n (g, a), Fintype.sum_prod_type _, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), Fintype.sum_prod_type] at hn
  exact_mod_cast hn

end ThresholdCircuits.System

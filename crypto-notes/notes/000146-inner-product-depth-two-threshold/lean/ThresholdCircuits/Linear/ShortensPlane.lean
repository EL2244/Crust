import ThresholdCircuits.Linear.Parallelogram
import ThresholdCircuits.Linear.Retract

/-!
# A counterexample shortens the plane

This completes the paper's first grid, the reduction with linear precision. A fine grid has the precision that we want,
but it has inner nodes. We remove the inner nodes of many grids together, and round what is left to one of finitely many
loads that do not depend on the precision.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared

variable {identity : CrossingIdentity} {σ : Load Plane} {P : Finset Plane}

/-- At precision `K`, and at the widths `M N`, the load `σ` is shortened by 1 on the points `P`. -/
def ShortensAt (σ : Load Plane) (P : Finset Plane) (K : ℕ) : Prop :=
  ∃ M > 0, ∃ c, ∀ᶠ N in atTop, ∃ (W : Type) (_ : Fintype W) (ends : W → _), loadOf ends = (M * N) • σ ∧
    Near (2 ^ (K * (M * N)))⁻¹ (wireTensor W) (quasi c N)
      (IsShort P (endLoc ends) (c * N) ((M * N : ℕ) * (len dist σ - 1)))

/-- Short grids can be moved onto their terminals, at the price of half their saving. -/
theorem Crossing.HasShortGrids.shortensAt {X : Crossing} {m K : ℕ} (grids : X.HasShortGrids m (K + 1))
    (removes : (linear identity).RemovesInnerNodes) (hP : P.Nonempty) (within : Within (X.lines m) P) :
    ShortensAt (X.lines m) P K := by
  obtain ⟨z, z0, S, h, grids⟩ := grids
  obtain ⟨A, A0, retracts⟩ := retract removes hP S
  obtain ⟨M, M0, retracts⟩ := retracts (h * A)
  obtain ⟨c₀, retracts⟩ := retracts (K * (M * z * A) + 1)
  obtain ⟨few, ⟨d, poly⟩, grids⟩ := grids M
  obtain ⟨c₁, -, first⟩ := exists_quasi (f := fun N => (A * N) ^ d + d) (by fun_prop) 0
  obtain ⟨c, hc, both⟩ := exists_quasi ((quasi_bounded c₁).mul (quasi_bounded c₀)) c₀
  have width : 0 < M * z * A := by positivity
  refine ⟨M * z * A, width, c, ?_⟩
  filter_upwards [retracts, eventually_gt_atTop 0,
    eventually_le_pow_self ((QuasiPolyBounded.const 1).add (quasi_bounded c₁))] with N retracts N0 large
  have load : loadOf (fun w : _ × Fin M => X.gridEnds z m (A * N) w.1) = (M * z * A * N) • X.lines m := by
    rw [loadOf_fst, X.loadOf_gridEnds z0, smul_smul, Fintype.card_fin]
    congr 1
    ring
  have precision : (K * (M * z * A) + 1) * N ≤ (K + 1) * (M * z * (A * N)) := by
    linarith only [Nat.le_mul_of_pos_left N width]
  have near := (grids (A * N) (by positivity)).mono (inv_two_pow_le precision) ((poly _).trans (first N)) fun _ => id
  refine ⟨_, inferInstance, _, load, (near.trans_of_few ?_ large).mono (by rw [mul_assoc K]) (both N) fun _ => id⟩
  rintro _ ⟨L, T, short, total, rfl⟩
  refine (retracts L T (load ▸ within.nsmul _).endLoc_mem fun i => (short i).mono (mul_assoc ..).ge le_rfl).mono le_rfl
    le_rfl fun _ h => h.mono (Nat.mul_le_mul_right N hc) ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at total ⊢
  linarith only [total, le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ M * (A * N)) (Nat.one_le_cast.2 z0)]

/-- On finitely many points, a network of length `O(N)` fits into `N` copies of one of finitely many loads, whatever its
size. The points are a positive distance apart, so apart from its loops it has only `O(N)` wires. -/
theorem exists_loads (P : Finset Plane) : ∃ loss : ℝ, ∀ L : ℝ, ∃ B : Finset (Load Plane),
    (∀ β ∈ B, len dist β ≤ L + loss) ∧ ∀ N > 0, ∀ {ι : Type} {loc : ι → Plane} {n G},
      IsShort P loc n ((N : ℕ) * L) G → ∃ β ∈ B, Drawing P loc (N • β) (7 * n + 2) G := by
  classical
  obtain ⟨loss, round⟩ := exists_rounding P (ρ := dist) fun _ _ => dist_nonneg
  obtain ⟨gap, apart, gap0⟩ :=
    ((eventually_all.2 fun e : P × P => eventually_ge_atTop (dist e.1.1 e.2.1)⁻¹).and (eventually_ge_atTop 0)).exists
  refine ⟨loss, fun L => ?_⟩
  obtain ⟨C, hC⟩ := exists_nat_ge (gap * L)
  obtain ⟨B, round⟩ := round C
  refine ⟨B.filter (len dist · ≤ L + loss), fun _ h => (mem_filter.1 h).2, ?_⟩
  rintro N N0 ι loc n G ⟨y, ⟨cost, net, height⟩, within, card, short⟩
  replace short := (len_mono (fun _ _ => dist_nonneg) (Multiset.filter_le (fun e => e.1 ≠ e.2) y)).trans short
  have few : (y.filter fun e => e.1 ≠ e.2).card ≤ N * C := by
    have := len_le_len (y := y.filter fun e => e.1 ≠ e.2) (ρ := fun _ _ => 1) (ρ' := fun u v => gap * dist u v)
      fun e he => let ⟨he, ne⟩ := Multiset.mem_filter.1 he
        (inv_le_iff_one_le_mul₀ (dist_pos.2 ne)).1 (apart (⟨_, (within e he).1⟩, ⟨_, (within e he).2⟩))
    rw [len_const, len_const_mul] at this
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    linarith only [this, mul_le_mul_of_nonneg_left short gap0, mul_le_mul_of_nonneg_left hC N.cast_nonneg]
  obtain ⟨β, hβ, fits, rounded⟩ := round N N0 _ (within.of_le (Multiset.filter_le ..)) few
  refine ⟨β, mem_filter.2 ⟨hβ, le_of_mul_le_mul_left (by linarith only [rounded, short]) (Nat.cast_pos.2 N0)⟩, _,
    (net.drop_loops within).mono subset_rfl fits le_rfl, ?_⟩
  simp only [Cost.add_height, Cost.bits]
  omega

/-- A load that is shortened at every precision gives a reduction. A multiple `A` of it absorbs the losses from rounding
the widths and the loads. -/
theorem shortensPlane_of_shortensAt (h : ∀ K, ShortensAt σ P K) : (linear identity).ShortensPlane := by
  obtain ⟨loss, loads⟩ := exists_loads P
  obtain ⟨A, hA⟩ := exists_nat_gt (max 0 (loss + 1))
  obtain ⟨A0, hA⟩ := max_lt_iff.1 hA
  obtain ⟨B, shorter, loads⟩ := loads (A * (len dist σ - 1) + 1)
  refine ⟨A • σ, P, B, fun β hβ => (shorter β hβ).trans_lt (by rw [len_nsmul]; linarith only [hA]), fun K => ?_⟩
  obtain ⟨M, M0, c₀, h⟩ := h K
  obtain ⟨N₀, h⟩ := eventually_atTop.1 h
  obtain ⟨c, hc, few⟩ :=
    exists_quasi (f := fun N => quasi c₀ (2 * (A * N))) (by unfold quasi; fun_prop) (14 * c₀ * A + 2)
  refine ⟨c, ?_⟩
  filter_upwards [eventually_gt_atTop (M * N₀ + M), eventually_ge_atTop ⌈M * len dist σ⌉₊] with N hN large
  have NA := Nat.le_mul_of_pos_left N (Nat.cast_pos.1 A0)
  have N0 : 0 < N := by omega
  obtain ⟨n, ge, le⟩ : ∃ n, A * N ≤ M * n ∧ M * n ≤ A * N + M :=
    ⟨_, (Nat.lt_mul_div_succ _ M0).le, Nat.add_le_add_right (Nat.mul_div_le ..) M⟩
  have hn : n ≤ 2 * (A * N) := (Nat.le_mul_of_pos_left n M0).trans (by omega)
  obtain ⟨W, _, ends, load, near⟩ := h n (Nat.le_of_mul_le_mul_left (by omega) M0)
  refine .of_wires ends (by rw [load, smul_smul, mul_comm]; exact nsmul_le_nsmul_left (Multiset.zero_le _) ge)
    (near.mono (inv_two_pow_le (Nat.mul_le_mul_left K (by omega))) ((quasi_mono le_rfl hn).trans (few N)) ?_)
  intro G short
  have length : (M * n : ℕ) * (len dist σ - 1) ≤ N * (A * (len dist σ - 1) + 1) := by
    rw [← Nat.cast_le (α := ℝ)] at ge le
    push_cast at ge le ⊢
    linarith only [ge, Nat.ceil_le.1 large, mul_le_mul_of_nonneg_right le (len_dist_nonneg σ)]
  obtain ⟨β, hβ, drawn⟩ := loads N N0 (short.mono le_rfl length)
  exact ⟨β, hβ, drawn.mono subset_rfl le_rfl
    (by linarith only [Nat.mul_le_mul_left c₀ hn, Nat.mul_le_mul_right N hc, N0])⟩

/-- **A counterexample to the theorem on crossings gives a reduction, with linear precision, that shortens a load in the
plane.** -/
theorem shortensPlane_of_counterexample (removes : (linear identity).RemovesInnerNodes)
    (counterexample : ¬CrossingTheorem) : (linear identity).ShortensPlane := by
  obtain ⟨X, cells⟩ := exists_hasShortCells counterexample
  obtain ⟨m, grids⟩ := cells.hasShortGrids
  obtain ⟨P, sub, terminals⟩ := exists_within {0} (X.lines m)
  exact shortensPlane_of_shortensAt fun K => (grids (K + 1)).shortensAt removes ⟨0, sub (by simp)⟩ terminals

end ThresholdCircuits

import CircularFlows.Planar.Grid

/-! # A fine grid gives a faithful picture of finitely many compact sets

Disjoint compact sets are a positive distance apart, so they stay disjoint when they are rounded to a fine grid. A
continuous path is rounded to a walk. -/

namespace CircularFlows
open CircularFlows Set Filter Topology

/-- The interval from `-C` to `C` can be divided into finitely many steps of length `ε`. -/
theorem exists_steps (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ (N : ℕ) (q : ℝ → Fin (N + 1)),
    (∀ x y, |x| ≤ C → |y| ≤ C → q x = q y → |x - y| < ε) ∧ ∀ x y, |x - y| < ε → (q x).val ≤ q y + 1 := by
  let n (x : ℝ) := ⌊(x + C) / ε⌋₊
  have mono {x y : ℝ} (h : x ≤ y) : n x ≤ n y := Nat.floor_le_floor (by gcongr)
  refine ⟨n C, fun x => ⟨min (n x) (n C), by omega⟩, fun x y hx hy eq => ?_, fun x y near => ?_⟩
  · have same : n x = n y := by simpa [mono (abs_le.1 hx).2, mono (abs_le.1 hy).2] using eq
    have close {x y : ℝ} (hy : |y| ≤ C) (same : n x = n y) : x - y < ε := by
      have upper : (x + C) / ε < n x + 1 := Nat.lt_floor_add_one _
      have lower : n y ≤ (y + C) / ε := Nat.floor_le (div_nonneg (by linarith [(abs_le.1 hy).1]) pos.le)
      rw [same, div_lt_iff₀ pos] at upper
      linarith [(le_div_iff₀ pos).1 lower]
    exact abs_sub_lt_iff.2 ⟨close hy same, close hx same.symm⟩
  · have : n x < n y + 2 := by
      have upper : (y + C) / ε < n y + 1 := Nat.lt_floor_add_one _
      refine (Nat.floor_lt' (by omega)).2 ((div_lt_iff₀ pos).2 ?_)
      push_cast
      linarith [(div_lt_iff₀ pos).1 upper, (abs_lt.1 near).2]
    simp only
    omega

/-- Among finitely many compact sets, two that come close enough to each other meet. -/
theorem exists_gap {ι : Type} [Finite ι] {K : ι → Set (ℝ × ℝ)} (compact : ∀ i, IsCompact (K i)) :
    ∃ ε > 0, ∀ i j, ∀ y ∈ K i, ∀ z ∈ K j, dist y z < ε → ∃ x ∈ K i, x ∈ K j := by
  have pair (i j) : ∀ᶠ ε in 𝓝 0, ∀ y ∈ K i, ∀ z ∈ K j, dist y z < ε → ∃ x ∈ K i, x ∈ K j := by
    by_cases apart : Disjoint (K i) (K j)
    · obtain ⟨r, pos, far⟩ := Metric.exists_pos_forall_lt_edist (compact i) (compact j).isClosed apart
      filter_upwards [eventually_lt_nhds (NNReal.coe_pos.2 pos)] with ε small y hy z hz near
      exact absurd (edist_lt_coe.2 (near.trans small)) (far y hy z hz).not_gt
    · exact .of_forall fun _ _ _ _ _ _ => not_disjoint_iff.1 apart
  exact (eventually_all.2 fun i => eventually_all.2 (pair i)).exists_gt

/-- A property that spreads over short distances spreads from one end of a continuous path to the other. -/
theorem spreads_along {γ : ℝ → ℝ × ℝ} {a b ε : ℝ} (le : a ≤ b) (continuous : ContinuousOn γ (Icc a b)) (pos : 0 < ε)
    {P : ℝ → Prop} (start : P a) (step : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) < ε → P s → P t) : P b := by
  refine isPreconnected_Icc.induction₂' (fun s t => P s → P t) (fun s hs => ?_) (fun _ _ _ _ _ _ f g => g ∘ f)
    (left_mem_Icc.2 le) (right_mem_Icc.2 le) start
  filter_upwards [Metric.tendsto_nhds.1 (continuous s hs) ε pos, self_mem_nhdsWithin] with t near ht
  exact ⟨step s hs t ht (by rwa [dist_comm]), step t ht s hs near⟩

/-- A walk can go on by at most one step along a row or a column. -/
theorem Multigraph.ReachableIn.along_line {W A : Type} {G : Multigraph W A} {S : Set W} {N : ℕ} {u : W} {i j : Fin (N + 1)}
    (line : Fin (N + 1) → W) (h : G.ReachableIn S u (line i)) (edge : Fin N → A)
    (ends : ∀ k, G.ends (edge k) = s(line k.castSucc, line k.succ)) (hij : i.val ≤ j + 1) (hji : j.val ≤ i + 1)
    (mem : line j ∈ S) : G.ReachableIn S u (line j) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain rfl | rfl | rfl : i = j ∨ j = i + 1 ∨ i = j + 1 := by simp only at hij hji; omega
  exacts [h, h.step _ (ends ⟨i, by omega⟩) mem, h.step _ ((ends ⟨j, by omega⟩).trans Sym2.eq_swap) mem]

/-- **Rounding to a fine grid** turns compact sets `K i` into sets `T i` of grid points, which meet only if the compact
sets do, and turns each path in `K i` into a walk in `T i`. -/
theorem exists_pixels {ι : Type} [Finite ι] {K : ι → Set (ℝ × ℝ)} (compact : ∀ i, IsCompact (K i)) :
    ∃ (N : ℕ) (pixel : ℝ × ℝ → Fin (N + 1) × Fin (N + 1)) (T : ι → Set (Fin (N + 1) × Fin (N + 1))),
      (∀ {i j w}, w ∈ T i → w ∈ T j → ∃ x ∈ K i, x ∈ K j) ∧
      ∀ i (γ : ℝ → ℝ × ℝ) a b, a ≤ b → ContinuousOn γ (Icc a b) → (∀ t ∈ Icc a b, γ t ∈ K i) →
        (grid N).ReachableIn (T i) (pixel (γ a)) (pixel (γ b)) := by
  obtain ⟨ε, pos, gap⟩ := exists_gap compact
  obtain ⟨C, bounded⟩ := (isCompact_iUnion compact).exists_bound_of_continuousOn continuous_id.continuousOn
  have box {i z} (h : z ∈ K i) : |z.1| ≤ C ∧ |z.2| ≤ C := max_le_iff.1 (bounded z (mem_iUnion.2 ⟨i, h⟩))
  have coordinates {y z : ℝ × ℝ} {r : ℝ} : dist y z < r ↔ |y.1 - z.1| < r ∧ |y.2 - z.2| < r := max_lt_iff
  have third : 0 < ε / 3 := by positivity
  obtain ⟨N, q, close, adjacent⟩ := exists_steps C third
  -- The grid has no diagonal edges, so for two nearby points of a set we also include the corner between them.
  refine ⟨N, fun z => (q z.1, q z.2), fun i => {w | ∃ y ∈ K i, ∃ z ∈ K i, dist y z < ε / 3 ∧ w = (q y.1, q z.2)}, ?_, ?_⟩
  · rintro i j _ ⟨y, hy, y', hy', near, rfl⟩ ⟨z, hz, z', hz', near', eq⟩
    have first := close _ _ (box hy).1 (box hz).1 (congrArg Prod.fst eq)
    have second := close _ _ (box hy').2 (box hz').2 (congrArg Prod.snd eq)
    refine gap i j y hy z hz (coordinates.2 ⟨by linarith, ?_⟩)
    linarith [(coordinates.1 near).2, (coordinates.1 near').2, abs_sub_le y.2 y'.2 z.2, abs_sub_le y'.2 z'.2 z.2,
      abs_sub_comm z.2 z'.2]
  · intro i γ a b le continuous inside
    have here {z} (h : z ∈ K i) : ∃ y ∈ K i, ∃ y' ∈ K i, dist y y' < ε / 3 ∧ (q z.1, q z.2) = (q y.1, q y'.2) :=
      ⟨z, h, z, h, by rwa [dist_self], rfl⟩
    refine spreads_along (P := fun t => (grid N).ReachableIn _ _ (q (γ t).1, q (γ t).2)) le continuous third
      (.refl (here (inside a ⟨le_rfl, le⟩))) fun s hs t ht near joined => ?_
    have near' : dist (γ t) (γ s) < ε / 3 := by rwa [dist_comm]
    have corner := joined.along_line (·, q (γ s).2) (fun k => .inl (k, q (γ s).2)) (fun _ => rfl)
      (adjacent _ _ (coordinates.1 near).1) (adjacent _ _ (coordinates.1 near').1)
      ⟨_, inside t ht, _, inside s hs, near', rfl⟩
    exact corner.along_line (q (γ t).1, ·) (fun k => .inr (q (γ t).1, k)) (fun _ => rfl)
      (adjacent _ _ (coordinates.1 near).2) (adjacent _ _ (coordinates.1 near').2) (here (inside t ht))

end CircularFlows

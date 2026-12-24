import ThresholdCircuits.Regions.Start
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# From routers to regions

We run the `J` stages, and read the guarantees off the invariant. The *cost* of a region is its size plus `2 ^ J` times
the length of its strings. The potential bounds it, so the slack bounds the total cost.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared

variable {𝒯 : Tower} {n N s m : ℕ} {Gen Ω I : Type}

theorem IsTemplate.mono {code : Code (Bits N)} {cells : Ω → I → ℕ} {T : Ω → Bits N → (Gen → Bits N) → ℤ} {s' m' : ℕ}
    (h : IsTemplate code cells s m T) (hs : s ≤ s') (hm : m ≤ m') : IsTemplate code cells s' m' T :=
  ⟨h.abs_le, h.cheap.mono hs hm⟩

/-- **The first `j` stages.** Their rounds do not depend on the tiling. -/
theorem Tower.Setting.exists_progress (P : 𝒯.Setting N) {j : ℕ} (hj : j ≤ P.J) :
    ∃ R, P.IsRounds j R ∧ ∀ {n top s m : ℕ} {Ω I : Type} {cells : Ω → I → ℕ} {T}, n + j = top →
      IsTemplate P.code cells s m T → P.size ≤ s → P.degree ≤ m → ∃ S : 𝒯.State n (𝒯.V top) N Ω,
        S.Progress P j R cells (fun y => 𝒯.tiling fun v => T (y v)) (P.c * s * P.growth ^ j) m := by
  induction j with
  | zero =>
    refine ⟨.free 0, ⟨Nat.zero_le _, by simp⟩, ?_⟩
    rintro n _ s m Ω I cells T rfl template hs hm
    rw [pow_zero, mul_one]
    exact ⟨_, progress_firstState P template hs hm⟩
  | succ j ih =>
    obtain ⟨R, rounds, ih⟩ := ih (by omega)
    refine ⟨P.nextRounds ⟨j, hj⟩ R, .next (j := ⟨j, hj⟩) rounds, ?_⟩
    intro n top s m Ω I cells T level template hs hm
    obtain ⟨S, progress⟩ := ih (n := n + 1) (top := top) (by omega) template hs hm
    have size : s ≤ P.c * s * P.growth ^ j :=
      (Nat.le_mul_of_pos_left s P.large.pos).trans (Nat.le_mul_of_pos_right _ (pow_pos P.growth_pos j))
    rw [pow_succ, ← mul_assoc]
    exact ⟨_, progress.next (j := ⟨j, hj⟩) rounds (hs.trans size) hm⟩

/-! ## The cost of a region -/

namespace Stats

variable [Fintype Gen] (d : Stats Gen) {c J : ℕ}

/-- The cost of a region after `J` stages. -/
def cost (c J : ℕ) : ℕ := c * d.size + ∑ k, 2 ^ J * (d.length k + 1)

theorem length_le_cost (k) : 2 ^ J * (d.length k + 1) ≤ d.cost c J :=
  le_add_left (single_le_sum (f := fun k => 2 ^ J * (d.length k + 1)) (fun _ _ => Nat.zero_le _) (mem_univ k))

/-- The potential bounds the cost, by the inequality of the arithmetic and geometric means. -/
theorem cost_le_potential {f a : ℕ} (hc : 0 < c) (ha : 4 ^ J ≤ a) :
    f * d.cost c J ≤ c * d.potential f a + Fintype.card (Gen × Bool) * f ^ 2 := by
  have mean := sum_le_sum (s := univ) fun k _ => two_mul_le_add_sq f (2 ^ J * (d.length k + 1))
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at mean
  have squares : ∑ k, (2 ^ J * (d.length k + 1)) ^ 2 = 4 ^ J * d.traffic := by
    simp only [mul_pow, ← mul_sum]
    rw [← pow_mul, pow_mul']
    rfl
  unfold potential cost
  linarith [Nat.mul_le_mul_right d.traffic ha, Nat.le_mul_of_pos_left (a * d.traffic) hc, Nat.zero_le (c * d.work),
    Nat.zero_le (f * ∑ k, 2 ^ J * (d.length k + 1))]

end Stats

namespace Tower

/-- The cost of a single region is at most exponential in `J`. -/
theorem Setting.cost_le (P : 𝒯.Setting N) {d : Stats 𝒯.Gen} (h : d.Small (P.bound P.J) P.unit) :
    d.cost (P.c ^ 3) P.J ≤ (P.c ^ 9) ^ (P.J + 1) := by
  have two : 2 ≤ P.c := le_trans (by norm_num) P.four_le
  have pos := P.bound_pos P.J
  have strings := sum_le_sum (s := univ) fun k _ => Nat.mul_le_mul (Nat.pow_le_pow_left two P.J)
    (show d.length k + 1 ≤ 2 * P.bound P.J by have := h.length_le k; omega)
  rw [sum_const, card_univ, smul_eq_mul] at strings
  calc _ ≤ P.c ^ 3 * P.bound P.J + P.c * (P.c ^ P.J * P.bound P.J) := by
        refine add_le_add (Nat.mul_le_mul_left _ h.size_le) (strings.trans ?_)
        linarith only [Nat.mul_le_mul_right (P.c ^ P.J * P.bound P.J) P.large.gen,
          Nat.zero_le (P.c * (P.c ^ P.J * P.bound P.J))]
    _ = P.c ^ (6 * P.J + 8) + P.c ^ (7 * P.J + 6) := by unfold bound; ring
    _ ≤ 2 * P.c ^ (9 * P.J + 8) := (add_le_add P.pow_le_pow P.pow_le_pow).trans_eq (two_mul _).symm
    _ ≤ P.c * P.c ^ (9 * P.J + 8) := Nat.mul_le_mul_right _ two
    _ = _ := by ring

/-- **A nonnegative slack bounds the total cost.** Here `f` is the number of vertices in a region. -/
theorem Setting.sum_cost_le (P : 𝒯.Setting N) {V : Type} [Fintype V] {R : Rounds} {d : V → Stats 𝒯.Gen}
    (slack : -(Fintype.card V : ℝ) ≤ ∑ v, P.slack P.J R (d v)) :
    ∑ v, ((d v).cost (P.c ^ 3) P.J : ℝ) ≤
      (P.c ^ 7 * (P.J + 1) * (Fintype.card V * Fintype.card 𝒯.Fiber ^ P.J) : ℕ) +
        (P.c ^ 3 : ℕ) * R.excess (∑ v, (d v).counters) := by
  have c0 := P.large.pos
  have f0 : 0 < Fintype.card 𝒯.Fiber ^ P.J := pow_pos (two_pos.trans_le 𝒯.two_le_card_fiber) _
  simp only [Setting.slack, Stats.sum_slack] at slack
  generalize Fintype.card 𝒯.Fiber ^ P.J = f at slack f0 ⊢
  replace slack := mul_le_mul_of_nonneg_left slack (P.c ^ 3).cast_nonneg
  have cost := sum_le_sum (s := univ) fun v _ => (d v).cost_le_potential (f := f) (J := P.J) (pow_pos c0 3)
    (Nat.le_mul_of_pos_left _ (show 0 < 4 * P.c by omega))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at cost
  have const : P.c ^ 6 * (P.J + 1) * f ^ 2 + P.c ^ 3 + Fintype.card (𝒯.Gen × Bool) * f ^ 2 ≤
      P.c ^ 7 * (P.J + 1) * f ^ 2 := by
    have cube : P.c ^ 3 ≤ P.c ^ 6 * (P.J + 1) := (P.pow_le_pow (b := 6)).trans (Nat.le_mul_of_pos_right _ P.J.succ_pos)
    have gen : Fintype.card (𝒯.Gen × Bool) ≤ P.c ^ 3 := by
      have := P.large.gen; have := Nat.le_self_pow three_ne_zero P.c; omega
    linarith only [Nat.mul_le_mul_right (f ^ 2) cube, Nat.mul_le_mul_right (f ^ 2) gen, pow_pos c0 3,
      Nat.le_mul_of_pos_right (P.c ^ 3) (pow_pos f0 2), P.large.dwarfs 6 ((P.J + 1) * f ^ 2)]
  replace const := Nat.mul_le_mul_left (Fintype.card V) const
  rw [← Nat.cast_le (α := ℝ)] at cost const
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 f0)
  push_cast at slack cost const ⊢
  linarith only [slack, cost, const]

/-- After the last stage, the invariant gives all that was promised. -/
theorem State.Progress.isDivision {P : 𝒯.Setting N} {S : 𝒯.State n (𝒯.V (n + P.J)) N Ω} {R : Rounds}
    {cells : Ω → I → ℕ} {T : Ω → Bits N → (𝒯.Gen → Bits N) → ℤ} {D s' : ℕ}
    (h : S.Progress P P.J R cells (fun y => 𝒯.tiling fun v => T (y v)) s m) (hD : P.c ^ 9 ≤ D) (hs : s ≤ s') :
    S.IsDivision (fun d => (S.stats d).cost (P.c ^ 3) P.J) T P.code cells (R.scale (P.c ^ 3 : ℕ) (Nat.cast_nonneg _)) D
      s' m (labelBound P.c N P.few) := by
  have exponential : (P.c ^ 9) ^ (P.J + 1) ≤ 2 ^ (D * (P.J + 1)) :=
    (Nat.pow_le_pow_left (hD.trans D.lt_two_pow_self.le) _).trans_eq (pow_mul ..).symm
  have bound : P.bound P.J ≤ 2 ^ (D * (P.J + 1)) := le_trans (by rw [← pow_mul]; exact P.pow_le_pow) exponential
  have small := h.small
  refine {
    expands y := by simp only [S.counters_eq]; exact h.expands y
    cheap b d := ((h.layer b).cheap d).mono hs (le_of_eq_of_le (by ring) (Nat.mul_le_mul_left m le_self_add))
    short b d ω p x nonzero k := ?_
    total b d valid := (P.sum_cost_le (h.slack b d valid)).trans (add_le_add ?_ (by simp [S.counters_eq]))
    cards := ?_
    checks := small.checks.trans (Nat.mul_le_mul ((Nat.le_self_pow (by norm_num) _).trans hD) P.J.le_succ)
    labels := small.labels
    bounds d := ⟨(P.cost_le (small.stats d)).trans exponential, ?_, fun k => ?_⟩ }
  · have short := (h.layer b).short (ω, p) d x nonzero k
    exact ⟨le_trans (by gcongr) ((S.stats d).length_le_cost k),
      short.trans (small.bound_eq ▸ (small.stats d).length_le k)⟩
  · rw [𝒯.card_vertex_add]
    exact_mod_cast Nat.mul_le_mul_right _
      (Nat.mul_le_mul ((P.pow_le_pow (a := 7)).trans hD) (Nat.le_self_pow two_ne_zero (P.J + 1)))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨small.branch.trans bound, small.child.trans bound, small.place.trans bound, small.bound_eq.trans_le bound⟩
  · exact S.counters_eq d ▸ (small.stats d).counters.mono ((P.counters_le le_rfl).trans P.le_labelBound)
  · exact (small.check_le d k).trans (Nat.cast_le.2 ((P.range_le le_rfl).trans P.le_labelBound))

/-! ## Choosing the parameters -/

/-- The clusters have routers at every price `1 / (K N)`, as soon as `N` exceeds a polynomial in `K`. -/
structure HasRouters (𝒯 : Tower) (C₀ : ℕ) (code : ∀ N, Code (Bits N)) (size degree count : ℕ → ℕ) : Prop where
  letter : ∀ N, (code N).CostsAtMost (size N) (degree N)
  count_pos : ∀ N, 0 < count N
  count_le : ∀ᶠ N in atTop, count N ≤ 2 ^ N
  routers : ∃ (C : ℕ) (few width : ℕ → ℕ), QuasiPolyBounded few ∧ PolyBounded width ∧ ∀ K B, B < K → ∀ N ≥ width K,
    Nonempty (𝒯.Routers (code N) C₀ C K B (size N) (degree N) (count N) (few N))

theorem eventually_le_two_pow_self {q : ℕ → ℕ} (hq : QuasiPolyBounded q) : ∀ᶠ N in atTop, q N ≤ 2 ^ N := by growth

/-- A polynomial in an exponential is an exponential. -/
theorem eventually_le_two_pow {w : ℕ → ℕ} (hw : PolyBounded w) {b : ℕ} (hb : 2 ≤ b) :
    ∀ᶠ D in atTop, ∀ J, w (b ^ (J + 1)) ≤ 2 ^ (D * (J + 1)) := by
  obtain ⟨k, h⟩ := hw.exists_le_pow
  filter_upwards [eventually_ge_atTop (b ^ k)] with D hD J
  calc _ ≤ (b ^ (J + 1)) ^ k := h _ (hb.trans (Nat.le_self_pow J.succ_ne_zero b))
    _ = (b ^ k) ^ (J + 1) := pow_right_comm ..
    _ ≤ (2 ^ D) ^ (J + 1) := Nat.pow_le_pow_left (hD.trans D.lt_two_pow_self.le) _
    _ = _ := (pow_mul ..).symm

/-- The precision `K` of the stage `j` exceeds the length of its bundles, and is at most exponential in `J`. -/
theorem precision_bounds {c j J : ℕ} (hc : 4 ≤ c) (hj : j < J) :
    c * c ^ (5 * j + J + 5) < c ^ 3 * c ^ (5 * j + J + 5) * 4 ^ j ∧
      c ^ 3 * c ^ (5 * j + J + 5) * 4 ^ j ≤ (c ^ 9) ^ (J + 1) := by
  constructor
  · refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [← pow_succ', ← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc j)).trans ?_
    rw [← pow_add, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **A tower with routers and with enough colours has regions.** There are at most `log N` stages, so the sizes of the
formulas grow by a quasi-polynomial factor, apart from the numbers of outcomes. -/
theorem HasRouters.hasRegions {C₀ : ℕ} {code : ∀ N, Code (Bits N)} {size degree count : ℕ → ℕ}
    (h : 𝒯.HasRouters C₀ code size degree count) (colours : 2 ^ 18 * C₀ < Fintype.card 𝒯.Colour) :
    ∃ q, QuasiPolyBounded q ∧ 𝒯.HasRegions code (fun N => size N * (count N ^ Nat.log 2 N * q N)) degree := by
  obtain ⟨C, few, width, hfew, hwidth, routers⟩ := h.routers
  obtain ⟨w, hw, mono, width_le⟩ := hwidth.exists_monotone
  obtain ⟨c, large⟩ := 𝒯.exists_isLarge C
  have four : 4 ≤ c := le_trans (by norm_num) large.absolute
  obtain ⟨L, hL, eL⟩ : ∃ L, QuasiPolyBounded L ∧ ∀ N, labelBound c N (few N) = L N :=
    ⟨fun N => labelBound c N (few N), by unfold labelBound; fun_prop, fun _ => rfl⟩
  obtain ⟨N₀, fits⟩ := eventually_atTop.1 (h.count_le.and (eventually_le_two_pow_self hL))
  have ninth : c ≤ c ^ 9 := Nat.le_self_pow (by norm_num) c
  obtain ⟨D, wide, hD⟩ := ((eventually_le_two_pow (w := fun K => w K + K + (N₀ + 1)) (by fun_prop) (b := c ^ 9)
    (by omega)).and (eventually_ge_atTop (c ^ 9))).exists
  refine ⟨fun N => c * (L N ^ c * N ^ (c + 6) + 1) ^ Nat.log 2 N, by fun_prop, D, L, hL, fun J N hN => ?_⟩
  replace wide : w ((c ^ 9) ^ (J + 1)) + (c ^ 9) ^ (J + 1) + (N₀ + 1) ≤ N := (wide J).trans hN
  have bound : c ^ (6 * J + 5) ≤ (c ^ 9) ^ (J + 1) := pow_mul c .. ▸ Nat.pow_le_pow_right large.pos (by omega)
  let P : 𝒯.Setting N :=
    { code := code N, J, C₀, C, c, size := size N, degree := degree N, count := count N, few := few N, colours, large
      letter := h.letter N
      wide := by omega
      labels_le := eL N ▸ (fits N (by omega)).2
      count_le := (fits N (by omega)).1
      count_pos := h.count_pos N
      routers j := (routers _ _ (precision_bounds four j.2).1 N
        ((width_le _).trans ((mono (precision_bounds four j.2).2).trans (by omega)))).some }
  obtain ⟨R, rounds, stages⟩ := P.exists_progress le_rfl
  have hC : C ≤ D := by have := large.router; omega
  refine ⟨R.scale (c ^ 3 : ℕ) (Nat.cast_nonneg _), rounds.count_le.trans (Nat.mul_le_mul_right J hC),
    (Rounds.scale_total ..).trans_le (rounds.cheap le_rfl), fun n s m Ω I cells T template => ?_⟩
  obtain ⟨S, progress⟩ := stages (n := n) (s := s * size N) (m := m + degree N) rfl
    (template.mono (Nat.le_mul_of_pos_right s (h.letter N).size_pos) le_self_add)
    (Nat.le_mul_of_pos_left _ template.cheap.one_le.1) le_add_self
  refine ⟨S.toRegions, _, eL N ▸ progress.isDivision hD ?_⟩
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right P.growth_pos P.stages_le_log)).trans_eq ?_
  simp only [Setting.growth, P, eL, mul_pow]
  ring

end Tower

end ThresholdCircuits

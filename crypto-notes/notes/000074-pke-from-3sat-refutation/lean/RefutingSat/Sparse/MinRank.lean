import RefutingSat.Sparse.Parameters
import RefutingSat.Statements.PartTwo
import PlainMinRank.Generator

/-! # MinRank is hard if refutation and the hint problem are (Theorem 11.2(c)) -/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography Filter PlainMinRank

variable {x y β γ : ℝ}

/-- A point of the region is one of the shapes that the reduction covers, with a single noisy codeword. -/
theorem minRankAt_of_allShapes (region : InRegion x y) : ∀ᶠ t in atTop, ∀ S ε,
    Circuits.classical.AllShapesAreHard ⌈x⌉₊ (min y (x + 2 * y - 2)) t S ε → minRankAt x y t ≈[S, ε] unif _ := by
  obtain ⟨x_pos, y_pos, y_lt, -⟩ := region
  have low : ∀ᶠ t : ℕ in atTop, 2 * ⌈(t : ℝ) ^ y⌉₊ ≤ t := by growth
  filter_upwards [low, eventually_ge_atTop 1] with t (low : 2 * power t y ≤ t) pos S ε hard
  have one : (1 : ℝ) ≤ t := Nat.one_le_cast.2 pos
  have side : t ≤ t ^ ⌈x⌉₊ := Nat.le_self_pow (Nat.ceil_pos.2 x_pos).ne' t
  have rank_pos : (0 : ℝ) < power t y := (Real.rpow_pos_of_pos (by linarith) y).trans_le (Nat.le_ceil _)
  have enough : (t : ℝ) ^ min y (x + 2 * y - 2) * t * max ((1 : ℕ) : ℝ) (t / power t y) ≤ power t x * power t y := by
    rw [max_eq_right (by rw [Nat.cast_one, one_le_div rank_pos]; exact Nat.cast_le.2 (by omega)), ← mul_div_assoc,
      div_le_iff₀ rank_pos]
    calc _ = (t : ℝ) ^ (min y (x + 2 * y - 2) + 1 + 1) := by
          simp only [Real.rpow_add (one_pos.trans_le one), Real.rpow_one]
      _ ≤ (t : ℝ) ^ (x + y + y) := Real.rpow_le_rpow_of_exponent_le one (by linarith [min_le_right y (x + 2 * y - 2)])
      _ ≤ _ := by simp only [Real.rpow_add (one_pos.trans_le one)]; gcongr <;> exact Nat.le_ceil _
  have support : supportLearning t t (power t x) (power t y) 1 ≈[S, ε] unif _ := hard.support _ _ _ _ _ side side
    (Nat.ceil_le.2 (by push_cast; rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil x)))
    (pos.trans side) ((Real.rpow_le_rpow_of_exponent_le one (min_le_left ..)).trans (Nat.le_ceil _)) low enough
  have single := support.map_proj (IsProj.id.fst.prodMk ((IsProj.apply 0).comp IsProj.id.snd))
  have first (α : Type) [Finite α] [Nonempty α] : (law fun f : Fin 1 → α => f 0) = unif α := law_apply 0
  rw [unif_map, law_comp_snd (fun _ => first _) fun p => p, law_id] at single
  refine (congrArg (· ≈[S, ε] unif _) ?_).mp single
  rw [minRankAt, minRank, ← first (Str (power t x)), ← first (Mat (power t y) t)]
  rfl

/-- Every large number lies between two consecutive powers of a large number. -/
theorem eventually_root {P : ℕ → Prop} (h : ∀ᶠ w in atTop, P w) {q : ℕ} (pos : q ≠ 0) :
    ∀ᶠ N in atTop, ∃ w, P w ∧ w ^ q ≤ N ∧ N < w ^ (q + 1) := by
  obtain ⟨w₀, large⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (2 ^ q)))
  filter_upwards [eventually_ge_atTop (w₀ ^ q)] with N hN
  obtain ⟨holds, big⟩ := large _ ((Nat.le_nthRoot_iff pos).2 hN)
  refine ⟨_, holds, Nat.pow_nthRoot_le (.inl pos), (Nat.lt_pow_nthRoot_add_one pos N).trans_le ?_⟩
  calc _ ≤ (q.nthRoot N * 2) ^ q := Nat.pow_le_pow_left (by have := Nat.two_pow_pos q; omega) q
    _ ≤ _ := by rw [mul_pow, pow_succ]; exact Nat.mul_le_mul_left _ big

/-- **Theorem 11.2(c).** Our three objects go into the reduction of *Encryption from plain MinRank* (Theorem 11.5). -/
theorem QuasiHard.minRank (refutation : QuasiHard) (hints : HintsAreHardAtExponent γ) (one_lt : 1 < β) (lt : β < γ) :
    MinRankIsHard (AtExponent β) := by
  intro x y region
  obtain ⟨c, two, objects⟩ := refutation.exists_objects
  obtain ⟨B, C₀, B_pos, reduction⟩ := generator_replaces_planted_systems .classical c ⌈x⌉₊ (min y (x + 2 * y - 2)) two
    (lt_min region.2.1 (by linarith [region.2.2.2]))
  -- With `u = w ^ p` and `log t ≤ w ^ (p + 59)`, the level `u ^ γ` of the hint problem exceeds `(log t) ^ β`.
  obtain ⟨p, large, slack⟩ := (by growth : ∀ᶠ p : ℕ in atTop, 100 ≤ p ∧ (58 + p + 1) * β < p * γ).exists
  obtain ⟨C, above⟩ := exists_nat_gt (p * γ)
  have p_le : p ≤ C := by exact_mod_cast (by nlinarith [p.cast_nonneg (α := ℝ)] : (p : ℝ) ≤ C)
  have numbers (a b : ℝ) (pos : 0 < a) (lt : a < b) (lt' : b < C) : ∀ᶠ w : ℕ in atTop, B ≤ w ∧
      B * ((31 * w) ^ 48 * (w + 2) ^ 4 * w ^ 5) ≤ w ^ 58 ∧ (C₀ + 1) * (w : ℝ) ^ a + 4 ≤ (w : ℝ) ^ b ∧
      ⌊(w : ℝ) ^ b⌋₊ ≤ w ^ C ∧ w ^ C ≤ 2 ^ w := by growth
  have powers : Tendsto (fun w : ℕ => w ^ p) atTop atTop := tendsto_pow_atTop (by omega)
  have logs : Tendsto (fun t : ℕ => Nat.log 2 t) atTop atTop := by growth
  filter_upwards [reduction, minRankAt_of_allShapes region, eventually_ge_atTop 1, logs.eventually <|
    eventually_root ((objects C).and ((powers.eventually hints).and (numbers _ _ (by positivity) slack above)))
      (q := 58 + p) (by omega)]
    with t reduction shapes t_pos ⟨w, ⟨objects, hints, B_le, room, gap, top, small⟩, N_ge, N_lt⟩
  have t_lt := Nat.lt_pow_succ_log_self one_lt_two t
  have log_lt := Real.logb_lt_natLog_two_add_one t
  have log_nonneg : 0 ≤ Real.logb 2 t := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 t_pos)
  generalize Nat.log 2 t = N at *
  -- The objects need the level that we aim at, plus what the reduction loses.
  have level : (N + 1) * C₀ + ⌊Real.logb 2 t ^ β⌋₊ + 4 ≤ ⌊(w : ℝ) ^ (p * γ)⌋₊ := by
    have N_le : (N + 1 : ℝ) ≤ (w : ℝ) ^ (58 + p + 1 : ℝ) := by exact_mod_cast N_lt
    have aim := (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow log_nonneg (log_lt.le.trans N_le) (by linarith : 0 ≤ β))
    have loss := N_le.trans (Real.self_le_rpow_of_one_le (by linarith [N.cast_nonneg (α := ℝ)]) one_lt.le)
    rw [← Real.rpow_mul w.cast_nonneg] at aim loss
    exact Nat.le_floor (by push_cast; nlinarith [C₀.cast_nonneg (α := ℝ)])
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul w.cast_nonneg] at hints
  generalize ⌊Real.logb 2 t ^ β⌋₊ = E at *
  have more {a b : ℕ} (h : a ≤ b) : w ^ a ≤ w ^ b := Nat.pow_le_pow_right (by omega) h
  obtain ⟨dmin, pads, generator⟩ := objects (w ^ p) N ((N + 1) * C₀ + E) (t ^ C₀ * 2 ^ E) (more large)
    (N_lt.le.trans_eq (by ring)) (more p_le) (by omega) (by rw [pow_add, pow_mul]; gcongr) (hints.mono level)
  refine (shapes _ _ (reduction (2 ^ E) _ (31 * w) dmin _ (w + 2) _ (Nat.two_pow_pos E) (inv_two_pow_le ?_) (by omega)
    (by omega) (le_trans ?_ N_ge) pads generator)).mono le_rfl ?_
  · refine le_trans (by omega) (small.trans (Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le B_pos).2 ?_)))
    exact (Nat.mul_le_mul_left w B_le).trans ((sq w).ge.trans ((more (by omega)).trans N_ge))
  · rw [pow_add w 58, ← mul_assoc _ (w ^ 5), ← mul_assoc]
    exact Nat.mul_le_mul_right _ room
  · push_cast
    exact mul_inv_two_pow_le ((N + 1) * C₀) (by rw [pow_mul]; exact_mod_cast Nat.pow_le_pow_left t_lt.le C₀) (by omega)

end RefutingSat.Sparse

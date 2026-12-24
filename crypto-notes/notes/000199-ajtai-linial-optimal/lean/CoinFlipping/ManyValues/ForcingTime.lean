import CoinFlipping.Fibers

/-!
# Players who join the coalition at random times

Each player `i` has a message `(y i).1` and a time `(y i).2` at which it joins the coalition. The forcing time `T` of a
value is the first time at which the coalition can force it, and `g = ρ ^ T` is a smoothed indicator of the event that
this happens early. This file also has Step 3 of the proof of Theorem 10.1: the gains `h i` from letting one player join
at once have a small sum.

The paper's times are exponential. Ours are the integers up to a horizon `L`, each of small probability, so that all
distributions are finite. This costs an error term in Step 3, which vanishes as `L` grows.
-/

noncomputable section

namespace CoinFlipping.Joining

open Finset Function

variable {n : ℕ} {α V : Type}

/-- The players who have joined by time `t`. -/
def joined (t : ℕ) (y : Fin n → α × ℕ) : Finset (Fin n) := {i | (y i).2 ≤ t}

/-- `y` with the times of the players in `S` changed to `t`. -/
def joinAt (t : ℕ) (S : Finset (Fin n)) (y : Fin n → α × ℕ) (i : Fin n) : α × ℕ := if i ∈ S then ((y i).1, t) else y i

/-- `T`: the first time at which the coalition can force `b`, or `L` if that is earlier. -/
def forcingTime (L : ℕ) (f : (Fin n → α) → V) (b : V) (y : Fin n → α × ℕ) : ℕ :=
  sInf {t | L ≤ t ∨ CanForce (joined t y) f b fun i => (y i).1}

/-- `g`: how early the coalition can force `b`, on a scale from 0 to 1. -/
def earliness (ρ : ℝ) (L : ℕ) (f : (Fin n → α) → V) (b : V) (y : Fin n → α × ℕ) : ℝ := ρ ^ forcingTime L f b y

/-- The gain in earliness if the players in `S` join at once. For `S = {i}` this is the paper's `hᵢ`. -/
def gain (ρ : ℝ) (L : ℕ) (f : (Fin n → α) → V) (b : V) (S : Finset (Fin n)) (y : Fin n → α × ℕ) : ℝ :=
  earliness ρ L f b (joinAt 0 S y) - earliness ρ L f b y

variable {L t t' : ℕ} {ρ δ : ℝ} {f : (Fin n → α) → V} {b : V} {y y' : Fin n → α × ℕ}
  {S S' : Finset (Fin n)} {i j : Fin n}

/-! ## The forcing time -/

theorem forcingTime_le_iff : forcingTime L f b y ≤ t ↔ L ≤ t ∨ CanForce (joined t y) f b fun i => (y i).1 := by
  refine ⟨fun le => ?_, fun h => Nat.sInf_le h⟩
  refine (Nat.sInf_mem (s := {t | L ≤ t ∨ CanForce (joined t y) f b fun i => (y i).1}) ⟨L, .inl le_rfl⟩).imp
    (·.trans le) (·.mono fun i hi => ?_)
  exact mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.trans le⟩

theorem forcingTime_le_horizon : forcingTime L f b y ≤ L := forcingTime_le_iff.2 (.inl le_rfl)

/-- Only the players who have not yet joined stand in the coalition's way. -/
theorem forcingTime_le_of_le (h : forcingTime L f b y ≤ t) (le : t ≤ t')
    (honest : t' < L → ∀ i, t' < (y' i).2 → t < (y i).2 ∧ (y i).1 = (y' i).1) : forcingTime L f b y' ≤ t' := by
  refine forcingTime_le_iff.2 ((le_or_gt L t').imp_right fun lt => ?_)
  obtain ⟨z, hz, hb⟩ := (forcingTime_le_iff.1 h).resolve_left (by omega)
  refine ⟨z, fun i hi => ?_, hb⟩
  obtain ⟨late, same⟩ := honest lt i (by simpa [joined] using hi)
  exact (hz i (by simpa [joined] using late)).trans same

theorem forcingTime_joinAt_anti (h : S ⊆ S') : forcingTime L f b (joinAt 0 S' y) ≤ forcingTime L f b (joinAt 0 S y) :=
  forcingTime_le_of_le le_rfl le_rfl fun _ i => by have := @h i; grind [joinAt]

/-- Once the players in `S` join at time 0, their messages and their former times do not matter. -/
theorem forcingTime_joinAt_congr (h : ∀ i ∉ S, y i = y' i) :
    forcingTime L f b (joinAt 0 S y) = forcingTime L f b (joinAt 0 S y') := by
  apply le_antisymm <;> exact forcingTime_le_of_le le_rfl le_rfl fun _ i => by have := h i; grind [joinAt]

/-! ## Gains -/

theorem gain_mono (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (h : S ⊆ S') : gain ρ L f b S y ≤ gain ρ L f b S' y :=
  sub_le_sub_right (pow_le_pow_of_le_one ρ0 ρ1 (forcingTime_joinAt_anti h)) _

theorem gain_nonneg (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) : 0 ≤ gain ρ L f b S y := by
  refine le_trans ?_ (gain_mono ρ0 ρ1 (empty_subset S))
  rw [gain, show joinAt 0 ∅ y = y from funext fun i => ite_eq_right (notMem_empty i), sub_self]

theorem gain_le_one (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) : gain ρ L f b S y ≤ 1 :=
  (sub_le_self _ (pow_nonneg ρ0 _)).trans (pow_le_one₀ ρ0 ρ1)

theorem earliness_sq : earliness ρ L f b y ^ 2 = earliness (ρ ^ 2) L f b y := pow_right_comm _ _ _

theorem gain_sq_le (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) : gain ρ L f b S y ^ 2 ≤ gain (ρ ^ 2) L f b S y := by
  have : 0 ≤ gain ρ L f b S y * earliness ρ L f b y := mul_nonneg (gain_nonneg ρ0 ρ1) (pow_nonneg ρ0 _)
  simp only [gain, ← earliness_sq] at this ⊢
  linarith

/-! ## Step 3: the sum of the gains

The gain of a player is proportional to the chance that its joining is what decides the matter, and this happens to at
most one player. -/

/-- The coalition was already waiting for player `i` before it joined, and would still be waiting if it had not. -/
def Decisive (L : ℕ) (f : (Fin n → α) → V) (b : V) (i : Fin n) (y : Fin n → α × ℕ) : Prop :=
  forcingTime L f b (joinAt 0 {i} y) < (y i).2 ∧ (y i).2 < forcingTime L f b (joinAt L {i} y)

theorem Decisive.forcingTime_eq (h : Decisive L f b i y) : forcingTime L f b y = (y i).2 := by
  refine le_antisymm (forcingTime_le_of_le h.1.le le_rfl fun _ k => by grind [joinAt]) (not_lt.1 fun lt => ?_)
  exact not_le.2 (lt.trans h.2) (forcingTime_le_of_le le_rfl le_rfl fun _ k => by grind [joinAt])

theorem Decisive.unique (hi : Decisive L f b i y) (hj : Decisive L f b j y) : i = j := by
  have tie := hi.forcingTime_eq.symm.trans hj.forcingTime_eq
  have before := hj.1
  by_contra ne
  exact not_le.2 hi.2 (forcingTime_le_of_le (y := joinAt 0 {j} y) le_rfl (tie ▸ before.le) fun _ k => by grind [joinAt])

open Classical in
/-- If each time before `L` has probability at least `δ`, then a player with a large gain is often decisive. -/
theorem gain_le_decisive (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (δ0 : 0 ≤ δ) {τ : Law ℕ} (hτ : ∀ t < L, δ ≤ τ.mass t) :
    δ * gain ρ L f b {i} y ≤ (1 - ρ) * (δ + τ.ex fun t =>
      if Decisive L f b i (joinAt t {i} y) then earliness ρ L f b (joinAt t {i} y) else 0) := by
  -- Player `i` is decisive if it joins strictly between the times `A` and `C`.
  set A := forcingTime L f b (joinAt 0 {i} y) with hA
  set C := forcingTime L f b (joinAt L {i} y) with hC
  have late : forcingTime L f b y ≤ C := forcingTime_le_of_le hC.ge le_rfl fun _ k => by grind [joinAt]
  have gap : gain ρ L f b {i} y ≤ (1 - ρ) * (1 + ∑ t ∈ Ico (A + 1) C, ρ ^ t) := by
    have series : ρ ^ (A + 1) - ρ ^ C ≤ (∑ t ∈ Ico (A + 1) C, ρ ^ t) * (1 - ρ) := by
      rcases le_total (A + 1) C with h | h
      · exact (geom_sum_Ico_mul_neg ρ h).ge
      · simpa [Ico_eq_empty_of_le h] using pow_le_pow_of_le_one ρ0 ρ1 h
    rw [gain, earliness, earliness, ← hA]
    rw [pow_succ] at series
    linarith [pow_le_pow_of_le_one ρ0 ρ1 late, mul_le_of_le_one_left (sub_nonneg.2 ρ1) (pow_le_one₀ (n := A) ρ0 ρ1)]
  have often : δ * ∑ t ∈ Ico (A + 1) C, ρ ^ t ≤ τ.ex fun t =>
      if Decisive L f b i (joinAt t {i} y) then earliness ρ L f b (joinAt t {i} y) else 0 := by
    rw [τ.ex_eq_sum_of_subset (subset_union_left (s₂ := Ico (A + 1) C)), mul_sum]
    refine (sum_le_sum fun t ht => ?_).trans <| sum_le_sum_of_subset_of_nonneg subset_union_right fun t _ _ =>
      mul_nonneg (τ.mass_nonneg t) (ite_nonneg (pow_nonneg ρ0 _) le_rfl)
    have time : (joinAt t {i} y i).2 = t := by simp [joinAt]
    have twice (t' : ℕ) : joinAt t' {i} (joinAt t {i} y) = joinAt t' {i} y := funext fun k => by grind [joinAt]
    have decisive : Decisive L f b i (joinAt t {i} y) := by
      rw [Decisive, twice, twice, time]
      exact mem_Ico.1 ht
    rw [ite_eq_left decisive, earliness, decisive.forcingTime_eq, time]
    exact mul_le_mul_of_nonneg_right (hτ t ((mem_Ico.1 ht).2.trans_le forcingTime_le_horizon)) (pow_nonneg ρ0 t)
  linarith [mul_le_mul_of_nonneg_left gap δ0, mul_le_mul_of_nonneg_left often (sub_nonneg.2 ρ1)]

/-- **Step 3**, equation (10.2): `∑ E hᵢ ≤ K E g`, up to the error `K n δ` of discrete time. -/
theorem sum_gain_le {K : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (δ0 : 0 < δ) (rate : 1 - ρ ≤ K * δ) (ν : Law α) {τ : Law ℕ}
    (hτ : ∀ t < L, δ ≤ τ.mass t) : ∑ i, ((ν.prod τ).iid (Fin n)).ex (gain ρ L f b {i}) ≤
      K * (n * δ + ((ν.prod τ).iid (Fin n)).ex (earliness ρ L f b)) := by
  classical
  let share (i : Fin n) (y : Fin n → α × ℕ) := if Decisive L f b i y then earliness ρ L f b y else 0
  have resample (i : Fin n) : (((ν.prod τ).iid (Fin n)).ex fun y => τ.ex fun t => share i (joinAt t {i} y)) =
      ((ν.prod τ).iid (Fin n)).ex (share i) := by
    have (y : Fin n → α × ℕ) (a t t') : joinAt t' {i} (update y i (a, t)) = update y i (a, t') :=
      funext fun k => by by_cases h : k = i <;> simp [joinAt, h]
    rw [Law.ex_pi_update _ i, Law.ex_pi_update _ i (share i)]
    simp only [Law.ex_prod, this, Law.ex_const]
  have total (y : Fin n → α × ℕ) : ∑ i, share i y ≤ earliness ρ L f b y := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (pow_nonneg ρ0 _) (Nat.cast_le_one.2 (card_le_one.2 fun i hi j hj => ?_))
    exact (mem_filter.1 hi).2.unique (mem_filter.1 hj).2
  generalize (ν.prod τ).iid (Fin n) = μ at resample ⊢
  have each (i : Fin n) : δ * μ.ex (gain ρ L f b {i}) ≤ (1 - ρ) * (δ + μ.ex (share i)) := by
    have := μ.ex_mono fun y => gain_le_decisive (f := f) (b := b) (i := i) (y := y) ρ0 ρ1 δ0.le hτ
    rw [Law.ex_const_mul, Law.ex_const_mul, Law.ex_add, Law.ex_const] at this
    exact resample i ▸ this
  refine le_of_mul_le_mul_left ?_ δ0
  calc _ ≤ (1 - ρ) * (n * δ + μ.ex fun y => ∑ i, share i y) := by
        simpa [← mul_sum, sum_add_distrib, Law.ex_sum] using sum_le_sum (s := univ) fun i _ => each i
    _ ≤ (1 - ρ) * (n * δ + μ.ex (earliness ρ L f b)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (μ.ex_mono total)) (sub_nonneg.2 ρ1)
    _ ≤ K * δ * (n * δ + μ.ex (earliness ρ L f b)) :=
        mul_le_mul_of_nonneg_right rate (add_nonneg (by positivity) (μ.ex_nonneg _ fun _ => pow_nonneg ρ0 _))
    _ = _ := by ring

/-- The second half of equation (10.2) is the first, with `ρ²` in place of `ρ`. -/
theorem sum_gain_sq_le {K : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (δ0 : 0 < δ) (rate : 1 - ρ ≤ K * δ) (ν : Law α) {τ : Law ℕ}
    (hτ : ∀ t < L, δ ≤ τ.mass t) : ∑ i, (((ν.prod τ).iid (Fin n)).ex fun y => gain ρ L f b {i} y ^ 2) ≤
      2 * K * (n * δ + ((ν.prod τ).iid (Fin n)).ex fun y => earliness ρ L f b y ^ 2) := by
  simp only [earliness_sq]
  exact (sum_le_sum fun i _ => Law.ex_mono _ fun y => gain_sq_le ρ0 ρ1).trans <|
    sum_gain_le (sq_nonneg ρ) (pow_le_one₀ ρ0 ρ1) δ0 (by linarith [sq_nonneg (1 - ρ)]) ν hτ

end CoinFlipping.Joining

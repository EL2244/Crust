import LossyFunctions.Permutable.Keys
import Shared.Probability.Part

/-!
# With fresh coins, the written heights do not show the exchange

Follow the two intervals beside `y` as they are halved. At some point `y + 1` is drawn as a midpoint, and from then on
it lies between the two. Its height could just as well have been drawn after the next two midpoints, and again after the
next two. In the end it is drawn between the heights at `y` and `y + 2`, where both orders of the two steps are equally
likely.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography Finset Function

variable {y i H : ℕ} {R : ℕ → ℕ}

/-- The two halves of a path can be exchanged. -/
theorem midpoint_symmetric (n a b : ℕ) (φ : ℕ → ℝ) :
    ways (2 * n) a b * (midpoint n a b).ex (fun v => φ (a + b - v) - φ v) = 0 := by
  simp only [ways_mul_ex_midpoint n a (show b < a + b + 1 by omega), mul_sub, sum_sub_distrib, sub_eq_zero]
  refine (sum_range_reflect _ _).symm.trans (sum_congr rfl fun v hv => ?_)
  have := mem_range.1 hv
  have first : ways n a (a + b - v) = ways n v b := if_congr (by omega) (congrArg _ (by omega)) rfl
  have second : ways n (a + b - v) b = ways n a v := if_congr (by omega) (congrArg _ (by omega)) rfl
  rw [Nat.add_sub_cancel, first, second, Nat.sub_sub_self (by omega), mul_comm (ways n v b : ℝ)]

/-- The midpoint can be drawn after the two quarter points: what has mean zero given those has mean zero. -/
theorem midpoint_after_quarters {n : ℕ} {φ : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ a' b', ways (2 * n) a' b' * (midpoint n a' b').ex (fun v => φ a' v b') = 0) (a b : ℕ) :
    ways (2 * (2 * n)) a b *
      ((midpoint (2 * n) a b).ex fun v => (midpoint n a v).ex fun a' => (midpoint n v b).ex fun b' => φ a' v b') = 0 :=
  calc _ = ∑ v ∈ range (b + 1), ∑ a' ∈ range (b + 1), ∑ b' ∈ range (b + 1),
        (ways n a a' * ways n b' b : ℝ) * (ways n a' v * ways n v b' * φ a' v b') := by
        refine (ways_mul_ex_midpoint _ a b.lt_succ_self _).trans (sum_congr rfl fun v hv => ?_)
        rw [mul_right_comm, ways_mul_ex_midpoint n a (mem_range.1 hv), sum_mul]
        refine sum_congr rfl fun a' _ => ?_
        rw [mul_right_comm, mul_assoc, ways_mul_ex_midpoint n v b.lt_succ_self, mul_sum]
        exact sum_congr rfl fun b' _ => by ring
    _ = 0 := by
        refine sum_comm.trans (sum_eq_zero fun a' _ => sum_comm.trans (sum_eq_zero fun b' hb => ?_))
        rw [← mul_sum, ← ways_mul_ex_midpoint n a' (mem_range.1 hb), h, mul_zero]

/-- One halving, with the midpoints `a` and `b` for the intervals `u` and `u + 1`. The others are left blank. -/
def halveTwo (R : ℕ → ℕ) (u a b : ℕ) : ℕ → ℕ := interleave R fun u' => if u' = u then a else if u' = u + 1 then b else 0

/-- The heights that result if the midpoints beside `y` are drawn from `μ`. -/
def nearby (μ : (n a b : ℕ) → Law ℕ) (y : ℕ) : (H : ℕ) → (R : ℕ → ℕ) → Law (ℕ → ℕ)
  | 0, R => .pure R
  | i + 1, R =>
    let u := y / 2 ^ (i + 1)
    (μ (2 ^ i) (R u) (R (u + 1))).bind fun a => (μ (2 ^ i) (R (u + 1)) (R (u + 2))).bind fun b =>
      nearby μ y i (halveTwo R u a b)

theorem two_pow_succ_dvd (h : 2 ^ i ∣ y + 1) : 2 ^ (i + 1) ∣ y + 1 ↔ 2 ∣ y / 2 ^ i + 1 := by
  rw [← Nat.succ_div_of_dvd h, Nat.dvd_div_iff_mul_dvd h, pow_succ]

/-- From the moment at which the height at `y + 1` is drawn. -/
theorem nearby_between (φ : (ℕ → ℕ) → ℝ) (between : 2 ^ i ∣ y + 1) {u : ℕ} (hu : y / 2 ^ i = u) (R : ℕ → ℕ) :
    ways (2 * 2 ^ i) (R u) (R (u + 2)) * ((midpoint (2 ^ i) (R u) (R (u + 2))).ex fun v =>
      (nearby midpoint y i (update R (u + 1) v)).ex fun Q => φ (reflect y Q) - φ Q) = 0 := by
  induction i generalizing R u with
  | zero =>
    obtain rfl : y = u := by simpa using hu
    have exchange (v) : reflect y (update R (y + 1) v) = update R (y + 1) (R y + R (y + 2) - v) :=
      funext fun z => by by_cases h : z = y + 1 <;> simp [reflect, h]
    simpa only [nearby, Law.ex_pure, exchange] using
      midpoint_symmetric (2 ^ 0) (R y) (R (y + 2)) fun v => φ (update R (y + 1) v)
  | succ i ih =>
    have finer : 2 ^ i ∣ y + 1 := (Nat.pow_dvd_pow 2 i.le_succ).trans between
    have odd := (two_pow_succ_dvd finer).1 between
    have half := div_two_pow_succ y i
    have later (a v b) : halveTwo (update R (u + 1) v) u a b = update (halveTwo R u a b) (2 * u + 1 + 1) v :=
      funext fun z => by simp only [halveTwo, interleave, update_apply]; split_ifs <;> first | rfl | omega
    simp only [nearby, hu, Law.ex_bind, later, update_self, update_of_ne (show u ≠ u + 1 by omega),
      update_of_ne (show u + 2 ≠ u + 1 by omega)]
    rw [pow_succ']
    refine midpoint_after_quarters (fun a b => ?_) _ _
    have := ih finer (u := 2 * u + 1) (by omega) (halveTwo R u a b)
    rwa [show halveTwo R u a b (2 * u + 1) = a by simp [halveTwo],
      show halveTwo R u a b (2 * u + 1 + 2) = b by simp [halveTwo, add_assoc]] at this

/-- Before that moment, both steps lie in one interval. -/
theorem nearby_inside (φ : (ℕ → ℕ) → ℝ) (inside : ¬ 2 ^ i ∣ y + 1) (R : ℕ → ℕ) :
    ways (2 ^ i) (R (y / 2 ^ i)) (R (y / 2 ^ i + 1)) *
      ((nearby midpoint y i R).ex fun Q => φ (reflect y Q) - φ Q) = 0 := by
  induction i generalizing R with
  | zero => exact absurd (one_dvd _) inside
  | succ i ih =>
    have half := div_two_pow_succ y i
    simp only [nearby, Law.ex_bind]
    generalize y / 2 ^ (i + 1) = u at half ⊢
    rw [Law.ex_comm, ← Law.ex_const_mul, pow_succ']
    refine (Law.ex_congr _ fun b => ?_).trans (Law.ex_const _ 0)
    by_cases now : 2 ^ i ∣ y + 1
    · have even := mt (two_pow_succ_dvd now).2 inside
      have drawn (a) : update (halveTwo R u 0 b) (2 * u + 1) a = halveTwo R u a b :=
        funext fun z => by simp only [halveTwo, interleave, update_apply]; split_ifs <;> first | rfl | omega
      have := nearby_between φ now (u := 2 * u) (by omega) (halveTwo R u 0 b)
      simp only [drawn] at this
      rwa [halveTwo, interleave_even, interleave_two] at this
    · refine (ways_mul_ex_midpoint _ _ (Nat.lt_succ_self _) _).trans (sum_eq_zero fun a _ => ?_)
      have := ih now (halveTwo R u a b)
      generalize Law.ex _ _ = gap at this ⊢
      obtain side | side : y / 2 ^ i = 2 * u ∨ y / 2 ^ i = 2 * u + 1 := by omega
      all_goals
        simp [side, halveTwo, add_assoc] at this ⊢
        tauto

/-- **With exact midpoints, the exchange does not change the law of the heights.** -/
theorem map_reflect_nearby (inside : ¬ 2 ^ H ∣ y + 1) (climbs : ∀ u, Climbs (2 ^ H) (R u) (R (u + 1))) :
    (nearby midpoint y H R).map (reflect y) = nearby midpoint y H R := by
  refine Law.ext' fun φ => ?_
  have := (mul_eq_zero.1 (nearby_inside φ inside R)).resolve_left
    (Nat.cast_ne_zero.2 fun zero => ways_eq_zero_iff.1 zero (climbs _))
  rwa [Law.ex_sub, sub_eq_zero] at this

theorem close_nearby {μ ν : (n a b : ℕ) → Law ℕ} {ε : ℝ} (h : ∀ i < H, ∀ a b, Close ε (μ (2 ^ i) a b) (ν (2 ^ i) a b)) :
    Close (2 * H * ε) (nearby μ y H R) (nearby ν y H R) := by
  induction H generalizing R with
  | zero => exact .of_eq rfl (by simp)
  | succ H ih =>
    have top := h H H.lt_succ_self
    exact ((top _ _).bind_bind fun a => (top _ _).bind_bind fun b => ih fun i lt => h i (by omega)).mono
      (by push_cast; linarith)

/-! ## With the sampler -/

variable (S : MidpointSampler) {k h : ℕ}

/-- The rule at the intervals beside `y`, from the coins at the missing leaves. -/
def coinRule (y : ℕ) (coins : Fin (2 * k) → Str (S.coins k)) : Rule := fun i u a b =>
  if Beside y i u then S.draw k (2 ^ i) a b (orZero coins (2 * i + u % 2)) else 0

/-- The heights that a permuted key writes out, as a function of these coins. -/
def coinHeights (c : Bool) (h y : ℕ) (coins : Fin (2 * k) → Str (S.coins k)) : Fin (2 * k) → Str (k + 2) :=
  heights k y (reflectIf c y ((coinRule S y coins).merge h))

/-- A coordinate that is read in only one place can be drawn first. -/
theorem law_draw_first {ι C α : Type} [Finite ι] [DecidableEq ι] [Finite C] [Nonempty C] (t : ι) (f : (ι → C) → C → α)
    (free : ∀ ω c, f (update ω t c) = f ω) : (law fun ω => f ω (ω t)) = (unif C).bind fun c => law (f · c) := by
  rw [(isPart_update t).law_eq]
  simp only [free, update_self]
  exact Law.ext' fun φ => Law.ex_comm _ _ _

theorem fill_congr {q q' : Rule} (same : ∀ i < H, q i = q' i) : fill q H = fill q' H := by
  induction H with
  | zero => rfl
  | succ H ih => exact funext fun R => by rw [fill, fill, same H H.lt_succ_self, ih fun i lt => same i (by omega)]

theorem law_fill_coinRule (le : H ≤ k) : (law fun coins : Fin (2 * k) → _ => fill (coinRule S y coins) H R) =
    nearby (fun n a b => law (S.draw k n a b)) y H R := by
  induction H generalizing R with
  | zero => simp [fill, nearby]
  | succ H ih =>
    simp only [nearby, ← ih (by omega), law_bind]
    generalize hu : y / 2 ^ (H + 1) = u
    let tree (u : ℕ) : Fin (2 * k) := ⟨2 * H + u % 2, by omega⟩
    let first := S.draw k (2 ^ H) (R u) (R (u + 1))
    let second := S.draw k (2 ^ H) (R (u + 1)) (R (u + 2))
    have top (coins : Fin (2 * k) → _) : fill (coinRule S y coins) (H + 1) R =
        fill (coinRule S y coins) H (halveTwo R u (first (coins (tree u))) (second (coins (tree (u + 1))))) := by
      refine congrArg (fun M => fill _ H (interleave R M)) (funext fun u' => ?_)
      simp only [coinRule, Beside, hu, orZero, dite_eq_left (tree u').2]
      split_ifs <;> first | omega | (subst u'; rfl)
    have below (coins u r) : fill (coinRule S y (update coins (tree u) r)) H = fill (coinRule S y coins) H :=
      fill_congr fun i lt => by
        funext u' a b
        simp only [coinRule, orZero, update_apply, tree, Fin.mk.injEq,
          ite_eq_right (show 2 * i + u' % 2 ≠ 2 * H + u % 2 by omega)]
    have distinct : tree (u + 1) ≠ tree u := Fin.ne_of_val_ne (by simp only [tree]; omega)
    simp only [top]
    refine (law_draw_first (tree u)
      (fun coins r => fill (coinRule S y coins) H (halveTwo R u (first r) (second (coins _))))
      fun _ _ => by rw [below, update_of_ne distinct]).trans (congrArg _ (funext fun r => ?_))
    exact law_draw_first (tree (u + 1)) (fun coins r' => fill (coinRule S y coins) H (halveTwo R u (first r) (second r')))
      fun _ _ => by rw [below]

/-- **With the sampler's midpoints, it changes their law very little.** -/
theorem close_coinHeights (low : h < k) (inside : ¬ 2 * 2 ^ h ∣ y + 1) :
    Close (4 * k / 2 ^ k) (law (coinHeights S (k := k) false h y)) (law (coinHeights S true h y)) := by
  have exact : Close (2 * k * (1 / 2 ^ k)) (law fun coins : Fin (2 * k) → _ => (coinRule S y coins).merge h)
      (nearby midpoint y (h + 1) (· * 2 ^ h)) := by
    simp only [Rule.merge]
    rw [law_fill_coinRule S low]
    exact (close_nearby fun i lt a b => S.close k _ a b (Nat.pow_le_pow_right Nat.two_pos (by omega))).mono
      (by gcongr; exact low)
  have reflected := exact.map (reflect y)
  rw [map_reflect_nearby (by rwa [pow_succ']) (climbs_blocks h)] at reflected
  exact ((exact.trans reflected.symm).map (heights k y)).mono (le_of_eq (by ring))

end LossyFunctions.Permutable

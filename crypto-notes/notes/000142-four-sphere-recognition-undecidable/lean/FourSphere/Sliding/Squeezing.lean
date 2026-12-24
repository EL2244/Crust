import FourSphere.Sliding.Nudges

/-!
# Squeezing a cube

A large cube arises from a small one by sweeping along the eight axis directions in turn. Each sweep can be undone by
nudging backwards many times, so a large cube can be squeezed into any neighbourhood of a small one.
-/
namespace FourSphere.Sliding

open Set Metric Equiv

variable {Q Y O W : Set (R 4)} {v x y : R 4}

/-- The set that `Q` sweeps out when it is translated by `v`. -/
def sweep (Q : Set (R 4)) (v : R 4) : Set (R 4) := {x | ∃ q ∈ Q, ∃ t ∈ Icc (0 : ℝ) 1, q + t • v = x}

theorem isCompact_sweep (hQ : IsCompact Q) : IsCompact (sweep Q v) := by
  convert (hQ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
    (show Continuous fun a : R 4 × ℝ => a.1 + a.2 • v by fun_prop) using 1
  exact Set.ext fun x => ⟨fun ⟨q, hq, t, ht, e⟩ => ⟨(q, t), ⟨hq, ht⟩, e⟩, fun ⟨a, h, e⟩ => ⟨_, h.1, _, h.2, e⟩⟩

/-- From a point that has been swept out of the convex set `Q`, the direction `v` does not lead back into `Q`. -/
theorem add_smul_notMem (convex : Convex ℝ Q) (hy : y ∈ sweep Q v) (out : y ∉ Q) {s : ℝ} (hs : 0 ≤ s) :
    y + s • v ∉ Q := by
  obtain ⟨q, hq, t, ht, rfl⟩ := hy
  rcases ht.1.eq_or_lt with rfl | pos
  · simp [hq] at out
  have sum : 0 < t + s := by linarith
  refine fun h => out ?_
  rw [add_assoc, ← add_smul] at h
  simpa [smul_smul, sum.ne'] using convex.add_smul_mem hq h (t := t / (t + s))
    ⟨by positivity, (div_le_one sum).2 (by linarith)⟩

/-- The part of `sweep Q v` that lies behind the obstacle `Y`, as seen from `Q`. -/
def shadow (Q : Set (R 4)) (v : R 4) (Y : Set (R 4)) : Set (R 4) := sweep Q v ∩ sweep (sweep Q v ∩ Y) v

theorem shadow_subset (convex : Convex ℝ Q) (disjoint : ∀ x ∈ Q, x ∉ Y) : shadow Q v Y ⊆ sweep Q v \ Q := by
  rintro _ ⟨hx, y, hy, s, hs, rfl⟩
  exact ⟨hx, add_smul_notMem convex hy.1 (disjoint y · hy.2) hs.1⟩

/-- **Undoing a sweep.** If the convex set `Q` misses the obstacle `Y`, then a slide near the shadow of the obstacle
pulls `sweep Q v` off it. -/
theorem exists_slide_sweep (compact : IsCompact Q) (convex : Convex ℝ Q) (hv : IsRational v) (hY : IsClosed Y)
    (disjoint : ∀ x ∈ Q, x ∉ Y) (hO : IsOpen O) (sub : shadow Q v Y ⊆ O) :
    ∃ k, IsSlide O k ∧ ∀ x ∈ sweep Q v, k x ∉ Y := by
  have short_of {y s} (hy : y ∈ sweep Q v ∩ Y) (h : y + s • v ∈ sweep Q v) : s < (1 : ℝ) := by
    obtain ⟨q, hq, t, ht, e⟩ := h
    refine (not_le.1 fun le => add_smul_notMem convex hy.1 (disjoint y · hy.2) (sub_nonneg.2 le) ?_).trans_le ht.2
    rwa [sub_smul, ← add_sub_assoc, ← e, add_sub_cancel_right]
  obtain ⟨N⟩ := nonempty_nudges (K := shadow Q v Y) (O := O \ Q)
    ((isCompact_sweep compact).inter_right (isCompact_sweep ((isCompact_sweep compact).inter_right hY)).isClosed)
    (hO.sdiff compact.isClosed) fun x hx => ⟨sub hx, (shadow_subset convex disjoint hx).2⟩
  obtain ⟨n, w, pos, hw, short, eq⟩ := exists_short (v := -v) (by semilinear) N.pos
  obtain ⟨k, hk, apply⟩ := N.exists_slide w hw short
  have pos : (0 : ℝ) < n := by exact_mod_cast pos
  have back (s : ℝ) : s • w = (-(s / n)) • v := by
    rw [show v = (-n : ℝ) • w by rw [neg_smul, ← eq]; simp, smul_smul, neg_mul_neg, div_mul_cancel₀ _ pos.ne']
  -- A nudge cannot reach `Q`, so it keeps the swept set inside itself.
  have stays {x} (hx : x ∈ sweep Q v) : k x ∈ sweep Q v := by
    by_cases moves : N.f x = 0
    · simpa [apply, moves] using hx
    obtain ⟨q, hq, t, ht, e⟩ := hx
    have le : N.f x ≤ t * n := not_lt.1 fun lt =>
      (N.add_smul_mem moves short ⟨mul_nonneg ht.1 pos.le, lt.le.trans (N.mem_Icc x).2⟩).2
        (by rw [back, mul_div_cancel_right₀ _ pos.ne', ← e]; simpa using hq)
    refine ⟨q, hq, t - N.f x / n, ⟨sub_nonneg.2 ((div_le_iff₀ pos).2 le), ?_⟩, ?_⟩
    · linarith [ht.2, div_nonneg (N.mem_Icc x).1 pos.le]
    · rw [apply, back, sub_eq_add_neg, add_smul, ← add_assoc, e]
  have stays_pow (j : ℕ) {x} (hx : x ∈ sweep Q v) : (k ^ j) x ∈ sweep Q v := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [pow_succ']; exact stays ih
  -- A point that ends on the obstacle has been in its shadow all along, and has moved at full speed.
  have speed (j : ℕ) : ∀ x ∈ sweep Q v, (k ^ j) x ∈ Y → (k ^ j) x + ((j : ℝ) / n) • v = x := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro x hx hit
      have way : (k ^ (j + 1)) x + ((j + N.f x) / n) • v = x := by
        rw [pow_succ, Perm.mul_apply] at hit ⊢
        rw [add_div, add_smul, ← add_assoc, ih _ (stays hx) hit, apply, back]
        module
      have hy : (k ^ (j + 1)) x ∈ sweep Q v ∩ Y := ⟨stays_pow _ hx, hit⟩
      have nonneg := (N.mem_Icc x).1
      rwa [Nat.cast_succ, ← N.eq_one x ⟨hx, _, hy, _, ⟨by positivity, (short_of hy (way.symm ▸ hx)).le⟩, way⟩]
  refine ⟨k ^ n, (hk.pow n).mono fun _ h => h.1, fun x hx hit => ?_⟩
  exact (short_of ⟨stays_pow n hx, hit⟩ ((speed n x hx hit).symm ▸ hx)).ne (div_self pos.ne')

/-! ## Growing a cube by eight sweeps -/

theorem mem_box {a b : R 4} : x ∈ Icc a b ↔ ∀ j, a j ≤ x j ∧ x j ≤ b j := forall_and.symm

theorem sweep_box {a b : R 4} (le : ∀ j, a j ≤ b j) (i : Fin 4) (s : ℝ) :
    sweep (Icc a b) (fun j => if j = i then s else 0) =
      Icc (fun j => if j = i then a j + min 0 s else a j) fun j => if j = i then b j + max 0 s else b j := by
  have range (u : ℝ) : (∃ t ∈ Icc (0 : ℝ) 1, t * s = u) ↔ min 0 s ≤ u ∧ u ≤ max 0 s := by
    simpa [uIcc] using Set.ext_iff.1 ((segment_eq_image' ℝ 0 s).symm.trans (segment_eq_uIcc 0 s)) u
  ext x
  rw [mem_box]
  constructor
  · rintro ⟨q, hq, t, ht, rfl⟩ j
    have := (range _).1 ⟨t, ht, rfl⟩
    have := mem_box.1 hq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> constructor <;> linarith
  · intro hx
    obtain ⟨t, ht, e⟩ := (range (x i - max (a i) (min (b i) (x i)))).2 (by have := hx i; have := le i; grind)
    refine ⟨fun j => if j = i then max (a i) (min (b i) (x i)) else x j,
      mem_box.2 fun j => by have := hx j; have := le i; grind, t, ht, funext fun j => ?_⟩
    by_cases h : j = i <;> simp [h, e]

theorem closedBall_eq_box (c : R 4) {r : ℝ} (h : 0 ≤ r) : closedBall c r = Icc (fun j => c j - r) fun j => c j + r := by
  simp only [closedBall_pi c h, Real.closedBall_eq_Icc, pi_univ_Icc]

/-- What is true of a small cube, and survives sweeps, is true of a large cube. -/
theorem cube_induction {P : Set (R 4) → Prop} {c : R 4} {r : ℝ} {s : ℚ} (hr : 0 ≤ r) (hs : (0 : ℝ) ≤ s)
    (small : P (closedBall c r))
    (step : ∀ Q v, IsCompact Q → Convex ℝ Q → IsRational v → closedBall c r ⊆ Q → sweep Q v ⊆ closedBall c (r + s) →
      P Q → P (sweep Q v)) : P (closedBall c (r + s)) := by
  -- the cube in which the lower faces in `I` and the upper faces in `J` have been moved outwards
  let box (I J : Finset (Fin 4)) : Set (R 4) :=
    Icc (fun j => c j - if j ∈ I then r + s else r) fun j => c j + if j ∈ J then r + s else r
  rw [closedBall_eq_box c hr] at small step
  rw [closedBall_eq_box c (add_nonneg hr hs)] at step ⊢
  have grow {I J I' J' i} (t : ℚ) (e : sweep (box I J) (fun j => if j = i then (t : ℝ) else 0) = box I' J') :
      P (box I J) → P (box I' J') := by
    refine e ▸ step _ _ isCompact_Icc (convex_Icc _ _) (by semilinear)
      (Icc_subset_Icc (fun j => ?_) fun j => ?_) (e ▸ Icc_subset_Icc (fun j => ?_) fun j => ?_)
    all_goals grind
  have upper (J) : P (box ∅ J) := by
    induction J using Finset.induction_on with
    | empty => simpa [box] using small
    | insert i J hi ih =>
      refine grow (i := i) s ((sweep_box (by grind) ..).trans ?_) ih
      rw [min_eq_left hs, max_eq_right hs]
      refine congrArg₂ Icc ?_ ?_ <;> ext j <;> by_cases h : j = i <;> simp [h, hi, add_assoc]
  have lower (I) : P (box I .univ) := by
    induction I using Finset.induction_on with
    | empty => exact upper _
    | insert i I hi ih =>
      refine grow (i := i) (-s) ((sweep_box (by grind) ..).trans ?_) ih
      rw [Rat.cast_neg, min_eq_right (neg_nonpos.2 hs), max_eq_left (neg_nonpos.2 hs)]
      refine congrArg₂ Icc ?_ ?_ <;> ext j <;> by_cases h : j = i <;> simp [h, hi, ← sub_eq_add_neg, sub_sub]
  simpa [box] using lower .univ

/-- **Squeezing.** A large cube can be slid into any neighbourhood of a small one, without touching the small one. -/
theorem exists_squeeze {c : R 4} {r : ℝ} {s : ℚ} (hr : 0 ≤ r) (hs : (0 : ℝ) ≤ s) (hO : IsOpen O) (hW : IsOpen W)
    (large : closedBall c (r + s) ⊆ O) (small : closedBall c r ⊆ W) :
    ∃ k, IsSlide (O \ closedBall c r) k ∧ MapsTo k (closedBall c (r + s)) W := by
  refine cube_induction (P := fun Q => ∃ k, IsSlide (O \ closedBall c r) k ∧ MapsTo k Q W) hr hs ⟨1, .one, small⟩ ?_
  rintro Q v compact convex hv inner outer ⟨k, hk, maps⟩
  have disjoint : ∀ x ∈ Q, x ∉ (k ⁻¹' W)ᶜ := fun x hx => not_not.2 (maps hx)
  obtain ⟨l, hl, off⟩ := exists_slide_sweep compact convex hv (hW.preimage hk.isMove.continuous).isClosed_compl disjoint
    (hO.sdiff (isClosed_closedBall (x := c) (ε := r)))
    ((shadow_subset convex disjoint).trans fun x hx => ⟨large (outer hx.1), fun h => hx.2 (inner h)⟩)
  exact ⟨k * l, hk.mul hl, fun x hx => not_not.1 (off x hx)⟩

end FourSphere.Sliding

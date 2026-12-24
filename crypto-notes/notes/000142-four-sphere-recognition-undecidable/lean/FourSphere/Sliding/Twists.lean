import FourSphere.Sliding.Squeezing

/-!
# Homeomorphisms that only twist a point

A homeomorphism *twists* at `x` if, up to slides that stay away from `x`, it is supported as close to `x` as we like. It
has not carried `x` around any loop, but it may have turned it.
-/
namespace FourSphere.Sliding

open Set Metric Equiv

variable {U B : Set (R 4)} {g h k : Perm (R 4)} {x : R 4}

theorem IsSlide.conj_punctured (hh : IsSlide (U \ {x}) h) (hg : IsMove U g) : IsSlide (U \ {g x}) (g * h * g⁻¹) :=
  hh.conj hg.univ fun _ hy => ⟨hg.mem_iff.2 hy.1, fun e => hy.2 (g.injective e)⟩

/-- The homeomorphism `h` fixes `x`, and is a slide of `U \ {x}` times a homeomorphism of any given neighbourhood of
`x`. -/
structure IsTwist (U : Set (R 4)) (x : R 4) (h : Perm (R 4)) : Prop where
  isMove : IsMove U h
  fixed : h x = x
  localize : ∀ W, IsOpen W → x ∈ W → ∃ l, IsSlide (U \ {x}) l ∧ IsMove W (l⁻¹ * h)

namespace IsTwist

theorem one : IsTwist U x 1 := ⟨.one, rfl, fun _ _ _ => ⟨1, .one, .one⟩⟩

theorem mul (hh : IsTwist U x h) (hk : IsTwist U x k) : IsTwist U x (h * k) := by
  refine ⟨hh.isMove.mul hk.isMove, by simp [hh.fixed, hk.fixed], fun W hW mem => ?_⟩
  obtain ⟨l, hl, rest⟩ := hh.localize W hW mem
  obtain ⟨l', hl', rest'⟩ := hk.localize W hW mem
  exact ⟨h * l' * h⁻¹ * l, .mul (hh.fixed ▸ hl'.conj_punctured hh.isMove) hl, by simpa [mul_assoc] using rest.mul rest'⟩

theorem conj (hh : IsTwist U x h) (hg : IsMove U g) : IsTwist U (g x) (g * h * g⁻¹) := by
  refine ⟨(hg.mul hh.isMove).mul hg.inv, by simp [hh.fixed], fun W hW mem => ?_⟩
  obtain ⟨l, hl, rest⟩ := hh.localize _ (hW.preimage hg.continuous) mem
  exact ⟨_, hl.conj_punctured hg, by simpa [mul_assoc] using rest.conj hg.univ (mapsTo_preimage g W)⟩

theorem inv (hh : IsTwist U x h) : IsTwist U x h⁻¹ := by
  have fixed : h⁻¹ x = x := h.symm_apply_eq.2 hh.fixed.symm
  refine ⟨hh.isMove.inv, fixed, fun W hW mem => ?_⟩
  obtain ⟨l, hl, rest⟩ := hh.localize W hW mem
  exact ⟨h⁻¹ * l⁻¹ * h⁻¹⁻¹, fixed ▸ hl.inv.conj_punctured hh.isMove.inv, by simpa [mul_assoc] using rest.inv⟩

/-- A homeomorphism of a cube that fixes the centre is a twist, because the cube can be squeezed. -/
theorem of_cube {s : ℚ} (hU : IsOpen U) (hs : (0 : ℝ) ≤ s) (sub : closedBall x s ⊆ U) (hh : IsMove (closedBall x s) h)
    (fixed : h x = x) : IsTwist U x h := by
  refine ⟨hh.mono sub, fixed, fun W hW mem => ?_⟩
  obtain ⟨φ, hφ, maps⟩ := exists_squeeze (c := x) le_rfl hs hU hW (by rwa [zero_add])
    fun y hy => (dist_le_zero.1 hy).symm ▸ mem
  have hφ : IsSlide (U \ {x}) φ := hφ.mono fun y hy => ⟨hy.1, fun e => hy.2 (dist_le_zero.2 e)⟩
  rw [zero_add] at maps
  exact ⟨h * φ * h⁻¹ * φ⁻¹, .mul (fixed ▸ hφ.conj_punctured (hh.mono sub)) hφ.inv,
    by simpa [mul_assoc] using hh.conj hφ.isMove.univ maps⟩

end IsTwist

theorem exists_rat_subset_closedBall {C : Set (R 4)} (hC : IsCompact C) (x : R 4) :
    ∃ s : ℚ, (0 : ℝ) ≤ s ∧ C ⊆ closedBall x s := by
  obtain ⟨r, sub⟩ := hC.isBounded.subset_closedBall x
  obtain ⟨s, large⟩ := exists_rat_gt (max r 0)
  exact ⟨s, (max_lt_iff.1 large).2.le, sub.trans (closedBall_subset_closedBall (max_lt_iff.1 large).1.le)⟩

/-- In the whole of `ℝ⁴` there is no loop to go around. -/
theorem isTwist_univ (hh : IsMove U h) (fixed : h x = x) : IsTwist univ x h :=
  let ⟨_, compact, _, hC⟩ := hh.exists_compact
  let ⟨_, hs, sub⟩ := exists_rat_subset_closedBall compact x
  .of_cube isOpen_univ hs (subset_univ _) (hC.mono sub) fixed

theorem IsSlide.exists_compact (hh : IsSlide U h) : ∃ C, IsCompact C ∧ IsSlide (U ∩ C) h := by
  induction hh with
  | one => exact ⟨∅, isCompact_empty, .one⟩
  | @ball g _ c r hg hk maps =>
    exact ⟨_, (isCompact_closedBall c r).image hg.continuous,
      .ball hg hk fun x hx => ⟨maps hx, x, ball_subset_closedBall hx, rfl⟩⟩
  | mul _ _ ih ih' =>
    obtain ⟨C, hC, hh⟩ := ih
    obtain ⟨C', hC', hk⟩ := ih'
    exact ⟨_, hC.union hC', .mul (hh.mono fun _ h => ⟨h.1, .inl h.2⟩) (hk.mono fun _ h => ⟨h.1, .inr h.2⟩)⟩

/-- **Twisting can be measured in `ℝ⁴`.** A twist that is a slide of `ℝ⁴ \ {x}` is a slide of `U \ {x}`: localize it,
and squeeze the slide into `U`. -/
theorem IsTwist.isSlide (hh : IsTwist U x h) (hU : IsOpen U) (mem : x ∈ U) (untwisted : IsSlide (univ \ {x}) h) :
    IsSlide (U \ {x}) h := by
  obtain ⟨r, pos, inside⟩ := Metric.isOpen_iff.1 hU x mem
  obtain ⟨l, hl, small⟩ := hh.localize _ isOpen_ball (mem_ball_self (half_pos pos))
  obtain ⟨C, compact, slide⟩ :=
    ((hl.inv.mono (U' := univ \ {x}) fun _ h => ⟨trivial, h.2⟩).mul untwisted).exists_compact
  obtain ⟨s, hs, sub⟩ := exists_rat_subset_closedBall compact x
  obtain ⟨φ, hφ, maps⟩ := exists_squeeze (half_pos pos).le hs isOpen_univ hU (subset_univ _)
    ((closedBall_subset_ball (half_lt_self pos)).trans inside)
  have fixes {y} (hy : y ∈ ball x (r / 2)) : φ y = y := hφ.isMove.apply_eq fun h => h.2 (ball_subset_closedBall hy)
  have commute : φ * (l⁻¹ * h) = l⁻¹ * h * φ := Equiv.ext fun y => by
    rw [Perm.mul_apply φ, Perm.mul_apply _ φ]
    by_cases hy : y ∈ ball x (r / 2)
    · rw [fixes hy, fixes (small.mem_iff.2 hy)]
    · rw [small.apply_eq hy, small.apply_eq (x := φ y) fun mem => hy (φ.injective (fixes mem) ▸ mem)]
  have squeezed : IsSlide (U \ {x}) _ := slide.conj hφ.isMove.univ fun y hy =>
    ⟨maps (closedBall_subset_closedBall (by linarith) (sub hy.2)),
      fun e => hy.1.2 (φ.injective (Eq.trans e (fixes (mem_ball_self (half_pos pos))).symm))⟩
  rw [commute] at squeezed
  simpa using hl.mul squeezed

/-! ## The group of homeomorphisms modulo twists -/

/-- The homeomorphisms of `U` that fix `b`. -/
def pointStabilizer (U : Set (R 4)) (b : R 4) : Subgroup (Perm (R 4)) where
  carrier := {h | IsMove U h ∧ h b = b}
  one_mem' := ⟨.one, rfl⟩
  mul_mem' hh hk := ⟨hh.1.mul hk.1, by simp [hh.2, hk.2]⟩
  inv_mem' {h} hh := ⟨hh.1.inv, h.symm_apply_eq.2 hh.2.symm⟩

/-- The twists among them. -/
def twists (U : Set (R 4)) (b : R 4) : Subgroup (pointStabilizer U b) where
  carrier := {h | IsTwist U b h.1}
  one_mem' := IsTwist.one
  mul_mem' := IsTwist.mul
  inv_mem' := IsTwist.inv

instance (U : Set (R 4)) (b : R 4) : (twists U b).Normal where
  conj_mem h hh g := by
    have := IsTwist.conj hh g.2.1
    rwa [g.2.2] at this

/-- A way of giving an element of a group to each homeomorphism of `U` at each point, which follows the point through a
product, and which at `b` vanishes exactly on the twists. -/
structure TwistClass (U : Set (R 4)) (b : R 4) (Γ : Type) [Group Γ] where
  val : R 4 → Perm (R 4) → Γ
  mul : ∀ x {h k}, IsMove U h → IsMove U k → val x (k * h) = val x h * val (h x) k
  eq_one : ∀ {x h}, IsTwist U x h → val x h = 1
  isTwist : ∀ {h}, IsMove U h → h b = b → val b h = 1 → IsTwist U b h

theorem nonempty_twistClass (U : Set (R 4)) (b : R 4) :
    Nonempty (TwistClass U b (pointStabilizer U b ⧸ twists U b)) := by
  classical
  -- `σ x` takes `b` to `x`, if any homeomorphism of `U` does
  have (x : R 4) : ∃ σ, IsMove U σ ∧ ∀ g, IsMove U g → g b = x → σ b = x := by
    by_cases h : ∃ g, IsMove U g ∧ g b = x
    exacts [h.imp fun _ h => ⟨h.1, fun _ _ _ => h.2⟩, ⟨1, .one, fun g hg e => (h ⟨g, hg, e⟩).elim⟩]
  choose σ hσ reach using this
  have reach_iff {x h} (hh : IsMove U h) : σ (h x) b = h x ↔ σ x b = x :=
    ⟨fun e => reach _ _ (hh.inv.mul (hσ (h x))) (by simp [e]), fun e => reach _ _ (hh.mul (hσ x)) (by simp [e])⟩
  have loop {x h} (c : IsMove U h ∧ σ x b = x) : (σ x)⁻¹ * h⁻¹ * σ (h x) ∈ pointStabilizer U b :=
    ⟨((hσ x).inv.mul c.1.inv).mul (hσ _), (σ x).symm_apply_eq.2 (by simp [(reach_iff c.1).2 c.2, c.2])⟩
  refine ⟨fun x h => if c : IsMove U h ∧ σ x b = x then QuotientGroup.mk ⟨_, loop c⟩ else 1, fun x h k hh hk => ?_,
    fun {x h} hh => ?_, fun {h} hh fixed e => ?_⟩
  · by_cases e : σ x b = x
    · rw [dite_eq_left ⟨hk.mul hh, e⟩, dite_eq_left ⟨hh, e⟩, dite_eq_left ⟨hk, (reach_iff hh).2 e⟩]
      exact congrArg QuotientGroup.mk (Subtype.ext (by simp [mul_assoc]))
    · rw [dite_eq_right fun c => e c.2, dite_eq_right fun c => e c.2, dite_eq_right fun c => e ((reach_iff hh).1 c.2), mul_one]
  · split_ifs with c
    · have := hh.inv.conj (hσ x).inv
      rw [show (σ x)⁻¹ x = b from (σ x).symm_apply_eq.2 c.2.symm, inv_inv] at this
      exact (QuotientGroup.eq_one_iff _).2 (show IsTwist U b (_ * σ (h x)) by rwa [hh.fixed])
    · rfl
  · have base := reach b 1 .one rfl
    rw [dite_eq_left ⟨hh, base⟩] at e
    have : IsTwist U b ((σ b)⁻¹ * h⁻¹ * σ (h b)) := (QuotientGroup.eq_one_iff _).1 e
    simpa [base, fixed, mul_assoc] using (this.conj (hσ b)).inv

end FourSphere.Sliding

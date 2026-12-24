import HyperbolicNonsofic.Metric.Plane

/-!
# A test for CAT(−1)

Stewart's theorem gives the distance from a vertex of a hyperbolic triangle to a point of the opposite side. A ball is
CAT(−1) if its segments can be divided by points that are never farther away than this formula says.
-/

namespace HyperbolicNonsofic

open Real Metric

section

variable {M : Type*} [PseudoMetricSpace M] {x y z m : M} {a b : ℝ}

/-- Stewart's formula as an inequality. The point `m` is meant to divide the side `yz` into lengths `a` and `b`. -/
def Stewart (x y m z : M) (a b : ℝ) : Prop :=
  cosh (dist x m) * sinh (a + b) ≤ cosh (dist x y) * sinh b + cosh (dist x z) * sinh a

/-- The inequality turns bounds on the distances to `y` and `z` into a bound on the distance to `m`. -/
theorem Stewart.dist_le (h : Stewart x y m z a b) (ha : 0 < a) (hb : 0 < b) {r s t : ℝ} (hy : dist x y ≤ r)
    (hz : dist x z ≤ s) (ht : 0 ≤ t) (bound : cosh r * sinh b + cosh s * sinh a ≤ cosh t * sinh (a + b)) :
    dist x m ≤ t := by
  rw [← cosh_le_cosh_iff dist_nonneg (dist_nonneg.trans hy)] at hy
  rw [← cosh_le_cosh_iff dist_nonneg (dist_nonneg.trans hz)] at hz
  refine (cosh_le_cosh_iff dist_nonneg ht).1 (le_of_mul_le_mul_right ?_ (sinh_pos_iff.2 (add_pos ha hb)))
  have := sinh_pos_iff.2 ha
  have := sinh_pos_iff.2 hb
  exact le_trans h (le_trans (by gcongr) bound)

/-- Balls are convex. -/
theorem Stewart.dist_le_max (h : Stewart x y m z a b) (ha : 0 < a) (hb : 0 < b) :
    dist x m ≤ max (dist x y) (dist x z) := by
  refine h.dist_le ha hb (le_max_left _ (dist x z)) (le_max_right (dist x y) _) (le_max_of_le_left dist_nonneg) ?_
  rw [← mul_add, sinh_add, add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (sinh_pos_iff.2 ha).le (one_le_cosh b))
    (le_mul_of_one_le_left (sinh_pos_iff.2 hb).le (one_le_cosh a))) (cosh_pos _).le

/-- The points between `y` and `z` lie on one line. -/
theorem Stewart.dist_le_of_between (h : Stewart x y m z a b) (ha : 0 < a) (hb : 0 < b) (sum : a + b = dist y z)
    (hx : Between y x z) : dist x m ≤ |dist y x - a| := by
  refine h.dist_le ha hb (dist_comm x y).le (s := a + b - dist y x) (by unfold Between at hx; linarith) (abs_nonneg _)
    (le_of_eq ?_)
  simp only [cosh_abs, cosh_sub, cosh_add, sinh_add]
  linear_combination -cosh (dist y x) * sinh b * cosh_sq a

theorem between_left (y z : M) : Between y y z := by simp [Between]

theorem between_right (y z : M) : Between y z z := by simp [Between]

/-- Applied to the two ends, the inequality puts `m` in its place. -/
theorem Stewart.between (hy : Stewart y y m z a b) (hz : Stewart z y m z a b) (ha : 0 < a) (hb : 0 < b)
    (sum : a + b = dist y z) : Between y m z ∧ dist y m = a := by
  have h₁ := hy.dist_le_of_between ha hb sum (between_left y z)
  have h₂ := hz.dist_le_of_between ha hb sum (between_right y z)
  rw [dist_self, zero_sub, abs_neg, abs_of_pos ha] at h₁
  rw [← sum, add_sub_cancel_left, abs_of_pos hb, dist_comm] at h₂
  have := dist_triangle y m z
  exact ⟨by unfold Between; linarith, by linarith⟩

end

theorem exists_stewart_halfPlane {P R : UpperHalfPlane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b = dist P R) :
    ∃ Q, ∀ S, cosh (dist S Q) * sinh (a + b) = cosh (dist S P) * sinh b + cosh (dist S R) * sinh a := by
  obtain ⟨P, rfl⟩ := Hyperboloid.toHalfPlane.surjective P
  obtain ⟨R, rfl⟩ := Hyperboloid.toHalfPlane.surjective R
  obtain ⟨Q, -, -, hQ⟩ := Hyperboloid.exists_combination (P := P) (R := R) ha hb h
  exact ⟨Q.toHalfPlane, Hyperboloid.toHalfPlane.surjective.forall.2 fun S => by
    simp only [Hyperboloid.dist_toHalfPlane, Hyperboloid.cosh_dist, hQ]⟩

/-- **Stewart's theorem** in the hyperbolic plane. -/
theorem stewart_halfPlane {P Q R : UpperHalfPlane} (h : Between P Q R) (ha : 0 < dist P Q) (hb : 0 < dist Q R)
    (S : UpperHalfPlane) : cosh (dist S Q) * sinh (dist P Q + dist Q R) =
      cosh (dist S P) * sinh (dist Q R) + cosh (dist S R) * sinh (dist P Q) := by
  obtain ⟨Q', hQ'⟩ := exists_stewart_halfPlane ha hb h
  obtain rfl : Q = Q' := by simpa using Stewart.dist_le_of_between (hQ' Q).le ha hb h h
  exact hQ' S

variable {M : Type*} [MetricSpace M]

/-- Segments can be divided in any ratio, by a point that satisfies Stewart's inequality from every point of view. -/
def HasStewartPoints (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ (y z : M) {a b : ℝ}, 0 < a → 0 < b → a + b = dist y z → ∃ m, ∀ x, Stewart x y m z a b

namespace HasStewartPoints

theorem geodesic (h : HasStewartPoints M) (y z : M) :
    ∃ c : ℝ → M, c 0 = y ∧ c (dist y z) = z ∧ Isometry ((Set.Icc 0 (dist y z)).domRestrict c) := by
  have point : ∀ t ∈ Set.Icc 0 (dist y z), ∃ m, (Between y m z ∧ dist y m = t) ∧
      ∀ x, Between y x z → dist x m ≤ |dist y x - t| := by
    rintro t ⟨h₀, h₁⟩
    obtain rfl | h₀ := h₀.eq_or_lt
    · exact ⟨y, ⟨between_left y z, dist_self y⟩, fun x _ => by rw [dist_comm, sub_zero]; exact le_abs_self _⟩
    obtain rfl | h₁ := h₁.eq_or_lt
    · exact ⟨z, ⟨between_right y z, rfl⟩, fun x hx => le_abs.2 (.inr (by unfold Between at hx; linarith))⟩
    have sum := add_sub_cancel t (dist y z)
    obtain ⟨m, hm⟩ := h y z h₀ (sub_pos.2 h₁) sum
    exact ⟨m, (hm y).between (hm z) h₀ (sub_pos.2 h₁) sum, fun x => (hm x).dist_le_of_between h₀ (sub_pos.2 h₁) sum⟩
  have : Nonempty M := ⟨y⟩
  choose! c place close using point
  refine ⟨c, ?_, ?_, .of_dist_eq fun ⟨s, hs⟩ ⟨t, ht⟩ => show dist (c s) (c t) = |s - t| from le_antisymm ?_ ?_⟩
  · exact (dist_eq_zero.1 (place 0 ⟨le_rfl, dist_nonneg⟩).2).symm
  · simpa [eq_comm] using close _ ⟨dist_nonneg, le_rfl⟩ z (between_right y z)
  · simpa only [(place s hs).2] using close t ht _ (place s hs).1
  · simpa only [dist_comm _ y, (place s hs).2, (place t ht).2] using abs_dist_sub_le (c s) (c t) y

/-- Comparison between a point `x` and a point `p` on a segment `yz`. -/
theorem dist_le (h : HasStewartPoints M) {x y z p : M} {x' y' z' p' : UpperHalfPlane} (hp : Between y p z)
    (hp' : Between y' p' z') (yz : dist y' z' = dist y z) (yp : dist y' p' = dist y p) (xy : dist x y ≤ dist x' y')
    (xz : dist x z ≤ dist x' z') : dist x p ≤ dist x' p' := by
  have pz : dist p' z' = dist p z := by unfold Between at hp hp'; linarith
  obtain e | ha := (dist_nonneg (x := y) (y := p)).eq_or_lt
  · rwa [← dist_eq_zero.1 e.symm, ← dist_eq_zero.1 (yp.trans e.symm)]
  obtain e | hb := (dist_nonneg (x := p) (y := z)).eq_or_lt
  · rwa [dist_eq_zero.1 e.symm, dist_eq_zero.1 (pz.trans e.symm)]
  obtain ⟨m, hm⟩ := h y z ha hb hp
  obtain rfl : p = m := by simpa using (hm p).dist_le_of_between ha hb hp hp
  refine (hm x).dist_le ha hb xy xz dist_nonneg ?_
  simpa only [yp, pz] using (stewart_halfPlane hp' (yp ▸ ha) (pz ▸ hb) x').ge

/-- Comparison between two points on the sides of a triangle follows by moving one point at a time. -/
theorem catMinusOne (h : HasStewartPoints M) : CATMinusOne M where
  geodesic := h.geodesic
  thin Δ Δ' c := by
    have zp := h.dist_le (x := Δ.z) (x' := Δ'.z) Δ.p_between Δ'.p_between c.xy c.xp
      (by simpa only [dist_comm] using c.xz.ge) (by simpa only [dist_comm] using c.yz.ge)
    exact h.dist_le Δ.q_between Δ'.q_between c.xz c.xq (by simpa only [dist_comm] using c.xp.ge)
      (by simpa only [dist_comm] using zp)

end HasStewartPoints

/-- For a ball, one need not check that the dividing points lie in it. -/
theorem catMinusOne_ball {o : M} {r : ℝ} (h : ∀ y ∈ ball o r, ∀ z ∈ ball o r, ∀ {a b : ℝ}, 0 < a → 0 < b →
    a + b = dist y z → ∃ m, ∀ x ∈ ball o r, Stewart x y m z a b) : CATMinusOne (ball o r) := by
  refine HasStewartPoints.catMinusOne fun ⟨y, hy⟩ ⟨z, hz⟩ a b ha hb sum => ?_
  obtain ⟨m, hm⟩ := h y hy z hz ha hb sum
  have centre := (hm o (mem_ball_self (dist_nonneg.trans_lt hy))).dist_le_max ha hb
  exact ⟨⟨m, mem_ball'.2 (centre.trans_lt (max_lt (mem_ball'.1 hy) (mem_ball'.1 hz)))⟩, fun x => hm x x.2⟩

end HyperbolicNonsofic

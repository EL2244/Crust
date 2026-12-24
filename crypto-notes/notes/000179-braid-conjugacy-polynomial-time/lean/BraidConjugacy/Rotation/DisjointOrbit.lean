import BraidConjugacy.Rotation.Lasso
import BraidConjugacy.Rotation.Quotient

/-!
# A loop that misses its images under a rotation

Project any simple loop `a` to the quotient by the rotation, and take a lasso there. Upstairs the lasso is a closest
return of `a` to one of its images, and it is disjoint from its own images. So a short list is sure to contain such a
loop. This replaces the convex optimization of the paper's Appendix C.
-/

noncomputable section

namespace BraidConjugacy.Rotation

section Least

variable {G : Type*} [Group G] [LinearOrder G] [CircularGroup G] {b x y : G}

theorem mul_least_le (least : ∀ x, 1 < x → b ≤ x) (h : x < y) : x * b ≤ y :=
  le_of_not_gt fun k => not_cyc_mul_least least x y (.inl ⟨h, k⟩)

theorem lt_mul_least (one_lt : 1 < b) (least : ∀ x, 1 < x → b ≤ x) (h : x * b ≠ 1) : x < x * b :=
  lt_of_le_of_ne
    (le_of_not_gt fun k => not_cyc_mul_least least x 1 (.inr (.inl ⟨(CircularGroup.one_le _).lt_of_ne' h, k⟩)))
    (by simpa using one_lt.ne')

theorem mul_le_of_apart (one_lt : 1 < b) (h : Apart x y) (k : b < x) : b * y ≤ x :=
  le_of_not_gt fun l => h b (cross_one_iff.2 (.inl ⟨one_lt, k, l⟩))

theorem lt_inv_least (one_lt : 1 < b) (least : ∀ x, 1 < x → b ≤ x) (h : x ≠ b⁻¹) : x < b⁻¹ :=
  lt_of_le_of_ne (le_of_not_gt fun k => not_cyc_mul_least least b⁻¹ x <| by
    rw [inv_mul_cancel]
    exact .inr (.inr ⟨(CircularGroup.one_le _).lt_of_ne' (inv_ne_one.2 one_lt.ne'), k⟩)) h

/-- The right-hand end of a simple loop can slide to the right along the boundary. -/
theorem simple_slide (one_lt : 1 < b) (least : ∀ x, 1 < x → b ≤ x) (h : Simple (x * b)) (ne : x * b ≠ 1)
    (le : x * b ≤ (x * b)⁻¹) : Simple x := Classical.byContradiction fun k => by
  obtain ⟨z, h₁, h₂, h₃⟩ := exists_left_crossing k
  have h₂ := h₂.trans (lt_mul_least one_lt least ne)
  refine h z (cross_one_iff.2 (.inl ⟨h₁, h₂, ?_⟩))
  rw [← mul_assoc]
  refine (mul_least_le least h₃).trans_lt (lt_mul_least one_lt least fun e => ?_)
  rw [mul_assoc] at e
  exact (h₂.trans_le le).ne (eq_inv_of_mul_eq_one_left e)

end Least

namespace Turn

variable {K H : Type*} [Group K] [Group H] [LinearOrder H] [CircularGroup H] [MulDistribMulAction K H]
  (T : Turn K H) {a : H}

/-- The loop is neither trivial nor the boundary. -/
def Inner (a : H) : Prop := a ≠ 1 ∧ a ≠ T.b ∧ a ≠ T.b⁻¹

/-- The images of the loop under the rotation are pairwise disjoint. -/
def DisjointOrbit (u : H) : Prop := ∀ j < T.q, Apart u (T.δ ^ j • u)

theorem one_lt_step : 1 < T.step :=
  (CircularGroup.one_le _).lt_of_ne' (by simpa using (not_cyc_mul_step (T := T) 1 1).2)

theorem step_least (x : Path T) (h : 1 < x) : T.step ≤ x :=
  le_of_not_gt fun k => (not_cyc_mul_step 1 x).1 (.inl ⟨h, by rwa [one_mul]⟩)

variable {T}

omit [CircularGroup H] in
theorem Inner.inv (h : T.Inner a) : T.Inner a⁻¹ :=
  ⟨inv_ne_one.2 h.1, fun e => h.2.2 (inv_eq_iff_eq_inv.1 e), fun e => h.2.1 (inv_injective e)⟩

theorem Inner.boundary_lt (h : T.Inner a) : T.b < a :=
  (T.least a ((CircularGroup.one_le a).lt_of_ne' h.1)).lt_of_ne' h.2.1

/-- The rotation turns every inner simple loop to the left. -/
theorem Inner.strictAnti (h : T.Inner a) (simple : Simple a) : StrictAnti fun k : ℕ => T.δ ^ k • a := by
  have pow := T.strictMono_pow
  suffices T.δ • a < a from strictAnti_nat_of_succ_lt fun k => by simpa only [pow_succ, mul_smul] using pow k this
  refine lt_of_not_ge fun k => ?_
  have up : Monotone fun k : ℕ => T.δ ^ k • a :=
    monotone_nat_of_le_succ fun j => by simpa only [pow_succ, mul_smul] using (pow j).monotone k
  have h₁ : a ≤ T.b * a * T.b⁻¹ := by simpa [T.pow_smul] using up (Nat.zero_le T.q)
  have h₂ := lt_mul_least (x := T.b * a * T.b⁻¹) T.one_lt T.least
  rw [inv_mul_cancel_right] at h₂
  exact not_lt_of_ge (mul_le_of_apart T.one_lt simple h.boundary_lt)
    (h₁.trans_lt (h₂ fun e => h.2.2 (eq_inv_of_mul_eq_one_right e)))

theorem apart_of_simple {y : Path T} (h : Simple y) {j : ℕ} (hj : j + y.mark < T.q) : Apart y.loop (T.δ ^ j • y.loop) :=
  fun z c => h ⟨z, j, by omega⟩ (cross_of_cross_loop (by rwa [T.mul_of_lt ⟨z, j, _⟩ y hj, loop_one]))

/-- In the plane, a simple path of the quotient joins equal or adjacent marks, and its loop has a disjoint orbit. -/
theorem disjointOrbit_of_simple (planar : ∀ x z : H, Simple x → Apart x z → ¬ Cross x x⁻¹ z z⁻¹) {y : Path T}
    (h : Simple y) (inner : T.Inner y.loop) (le : y ≤ y⁻¹) : T.DisjointOrbit y.loop := by
  obtain ⟨u, _ | k, hk⟩ := y
  · exact fun j hj => apart_of_simple h (j := j) hj
  have e : (⟨u, k, by omega⟩ : Path T) * T.step = ⟨u, k + 1, hk⟩ := by simp [← T.path_of_lt, step, path_mul]
  have slid : Simple (⟨u, k, by omega⟩ : Path T) := simple_slide T.one_lt_step T.step_least (by rwa [e])
    (by rw [e]; exact fun i => inner.1 (by rw [i, loop_one])) (by rwa [e])
  obtain _ | k := k
  · exact fun j hj => apart_of_simple slid (j := j) hj
  exfalso
  change T.Inner u at inner
  have simple : Simple u := by simpa [Simple] using apart_of_simple slid (j := 0) (by simp; omega)
  have anti := inner.strictAnti simple
  have h₁ : T.δ • u < u := by simpa using anti Nat.one_pos
  have h₂ : (T.δ • u)⁻¹ < u⁻¹ := by simpa [smul_inv'] using inner.inv.strictAnti simple.inv Nat.one_pos
  -- The two ends of a simple path are at most one step apart. So `u⁻¹` lies to the left of `δ • u`.
  have ends := mul_le_of_apart T.one_lt_step (Apart.inv_right h) <|
    (T.step_least (T.ofLoop T.b) (lt_iff.2 (.inl (by simpa [ofLoop] using T.one_lt)))).trans_lt
      (lt_iff.2 (.inl inner.boundary_lt))
  obtain ⟨v, hv⟩ : ∃ v, T.δ ^ (k + 1) • v * T.b = u⁻¹ :=
    ⟨(T.δ ^ (k + 1))⁻¹ • (u⁻¹ * T.b⁻¹), by simp only [smul_inv_smul, inv_mul_cancel_right]⟩
  have e : T.step * (⟨u, k + 1 + 1, hk⟩ : Path T)⁻¹ = ⟨v, T.q - (k + 1), by omega⟩ := by
    have : v * T.δ ^ (T.q - (k + 1)) • u * T.b = 1 := by
      refine MulAction.injective (T.δ ^ (k + 1)) ?_
      have fix : T.δ ^ (k + 1) • T.b = T.b := by simpa only [zpow_natCast, zpow_one] using T.zpow_smul_b (k + 1 : ℕ) 1
      simp only [smul_mul', smul_smul, ← pow_add, show k + 1 + (T.q - (k + 1)) = T.q by omega, T.pow_smul, fix,
        ← mul_assoc, hv]
      simp
    rw [mul_inv_eq_iff_eq_mul, ← T.path_of_lt, ← T.path_of_lt, path_mul,
      show ((T.q - (k + 1) : ℕ) : ℤ) + (k + 1 + 1 : ℕ) = 1 + T.q * 1 by omega, path_add_mul, zpow_natCast,
      zpow_one, this, step]
  have vu : v ≤ u := le_of_not_gt fun i => not_lt_of_ge (e ▸ ends) (lt_iff.2 (.inl i))
  have h₃ : T.δ ^ (k + 1) • v ≤ T.δ • u := by
    simpa using ((T.strictMono_pow (k + 1)).monotone vu).trans (anti.antitone (Nat.le_add_left 1 k))
  have h₃ : u⁻¹ ≤ T.δ • u := hv ▸ mul_least_le T.least (h₃.lt_of_ne fun i => by
    have i : T.δ • u = u⁻¹ * T.b⁻¹ := eq_mul_inv_of_mul_eq (i ▸ hv)
    refine (anti (show 2 < T.q by omega)).ne ?_
    simp only [T.pow_smul, pow_two, mul_smul, i, smul_mul', smul_inv', T.smul_b, mul_inv_rev, inv_inv])
  have h₃ := h₃.lt_of_ne fun i => by rw [← i, inv_inv] at h₂; exact lt_asymm h₂ (i ▸ h₁)
  refine planar u (T.δ • u) simple (by simpa using apart_of_simple slid (j := 1) (by simp; omega)) ?_
  by_picture [h₁, h₃, h₂]

/-- A simple loop does not cross its images next to the boundary. -/
theorem Inner.notMem_crossings (h : T.Inner a) (simple : Simple a) (y : Path T) (hy : ¬ T.Inner y.loop) :
    y ∉ crossings (T.ofLoop a) (T.ofLoop a) := by
  have h₁ : T.step * T.ofLoop a < T.ofLoop a := by
    have e : T.step * T.ofLoop a = T.ofLoop (T.δ • a) * T.step := by simp [step, ofLoop_eq, path_mul]
    refine lt_of_le_of_ne (e ▸ mul_least_le T.step_least (lt_iff.2 (.inl ?_))) (by simpa using T.one_lt_step.ne')
    simpa [ofLoop] using h.strictAnti simple Nat.one_pos
  have h₂ : T.ofLoop a < T.step⁻¹ := lt_inv_least T.one_lt_step T.step_least fun e =>
    have k : T.ofLoop a < T.ofLoop T.b⁻¹ := lt_iff.2 (.inl (lt_inv_least T.one_lt T.least h.2.2))
    lt_asymm k (e ▸ lt_inv_least T.one_lt_step T.step_least (e ▸ k.ne'))
  have down (m : ℕ) : T.step ^ m < T.step ^ m * T.ofLoop a ∧ T.step ^ m * T.ofLoop a ≤ T.ofLoop a := by
    induction m with
    | zero =>
      simpa using lt_iff (x := 1) (y := T.ofLoop a) |>.2 (.inl (by simpa [ofLoop] using T.one_lt.trans h.boundary_lt))
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      refine ⟨mul_lt_mul_of_lt_inv ih.1 (ih.2.trans_lt h₂), ?_⟩
      obtain e | l := ih.2.eq_or_lt
      exacts [by rw [e]; exact h₁.le, ((mul_lt_mul_of_lt_inv l h₂).trans h₁).le]
  have steps (m : ℕ) : T.step ^ m ∉ crossings (T.ofLoop a) (T.ofLoop a) := fun c =>
    (cross_one_iff.1 c).elim (fun k => not_lt_of_ge (down m).2 k.2.2) fun k => lt_asymm (down m).1 (k.2.1.trans k.2.2)
  obtain ⟨k, rfl⟩ : ∃ k, T.path 1 k = y := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, y.loop = T.b ^ m := by
      by_contra k
      exact hy ⟨fun e => k ⟨0, by simpa using e⟩, fun e => k ⟨1, by simpa using e⟩, fun e => k ⟨-1, by simpa using e⟩⟩
    exact ⟨y.mark + T.q * m, by rw [path_add_mul, one_mul, ← hm, path_loop_mark]⟩
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact T.step_pow m ▸ steps m
  · have : (T.path 1 (-m))⁻¹ = T.step ^ m :=
      inv_eq_of_mul_eq_one_right (by simp [step_pow, path_mul, one_eq, ofLoop_eq])
    exact fun c => steps m (this ▸ inv_mem_crossings.2 c)

/-- **One of the closest returns of `a` to its images has a disjoint orbit**, unless `a` itself has. -/
theorem exists_disjointOrbit [Group.FG H] {w : H → ℕ} (hw : IsLength w) (one : w 1 = 0)
    (mul : ∀ x y, w (x * y) ≤ w x + w y)
    (planar : ∀ x z : H, Simple x → Apart x z → ¬ Cross x x⁻¹ z z⁻¹) (h : T.Inner a) (simple : Simple a) :
    ∃ u, ∃ k < T.q, (u = a ∨ u = (T.δ ^ k • a)⁻¹ ∨ u ∈ returns a (T.δ ^ k • a)) ∧ T.Inner u ∧ T.DisjointOrbit u := by
  by_cases s : Simple (T.ofLoop a)
  · exact ⟨a, 0, T.q_pos, .inl rfl, h, fun j hj => apart_of_simple s (j := j) hj⟩
  obtain ⟨W, hW⟩ := T.exists_isLength hw one mul
  obtain ⟨y, ⟨c, sy⟩, le⟩ : ∃ y ∈ returns (T.ofLoop a) (T.ofLoop a), y ≤ y⁻¹ := by
    obtain ⟨y, hy⟩ := hW.exists_lasso s
    obtain le | le := le_total y y⁻¹
    exacts [⟨y, hy, le⟩, ⟨y⁻¹, ⟨inv_mem_crossings.2 hy.1, hy.2.inv⟩, by rwa [inv_inv]⟩]
  have inner : T.Inner y.loop := Classical.byContradiction fun k => h.notMem_crossings simple y k c
  have disjoint := disjointOrbit_of_simple planar sy inner le
  refine ⟨y.loop, y.mark, y.mark_lt, ?_, inner, disjoint⟩
  have e : (y * T.ofLoop a).loop = y.loop * T.δ ^ y.mark • a :=
    congrArg Path.loop (T.mul_of_lt y (T.ofLoop a) y.mark_lt)
  obtain k | k | k | k | k := cross_loop c
  · rw [e, loop_one] at k
    exact .inr (.inr ⟨k, by simpa [Simple] using disjoint 0 T.q_pos⟩)
  · exact absurd (k.trans T.loop_one) inner.1
  · exact .inl k
  · rw [e, loop_one] at k
    exact .inr (.inl (eq_inv_of_mul_eq_one_left k))
  · refine absurd ?_ (h.inv.notMem_crossings simple.inv (T.ofLoop a⁻¹ * (y * T.ofLoop a)) fun i => i.1 ?_)
    · have c := Cross.mul c (T.ofLoop a)⁻¹
      rw [show T.ofLoop a⁻¹ = (T.ofLoop a)⁻¹ from map_inv T.ofLoopHom a]
      simp only [crossings, Set.mem_ofPred_eq, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel] at c ⊢
      by_picture [c]
    · rw [ofLoop_mul]
      exact inv_mul_eq_one.2 k.symm

end Turn

end BraidConjugacy.Rotation

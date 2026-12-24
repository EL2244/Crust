import Mathlib

/-!
# Separation of convex sets in finite dimension

The sets need not be open or closed, as they must be in Mathlib's `geometric_hahn_banach_*`.

Everything follows from the theorem of Fan, Glicksberg and Hoffman: if finitely many convex functions are nowhere all
negative, then some convex combination of them is nowhere negative. It needs no topology.
-/

open Finset

variable {X κ n : Type*}

/-- Ky Fan's weak form of convexity: every mixture of two points of `C` is matched, in all the functions `f j` at once,
by a point of `C`. Convex functions on a convex set have this property. -/
def ConvexLike (C : Set X) (f : κ → X → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∃ z ∈ C, ∀ j, f j z ≤ a * f j x + b * f j y

theorem ConvexLike.of_convexOn [AddCommMonoid X] [SMul ℝ X] {C : Set X} {f : κ → X → ℝ}
    (h : ∀ j, ConvexOn ℝ C (f j)) : ConvexLike C f := fun x hx y hy a b ha hb e => by
  rcases isEmpty_or_nonempty κ with empty | ⟨⟨j⟩⟩
  · exact ⟨x, hx, empty.elim⟩
  · exact ⟨_, (h j).1 hx hy ha hb e, fun j => (h j).2 hx hy ha hb e⟩

private theorem mix_neg {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) (hu : u < 0) (hv : v < 0) :
    a * u + b * v < 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at e
    simpa [e] using hv
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv.le)

/-- The case of two functions. -/
private theorem exists_combination_two {C : Set X} {f g : X → ℝ}
    (mix : ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ z ∈ C, f z ≤ a * f x + b * f y ∧ g z ≤ a * g x + b * g y)
    (h : ∀ x ∈ C, f x < 0 → 0 ≤ g x) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ x ∈ C, 0 ≤ t * f x + (1 - t) * g x := by
  have h' (y) (hy : y ∈ C) (neg : g y < 0) : 0 ≤ f y := not_lt.1 fun lt => neg.not_ge (h y hy lt)
  -- a point where `g` is negative bounds `t` from below, and one where `f` is negative bounds it from above
  let L : Set ℝ := {t | t = 0 ∨ ∃ y ∈ C, g y < 0 ∧ t = -g y / (f y - g y)}
  have le_one : ∀ t ∈ L, t ≤ 1 := by
    rintro t (rfl | ⟨y, hy, neg, rfl⟩)
    · exact zero_le_one
    · have := h' y hy neg
      exact (div_le_one (by linarith)).2 (by linarith)
  have le_upper (x) (hx : x ∈ C) (fx : f x < 0) : ∀ t ∈ L, t ≤ g x / (g x - f x) := by
    have gx := h x hx fx
    have px : 0 < g x - f x := by linarith
    rintro t (rfl | ⟨y, hy, gy, rfl⟩)
    · exact div_nonneg gx px.le
    have py : 0 < f y - g y := by linarith [h' y hy gy]
    rw [div_le_div_iff₀ py px]
    by_contra! lt
    have pos := add_pos py px
    obtain ⟨z, hz, fz, gz⟩ := mix x hx y hy _ _ (div_nonneg py.le pos.le) (div_nonneg px.le pos.le)
      (by rw [← add_div, div_self pos.ne'])
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at fz gz
    exact (gz.trans_lt (div_neg_of_neg_of_pos (by linarith) pos)).not_ge
      (h z hz (fz.trans_lt (div_neg_of_neg_of_pos (by linarith) pos)))
  have zero : (0 : ℝ) ∈ L := Or.inl rfl
  have t0 : 0 ≤ sSup L := le_csSup ⟨1, le_one⟩ zero
  have t1 : sSup L ≤ 1 := csSup_le ⟨0, zero⟩ le_one
  refine ⟨sSup L, t0, t1, fun x hx => ?_⟩
  rcases lt_or_ge (f x) 0 with fx | fx
  · have := csSup_le ⟨0, zero⟩ (le_upper x hx fx)
    rw [le_div_iff₀ (by linarith [h x hx fx])] at this
    linarith
  rcases lt_or_ge (g x) 0 with gx | gx
  · have : -g x / (f x - g x) ≤ sSup L := le_csSup ⟨1, le_one⟩ (Or.inr ⟨x, hx, gx, rfl⟩)
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  · exact add_nonneg (mul_nonneg t0 fx) (mul_nonneg (sub_nonneg.2 t1) gx)

private theorem exists_combination {f : κ → X → ℝ} {s : Finset κ} (hs : s.Nonempty) {C : Set X} (mix : ConvexLike C f)
    (h : ∀ x ∈ C, ∃ j ∈ s, 0 ≤ f j x) :
    ∃ q : κ → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j ∈ s, q j = 1 ∧ ∀ x ∈ C, 0 ≤ ∑ j ∈ s, q j * f j x := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing C with
  | singleton k => exact ⟨fun _ => 1, fun _ => zero_le_one, by simp, by simpa using h⟩
  | cons k s hk hs ih =>
    obtain ⟨q, q0, q1, hq⟩ := @ih {x | x ∈ C ∧ f k x < 0}
      (fun x hx y hy a b ha hb e => by
        obtain ⟨z, hz, le⟩ := mix x hx.1 y hy.1 a b ha hb e
        exact ⟨z, ⟨hz, (le k).trans_lt (mix_neg ha hb e hx.2 hy.2)⟩, le⟩)
      (fun x hx => by
        obtain ⟨j, hj, le⟩ := h x hx.1
        exact ⟨j, (mem_cons.1 hj).resolve_left fun e => hx.2.not_ge (e ▸ le), le⟩)
    obtain ⟨t, t0, t1, ht⟩ := exists_combination_two (C := C) (f := f k) (g := fun x => ∑ j ∈ s, q j * f j x)
      (fun x hx y hy a b ha hb e => by
        obtain ⟨z, hz, le⟩ := mix x hx y hy a b ha hb e
        refine ⟨z, hz, le k, ?_⟩
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (le j) (q0 j)).trans_eq (by ring))
      (fun x hx neg => hq x ⟨hx, neg⟩)
    have sum (φ : κ → ℝ) : ∑ j ∈ cons k s hk, (if j = k then t else (1 - t) * q j) * φ j =
        t * φ k + (1 - t) * ∑ j ∈ s, q j * φ j := by
      rw [sum_cons, ite_eq_left rfl, mul_sum]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_of_not_mem hj hk), mul_assoc])
    refine ⟨fun j => if j = k then t else (1 - t) * q j, fun j => ?_, ?_, fun x hx => (ht x hx).trans_eq (sum (f · x)).symm⟩
    · exact ite_nonneg t0 (mul_nonneg (sub_nonneg.2 t1) (q0 j))
    · simpa only [mul_one, q1, add_sub_cancel] using sum fun _ => 1

/-- The theorem of Fan, Glicksberg and Hoffman: if at each point of `C` one of the functions is at least `v`, then one
convex combination of them is at least `v` on all of `C`. -/
theorem ConvexLike.exists_weights [Fintype κ] [Nonempty κ] {C : Set X} {f : κ → X → ℝ} (mix : ConvexLike C f) {v : ℝ}
    (h : ∀ x ∈ C, ∃ j, v ≤ f j x) : ∃ q : κ → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ ∀ x ∈ C, v ≤ ∑ j, q j * f j x := by
  obtain ⟨q, q0, q1, hq⟩ := exists_combination (f := fun j x => f j x - v) (C := C) univ_nonempty
    (fun x hx y hy a b ha hb e => by
      obtain ⟨z, hz, le⟩ := mix x hx y hy a b ha hb e
      refine ⟨z, hz, fun j => ?_⟩
      have : (a + b) * v = v := by rw [e, one_mul]
      show f j z - v ≤ a * (f j x - v) + b * (f j y - v)
      linarith [le j])
    (by simpa using h)
  exact ⟨q, q0, q1, by simpa only [mul_sub, sum_sub_distrib, ← sum_mul, q1, one_mul, sub_nonneg] using hq⟩

variable [Fintype n] {C D : Set (n → ℝ)}

/-- A convex set that misses the open orthant below `(v, …, v)` is separated from it by a probability vector. -/
theorem Convex.separate_orthant [Nonempty n] (hC : Convex ℝ C) {v : ℝ} (h : ∀ x ∈ C, ∃ j, v ≤ x j) :
    ∃ q : n → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ ∀ x ∈ C, v ≤ q ⬝ᵥ x :=
  ConvexLike.exists_weights (f := fun j (x : n → ℝ) => x j)
    (fun _ hx _ hy _ _ ha hb e => ⟨_, hC hx hy ha hb e, fun _ => le_rfl⟩) h

/-- If every point of a convex set differs from `b` by at least `ε` in some coordinate, then a vector of `ℓ¹` norm at
most 1 separates them with margin `ε`. -/
theorem Convex.separate_margin (hC : Convex ℝ C) {b : n → ℝ} {ε : ℝ} (h : ∀ x ∈ C, ∃ j, ε ≤ |x j - b j|) :
    ∃ w : n → ℝ, ∑ j, |w j| ≤ 1 ∧ ∀ x ∈ C, w ⬝ᵥ b + ε ≤ w ⬝ᵥ x := by
  rcases isEmpty_or_nonempty n with empty | _
  · exact ⟨0, by simp, fun x hx => (h x hx).elim empty.elim⟩
  obtain ⟨q, q0, q1, hq⟩ := ConvexLike.exists_weights (C := C) (v := ε)
    (f := fun (k : n × Bool) x => (if k.2 then 1 else -1) * (x k.1 - b k.1))
    (fun x hx y hy s t hs ht e => ⟨_, hC hx hy hs ht e, fun k => le_of_eq (by
      obtain rfl : t = 1 - s := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)⟩)
    (fun x hx => by
      obtain ⟨j, hj⟩ := h x hx
      rcases le_abs.1 hj with le | le
      · exact ⟨(j, true), by simpa using le⟩
      · exact ⟨(j, false), by simpa using le⟩)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at q1 hq
  refine ⟨fun j => q (j, true) - q (j, false), (sum_le_sum fun j _ => ?_).trans q1.le, fun x hx => ?_⟩
  · exact abs_le.2 ⟨by linarith [q0 (j, true)], by linarith [q0 (j, false)]⟩
  · rw [← le_sub_iff_add_le', ← dotProduct_sub]
    refine (hq x hx).trans_eq (sum_congr rfl fun j _ => ?_)
    simp only [Pi.sub_apply, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- A convex set that meets every open orthant contains the origin. -/
private theorem zero_mem_of_orthants (hC : Convex ℝ C)
    (h : ∀ σ : n → ℝ, (∀ j, σ j ≠ 0) → ∃ x ∈ C, ∀ j, σ j * x j < 0) : 0 ∈ C := by
  classical
  have key (s : Finset n) : ∀ σ : n → ℝ, (∀ j, σ j ≠ 0) → ∃ x ∈ C, (∀ j ∈ s, x j = 0) ∧ ∀ j ∉ s, σ j * x j < 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert k s hk ih =>
      intro σ hσ
      have side (c : ℝ) (hc : c ≠ 0) := ih (fun j => if j = k then c else σ j) fun j => by
        by_cases e : j = k <;> simp [e, hc, hσ]
      obtain ⟨x, hx, x0, xn⟩ := side 1 one_ne_zero
      obtain ⟨y, hy, y0, yn⟩ := side (-1) (by norm_num)
      have xk : 0 < -x k := by simpa using xn k hk
      have yk : 0 < y k := by simpa using yn k hk
      have pos := add_pos yk xk
      have ha := div_nonneg yk.le pos.le
      have hb := div_nonneg xk.le pos.le
      have e : y k / (y k + -x k) + -x k / (y k + -x k) = 1 := by rw [← add_div, div_self pos.ne']
      refine ⟨_, hC hx hy ha hb e, (forall_mem_insert _ _ _).2 ⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩
      all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · ring
      · simp [x0 j hj, y0 j hj]
      · rw [mem_insert, not_or] at hj
        rw [mul_add, mul_left_comm, mul_left_comm (σ j)]
        exact mix_neg ha hb e (by simpa [hj.1] using xn j hj.2) (by simpa [hj.1] using yn j hj.2)
  obtain ⟨x, hx, x0, -⟩ := key univ (fun _ => 1) fun _ => one_ne_zero
  exact (show x = 0 from funext fun j => x0 j (mem_univ j)) ▸ hx

/-- A nonempty convex set that does not contain the origin lies on one side of a hyperplane through it. -/
theorem Convex.separate_zero (hC : Convex ℝ C) (ne : C.Nonempty) (h : 0 ∉ C) :
    ∃ w : n → ℝ, w ≠ 0 ∧ ∀ x ∈ C, 0 ≤ w ⬝ᵥ x := by
  have := mt (zero_mem_of_orthants hC) h
  push Not at this
  obtain ⟨σ, hσ, miss⟩ := this
  have : Nonempty n := ne.elim fun x hx => (miss x hx).elim fun j _ => ⟨j⟩
  obtain ⟨q, -, q1, hq⟩ := ConvexLike.exists_weights (C := C) (f := fun j x => σ j * x j)
    (fun x hx y hy s t hs ht e => ⟨_, hC hx hy hs ht e, fun k => le_of_eq (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)⟩) miss
  refine ⟨fun j => q j * σ j, fun e => ?_, by simpa only [dotProduct, mul_assoc] using hq⟩
  rw [sum_eq_zero fun j _ => (mul_eq_zero.1 (congrFun e j)).resolve_right (hσ j)] at q1
  exact zero_ne_one q1

/-- The separating hyperplane theorem for two disjoint nonempty convex sets. -/
theorem Convex.separate (hC : Convex ℝ C) (hD : Convex ℝ D) (neC : C.Nonempty) (neD : D.Nonempty) (h : Disjoint C D) :
    ∃ (w : n → ℝ) (c : ℝ), w ≠ 0 ∧ (∀ x ∈ C, w ⬝ᵥ x ≤ c) ∧ ∀ y ∈ D, c ≤ w ⬝ᵥ y := by
  obtain ⟨x₀, hx₀⟩ := neC
  obtain ⟨y₀, hy₀⟩ := neD
  obtain ⟨w, ne, hw⟩ := Convex.separate_zero (C := {z | ∃ x ∈ C, ∃ y ∈ D, z = y - x})
    (by
      rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩ a b ha hb e
      exact ⟨_, hC hx hx' ha hb e, _, hD hy hy' ha hb e, by rw [smul_sub, smul_sub, sub_add_sub_comm]⟩)
    ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩
    (fun ⟨x, hx, y, hy, e⟩ => Set.disjoint_left.1 h hx (sub_eq_zero.1 e.symm ▸ hy))
  have le (y) (hy : y ∈ D) : ∀ t ∈ (w ⬝ᵥ ·) '' C, t ≤ w ⬝ᵥ y := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [dotProduct_sub, sub_nonneg] using hw _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨w, sSup ((w ⬝ᵥ ·) '' C), ne, fun x hx => le_csSup ⟨_, le y₀ hy₀⟩ ⟨x, hx, rfl⟩,
    fun y hy => csSup_le ⟨_, x₀, hx₀, rfl⟩ (le y hy)⟩

/-- A point outside a closed convex set is strictly separated from it. -/
theorem Convex.separate_closed (hC : Convex ℝ C) (closed : IsClosed C) {b : n → ℝ} (h : b ∉ C) :
    ∃ (w : n → ℝ) (c : ℝ), w ⬝ᵥ b < c ∧ ∀ x ∈ C, c ≤ w ⬝ᵥ x := by
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.1 closed.isOpen_compl b h
  obtain ⟨w, -, hw⟩ := hC.separate_margin (b := b) (ε := ε) fun x hx => by
    by_contra! near
    exact ball (Metric.mem_ball.2 ((dist_pi_lt_iff pos).2 near)) hx
  exact ⟨w, _, lt_add_of_pos_right _ pos, hw⟩

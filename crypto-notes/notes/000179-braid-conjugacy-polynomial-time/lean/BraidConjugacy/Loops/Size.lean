import BraidConjugacy.Loops.Tree

/-!
# How the size of a loop grows

A generator of the braid group adds a constant to the size of a loop. Pasting two loops together at a crossing adds
little more than the winding number of the result, because each of the two pieces begins at the base point.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {H H' k : ℕ} {m r s u x y : F} {v w : Word}

@[simp] theorem winding_nil : winding [] = 0 := by rfl

theorem winding_cons (l : Letter) (w : Word) : winding (l :: w) = cond l.2 1 (-1) + winding w := by simp [winding]

@[simp] theorem winding_append (v w : Word) : winding (v ++ w) = winding v + winding w := by simp [winding]

theorem abs_winding_le (w : Word) : |winding w| ≤ w.length := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [abs_le] at ih ⊢
    obtain ⟨i, _ | _⟩ := l <;> simp only [winding_cons, Bool.cond_true, Bool.cond_false, List.length_cons] <;> omega

/-- The total winding number of a loop around the pegs. -/
def wind (x : F) : ℤ := winding x.toWord

@[simp] theorem wind_mk (w : Word) : wind (mk w) = winding w := by
  have step (v w : Word) (h : Red.Step v w) : winding v = winding w := by
    rcases h with @⟨u, v, i, _ | _⟩ <;> simp [winding_cons]
  exact congrArg (Quot.lift winding step) (mk_toWord (x := mk w))

@[simp] theorem wind_one : wind 1 = 0 := by rfl

@[simp] theorem wind_of (i : ℕ) : wind (of i) = 1 := by simp [wind, winding]

@[simp] theorem wind_mul (x y : F) : wind (x * y) = wind x + wind y := by
  rw [← mk_toWord (x := x), ← mk_toWord (x := y), mul_mk, wind_mk, wind_mk, wind_mk, winding_append]

@[simp] theorem wind_inv (x : F) : wind x⁻¹ = -wind x := by
  have := wind_mul x⁻¹ x
  rw [inv_mul_cancel, wind_one] at this
  omega

@[simp] theorem wind_around (lo hi : ℕ) : wind (around lo hi) = (hi - lo : ℕ) := by
  rw [around, wind_mk, aroundWord]
  generalize hi - lo = k
  induction k generalizing lo with
  | zero => simp
  | succ k ih => simp [List.range'_succ, winding_cons, ih, add_comm]

theorem mk_letter (l : Letter) : (mk [l] : F) = cond l.2 (of l.1) (of l.1)⁻¹ := by obtain ⟨i, _ | _⟩ := l <;> rfl

/-- Braids preserve the winding number. -/
@[simp] theorem wind_smul (β : Braid) (x : F) : wind (β • x) = wind x := by
  have one (i : ℕ) (x : F) : wind (σ i • x) = wind x := by
    have (j : ℕ) : wind (σ i • of j) = 1 := by rw [σ_smul_of]; split_ifs <;> simp
    induction x using letter_induction with
    | one => simp
    | cons l x _ ih => rw [mk_letter]; cases l.2 <;> simp [smul_mul', smul_inv', ih, this]
  obtain ⟨w, rfl⟩ := braid_surjective β
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l <;> rw [braid_cons, mul_smul, ← ih]
    · rw [← one i, Bool.cond_false, smul_inv_smul]
    · exact one ..

theorem small_iff : Small H x ↔ x.norm ≤ 2 ^ H ∧ ∀ m, Between 1 m x → |wind m| ≤ H :=
  ⟨fun h => ⟨h.1, fun _ hm => h.2 _ (between_one_iff.1 hm)⟩,
    fun h => ⟨h.1, fun p hp => wind_mk p ▸ h.2 _ (between_of_prefix hp)⟩⟩

theorem Small.abs_wind_le (h : Small H x) (hm : Between 1 m x) : |wind m| ≤ H := (small_iff.1 h).2 m hm

/-- The winding numbers along a chord that is a lift of a small loop. -/
theorem Small.abs_wind_sub_le (h : Small H x) (hm : Between u m (u * x)) : |wind m - wind u| ≤ H := by
  rw [← between_mul_left u⁻¹, inv_mul_cancel, inv_mul_cancel_left] at hm
  simpa [neg_add_eq_sub] using h.abs_wind_le hm

theorem Small.mono (h : Small H x) (le : H ≤ H') : Small H' x :=
  ⟨h.1.trans (Nat.pow_le_pow_right Nat.two_pos le), fun p hp => (h.2 p hp).trans (by exact_mod_cast le)⟩

theorem small_norm (x : F) : Small x.norm x :=
  ⟨Nat.lt_two_pow_self.le, fun p hp => (abs_winding_le p).trans (by exact_mod_cast hp.length_le)⟩

theorem small_mk (w : Word) : Small w.length (mk w) := (small_norm _).mono norm_mk_le

theorem Small.of_prefix (h : Small H x) (hw : w <+: x.toWord) : Small H (FreeGroup.mk w) := by
  have word : (FreeGroup.mk w : F).toWord = w := let ⟨_, e⟩ := hw; (toWord_of_eq_append e.symm).1
  exact ⟨norm_mk_le.trans (hw.length_le.trans h.1), fun p hp => h.2 p ((word ▸ hp).trans hw)⟩

theorem Small.inv (h : Small H x) (hk : |wind x| ≤ k) : Small (H + k) x⁻¹ := by
  refine small_iff.2 ⟨by simpa using (h.mono (Nat.le_add_right H k)).1, fun m hm => ?_⟩
  have := h.abs_wind_sub_le (u := x⁻¹) (m := m) (by simpa using hm.symm)
  simp only [abs_le, wind_inv] at *
  omega

theorem Small.norm_mul_le (hx : x.norm ≤ 2 ^ H) (hy : y.norm ≤ 2 ^ H) : (x * y).norm ≤ 2 ^ (H + k + 1) := by
  have := FreeGroup.norm_mul_le x y
  have := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right H k)
  rw [pow_succ]
  omega

theorem Small.mul (hx : Small H x) (hy : Small H y) (hk : |wind x| ≤ k) : Small (H + k + 1) (x * y) := by
  refine small_iff.2 ⟨Small.norm_mul_le hx.1 hy.1, fun m hm => ?_⟩
  have := (hm.or x).imp hx.abs_wind_le hy.abs_wind_sub_le
  simp only [abs_le] at *
  omega

theorem Small.mul_inv (hx : Small H x) (hy : Small H y) (hk : |wind (x * y⁻¹)| ≤ k) :
    Small (H + k + 1) (x * y⁻¹) := by
  refine small_iff.2 ⟨Small.norm_mul_le hx.1 (by simpa using hy.1), fun m hm => ?_⟩
  have := (hm.or x).imp hx.abs_wind_le fun h => hy.abs_wind_sub_le (u := x * y⁻¹) (m := m) (by simpa using h.symm)
  simp only [abs_le] at *
  omega

/-- Cutting and pasting at a crossing increases the size by a summand only. -/
theorem Small.of_mem_crossings (hr : Small H r) (hs : Small H s) (h : u ∈ crossings r s) (hk : |wind u| ≤ k) :
    Small (H + k + 1) u := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_prefixes_of_mem_crossings h
  exact (hr.of_prefix hp).mul_inv (hs.of_prefix hq) hk

/-- A braid that takes each generator to a word of at most `k` letters adds at most `k` to the size. -/
theorem Small.smul_of_short {β : Braid} (h : Small H x) (short : ∀ i, (β • of i : F).norm ≤ k) :
    Small (H + k) (β • x) := by
  have letter (l : Letter) : (β • FreeGroup.mk [l] : F).norm ≤ k := by
    rw [mk_letter]
    cases l.2 <;> simp [smul_inv', short]
  have length (x : F) : (β • x).norm ≤ x.norm * k := by
    induction x using letter_induction with
    | one => simp
    | cons l x hl ih =>
      rw [smul_mul', show (FreeGroup.mk [l] * x).norm = x.norm + 1 from congrArg List.length (toWord_letter_mul hl)]
      nlinarith [FreeGroup.norm_mul_le (β • FreeGroup.mk [l] : F) (β • x), letter l]
  -- Every vertex on the way to `β • x` lies on the image of some letter of `x`.
  have near (x m : F) (hm : Between 1 m (β • x)) : ∃ p, p <+: x.toWord ∧ |wind m - winding p| ≤ k := by
    induction x using letter_induction generalizing m with
    | one => exact ⟨[], by simp, by simp [show m = 1 by simpa [between_one_iff] using hm]⟩
    | cons l x hl ih =>
      rcases hm.or (β • FreeGroup.mk [l]) with hm | hm
      · exact ⟨[], by simp, by simpa using ((small_norm _).mono (letter l)).abs_wind_le hm⟩
      · rw [smul_mul', ← between_mul_left (β • FreeGroup.mk [l])⁻¹, inv_mul_cancel, inv_mul_cancel_left] at hm
        obtain ⟨p, hp, le⟩ := ih _ hm
        refine ⟨[l] ++ p, by simpa [toWord_letter_mul hl], ?_⟩
        simp only [wind_mul, wind_inv, wind_smul, wind_mk, winding_append, abs_le] at le ⊢
        omega
  refine small_iff.2 ⟨(length x).trans (pow_add 2 H k ▸ Nat.mul_le_mul h.1 Nat.lt_two_pow_self.le), fun m hm => ?_⟩
  obtain ⟨p, hp, le⟩ := near x m hm
  have := h.2 p hp
  rw [abs_le] at *
  omega

/-- **Each letter of a braid word adds at most `3` to the size of a loop.** -/
theorem Small.smul (h : Small H x) (w : Word) : Small (H + 3 * w.length) (braid w • x) := by
  induction w with
  | nil => simpa using h
  | cons l w ih =>
    rw [braid_cons, mul_smul]
    refine (ih.smul_of_short (k := 3) fun j => ?_).mono (by rw [List.length_cons]; omega)
    obtain ⟨i, _ | _⟩ := l
    · rw [Bool.cond_false, σ_inv_smul_of]
      split_ifs
      exacts [by simp, norm_mk_le (L₁ := [(i + 1, false), (i, true), (i + 1, true)]), by simp]
    · rw [Bool.cond_true, σ_smul_of]
      split_ifs
      exacts [norm_mk_le (L₁ := [(i, true), (i + 1, true), (i, false)]), by simp, by simp]

theorem small_loop (c : LoopCode) : Small (c.2.length + 3 * c.1.length) (loop c) := (small_mk c.2).smul c.1

end BraidConjugacy

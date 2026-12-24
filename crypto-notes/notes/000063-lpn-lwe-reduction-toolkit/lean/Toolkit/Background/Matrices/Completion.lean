import Toolkit.Background.Matrices.LocalRings
/-! Completing a matrix to a uniform invertible one, and the probability that a uniform matrix is not onto. -/

namespace Toolkit.Completion
noncomputable section
open Classical Law Matrix

/-- Draw `t + 1` times from `μ` and keep the first draw that is `ok` (the last if none is). -/
def retry {α : Type} (μ : Law α) (ok : α → Prop) : ℕ → Law α
  | 0 => μ
  | t + 1 => do
    let x ← μ
    let y ← retry μ ok t
    pure (if ok x then x else y)

theorem ex_retry {α : Type} (μ : Law α) (ok : α → Prop) (f : α → ℝ) (hf : ∀ x, ¬ ok x → f x = 0) (t : ℕ) :
    μ.pr ok * (retry μ ok t).ex f = (1 - (1 - μ.pr ok) ^ (t + 1)) * μ.ex f := by
  induction t with
  | zero => simp [retry]
  | succ t ih =>
    have : (retry μ ok (t + 1)).ex f = μ.ex f + (1 - μ.pr ok) * (retry μ ok t).ex f := by
      rw [← pr_not, pr, ← ex_mul_const, ← ex_add, retry, ex_bind']
      exact ex_congr _ fun x => by by_cases h : ok x <;> simp [h, hf]
    rw [this]; linear_combination (1 - μ.pr ok) * ih

variable {R a b m : Type} [CommRing R] [Finite R] [Fintype a] [Fintype b] [Fintype m] [DecidableEq a] [DecidableEq b]
  [DecidableEq m] (ι : a ⊕ b ≃ m)

/-- The rows of `G` above the rows of `H`. -/
def stack (G : Matrix a m R) (H : Matrix b m R) : Matrix m m R :=
  of fun i j => Sum.elim (G · j) (H · j) (ι.symm i)

def top (T : Matrix m m R) : Matrix a m R := T.submatrix (fun i => ι (.inl i)) id

def bot (T : Matrix m m R) : Matrix b m R := T.submatrix (fun i => ι (.inr i)) id

@[simp] theorem top_stack (G : Matrix a m R) (H : Matrix b m R) : top ι (stack ι G H) = G := by
  ext; simp [top, stack]

@[simp] theorem bot_stack (G : Matrix a m R) (H : Matrix b m R) : bot ι (stack ι G H) = H := by
  ext; simp [bot, stack]

@[simp] theorem stack_top_bot (T : Matrix m m R) : stack ι (top ι T) (bot ι T) = T := by
  ext i j; obtain ⟨i | i, rfl⟩ := ι.surjective i <;> simp [top, bot, stack]

theorem stack_mul (G : Matrix a m R) (H : Matrix b m R) (T : Matrix m m R) :
    stack ι G H * T = stack ι (G * T) (H * T) := by
  ext i j; obtain ⟨i | i, rfl⟩ := ι.surjective i <;> simp [stack, Matrix.mul_apply]

theorem ex_stack (F : Matrix m m R → ℝ) :
    ((unif (Matrix a m R)).ex fun G => (unif (Matrix b m R)).ex fun H => F (stack ι G H)) = (unif _).ex F := by
  rw [← ex_unif_pair fun p : Matrix a m R × Matrix b m R => F (stack ι p.1 p.2)]
  exact ex_unif_equiv ⟨fun p : _ × _ => stack ι p.1 p.2, fun T => (top ι T, bot ι T), fun _ =>
    by simp, fun _ => by simp⟩ F

theorem isUnit_stack_one (W : Matrix b m R) :
    IsUnit (stack ι (top ι 1) W).det ↔ IsUnit (W.submatrix id fun j => ι (.inr j)).det := by
  have l : ∀ x i, (stack ι (top ι 1) W *ᵥ x) (ι (.inl i)) = x (ι (.inl i)) := fun x i => by
    simp [stack, top, mulVec, dotProduct, Matrix.one_apply]
  have r : ∀ (x : m → R) i, (∀ j, x (ι (.inl j)) = 0) → (stack ι (top ι 1) W *ᵥ x) (ι (.inr i))
      = ((W.submatrix id fun j => ι (.inr j)) *ᵥ fun j => x (ι (.inr j))) i := fun x i h => by
    simp only [mulVec, dotProduct]
    rw [← ι.sum_comp]; simp [stack, h]
  rw [isUnit_det_iff_ker, isUnit_det_iff_ker]
  constructor
  · intro h y hy
    have := h (fun i => Sum.elim 0 y (ι.symm i)) (funext fun i => by
      obtain ⟨i | i, rfl⟩ := ι.surjective i
      · rw [l]; simp
      · rw [r _ _ (by simp)]; simpa using congrFun hy i)
    exact funext fun j => by simpa using congrFun this (ι (.inr j))
  · intro h x hx
    have h1 : ∀ j, x (ι (.inl j)) = 0 := fun j => (l x j).symm.trans (congrFun hx _)
    have h2 := h (fun j => x (ι (.inr j))) (funext fun i => (r x i h1).symm.trans (congrFun hx _))
    funext i; obtain ⟨i | i, rfl⟩ := ι.surjective i
    exacts [h1 i, congrFun h2 i]

/-- If `G` can be completed at all, uniform rows complete it with a probability that does not depend on `G`. -/
theorem pr_stack {G : Matrix a m R} (h : ∃ H, IsUnit (stack ι G H).det) :
    ((unif (Matrix b m R)).pr fun H => IsUnit (stack ι G H).det) = invertibleFraction R b := by
  obtain ⟨H₀, h⟩ := h
  rw [invertibleFraction, pr, pr, ← ex_unif_mul_unit h,
    ← ex_unif_onto (fun W : Matrix b m R => W.submatrix id fun j => ι (.inr j)) (fun _ _ => rfl)
      fun V => ⟨of fun i j => Sum.elim 0 (V i) (ι.symm j), by ext; simp⟩]
  refine ex_congr _ fun W => ?_
  have : stack ι G (W * stack ι G H₀) = stack ι (top ι 1) W * stack ι G H₀ := by
    rw [stack_mul, top, ← submatrix_eq_one_mul, ← top, top_stack]
  refine if_congr ?_ rfl rfl
  simp only [this, det_mul, IsUnit.mul_iff, h, and_true, isUnit_stack_one]

/-- Try `t + 1` times to complete `G` to an invertible matrix by uniform rows. -/
def complete (t : ℕ) (G : Matrix a m R) : Law (Matrix m m R) :=
  retry ((unif (Matrix b m R)).map (stack ι G)) (fun T => IsUnit T.det) t

theorem ex_complete_mono (t : ℕ) {G : Matrix a m R} {f g : Matrix m m R → ℝ} (h : ∀ T, top ι T = G → f T ≤ g T) :
    (complete ι t G).ex f ≤ (complete ι t G).ex g := by
  unfold complete
  induction t with
  | zero => simp only [retry, ex_map]; exact ex_mono _ fun H => h _ (by simp)
  | succ t ih =>
    simp only [retry, ex_bind', ex_map, ex_pure']
    refine ex_mono _ fun H => ?_
    split_ifs
    exacts [ex_mono _ fun _ => h _ (by simp), ih]

theorem ex_complete_congr (t : ℕ) {G : Matrix a m R} {f g : Matrix m m R → ℝ} (h : ∀ T, top ι T = G → f T = g T) :
    (complete ι t G).ex f = (complete ι t G).ex g :=
  le_antisymm (ex_complete_mono ι t fun T e => (h T e).le) (ex_complete_mono ι t fun T e => (h T e).ge)

variable (R b m) in
/-- The probability that `complete` succeeds on a uniform matrix that lacks `b` rows. -/
def keep (t : ℕ) : ℝ := (1 - (1 - invertibleFraction R b) ^ (t + 1)) * (invertibleFraction R m / invertibleFraction R b)

theorem keep_pos (t : ℕ) : 0 < keep R b m t :=
  mul_pos (sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 invertibleFraction_le_one)
    (sub_lt_self _ invertibleFraction_pos) t.succ_ne_zero))
    (div_pos invertibleFraction_pos invertibleFraction_pos)

/-- On success, the completion of a uniform matrix is a uniform invertible matrix. -/
theorem ex_complete (t : ℕ) (F : Matrix m m R → ℝ) :
    ((unif (Matrix a m R)).ex fun G => (complete ι t G).ex fun T => if IsUnit T.det then F T else 0)
      = keep R b m t * (uniformGL R m).ex F := by
  have hp := (invertibleFraction_pos (R := R) (n := b)).ne'
  have : keep R b m t * (uniformGL R m).ex F
      = (1 - (1 - invertibleFraction R b) ^ (t + 1)) / invertibleFraction R b *
        (invertibleFraction R m * (uniformGL R m).ex F) := by unfold keep; ring
  rw [this, ← ex_uniformGL, ← ex_stack ι, ← ex_const_mul]
  refine ex_congr _ fun G => ?_
  by_cases h : ∃ H, IsUnit (stack ι G H).det
  · have := ex_retry ((unif (Matrix b m R)).map (stack ι G)) (fun T => IsUnit T.det)
      (fun T => if IsUnit T.det then F T else 0) (fun _ h => ite_eq_right h) t
    rw [pr_map, pr_stack ι h, ex_map] at this
    rw [div_mul_eq_mul_div, ← this]
    exact (mul_div_cancel_left₀ _ hp).symm
  · rw [ex_complete_congr ι t (g := fun _ => 0) fun T e => ite_eq_right fun u => h ⟨bot ι T, by rwa [← e, stack_top_bot]⟩]
    simp [not_exists.1 h]

/-- Some rows of a uniform invertible matrix are close to uniform. -/
theorem abs_ex_le_top (F : Matrix a m R → ℝ) (hF : ∀ G, |F G| ≤ 1) :
    |(unif (Matrix a m R)).ex F| ≤ |(uniformGL R m).ex fun T => F (top ι T)| +
      (1 - invertibleFraction R m / invertibleFraction R b) := by
  have hp := invertibleFraction_pos (R := R) (n := b)
  have key : ∀ F : Matrix a m R → ℝ, ((unif _).ex fun G => if ∃ H, IsUnit (stack ι G H).det then F G else 0)
      = invertibleFraction R m / invertibleFraction R b * (uniformGL R m).ex fun T => F (top ι T) := fun F => by
    rw [div_mul_eq_mul_div, eq_div_iff hp.ne', ← ex_uniformGL, ← ex_stack ι, ← ex_mul_const]
    refine ex_congr _ fun G => ?_
    split_ifs with h
    · rw [← pr_stack ι h, pr, ← ex_const_mul]
      exact ex_congr _ fun H => by simp
    · simp [not_exists.1 h]
  have one := key fun _ => 1
  rw [ex_const, mul_one] at one
  have rest : |(unif _).ex F - invertibleFraction R m / invertibleFraction R b * (uniformGL R m).ex fun T => F (top ι T)|
      ≤ 1 - invertibleFraction R m / invertibleFraction R b := by
    rw [← key, ← ex_sub, ← one]
    refine (abs_ex_le _ _).trans (le_of_le_of_eq (ex_mono _ fun G => ?_) 
      ((ex_sub _ (fun _ => 1) fun G => if ∃ H, IsUnit (stack ι G H).det then 1 else 0).trans (by rw [ex_const])))
    split_ifs <;> simp [hF]
  have le := (abs_sub_abs_le_abs_sub _ _).trans rest
  rw [abs_mul, abs_of_pos (div_pos invertibleFraction_pos hp)] at le
  have := mul_nonneg ((abs_nonneg _).trans rest) (abs_nonneg ((uniformGL R m).ex fun T => F (top ι T)))
  linarith

/-- The rows `bot T⁻¹ᵀ`, a basis of the dual of the rows of a uniform `G`, are as good as a uniform matrix. -/
theorem duality (t : ℕ) (F : Matrix b m R → ℝ) (hF : ∀ H, |F H| ≤ 1) :
    |(unif (Matrix b m R)).ex F| ≤
      |(unif (Matrix a m R)).ex fun G => (complete ι t G).ex fun T => if IsUnit T.det then F (bot ι T⁻¹ᵀ) else 0|
        / keep R b m t + (1 - invertibleFraction R m / invertibleFraction R a) := by
  rw [ex_complete, abs_mul, abs_of_pos (keep_pos t), mul_div_cancel_left₀ _ (keep_pos t).ne',
    ex_uniformGL_inv fun T => F (bot ι Tᵀ), ex_uniformGL_transpose fun T => F (bot ι T)]
  exact abs_ex_le_top ((Equiv.sumComm b a).trans ι) F hF

theorem duality_le (t : ℕ) (F : Matrix b m R → ℝ) (h0 : ∀ H, 0 ≤ F H) (h1 : ∀ H, F H ≤ 1) {x : ℝ}
    (hx : ((unif (Matrix a m R)).ex fun G => (complete ι t G).ex fun T =>
      if IsUnit T.det then F (bot ι T⁻¹ᵀ) else 0) ≤ x) :
    (unif (Matrix b m R)).ex F ≤ x / keep R b m t + (1 - invertibleFraction R m / invertibleFraction R a) := by
  refine (le_abs_self _).trans ((duality ι t F fun H => (abs_of_nonneg (h0 H)).le.trans (h1 H)).trans ?_)
  rw [abs_of_nonneg (ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => by split_ifs; exacts [h0 _, le_rfl])]
  exact add_le_add (div_le_div_of_nonneg_right hx (keep_pos t).le) le_rfl

/-- What the blocks of `T` and `T⁻¹ᵀ` satisfy. -/
theorem blocks {T : Matrix m m R} (h : IsUnit T.det) :
    top ι T⁻¹ᵀ * (top ι T)ᵀ = 1 ∧ bot ι T⁻¹ᵀ * (top ι T)ᵀ = 0 ∧ bot ι T⁻¹ᵀ * (bot ι T)ᵀ = 1 ∧
      (top ι T⁻¹ᵀ)ᵀ * top ι T + (bot ι T⁻¹ᵀ)ᵀ * bot ι T = 1 := by
  have e : ∀ i j, ∑ k, T⁻¹ k i * T j k = if i = j then 1 else 0 := fun i j => by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using congrFun (congrFun (mul_nonsing_inv T h) j) i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  iterate 3 simp [top, bot, Matrix.mul_apply, e, Matrix.one_apply]
  rw [← nonsing_inv_mul T h, Matrix.mul_apply, ← ι.sum_comp]
  simp [top, bot, Matrix.mul_apply]

theorem invertibleFraction_div {q : ℕ} (h : LocalWithResidue R q) (hm : Fintype.card a + Fintype.card b = Fintype.card m) :
    invertibleFraction R m / invertibleFraction R b = fullRank q (Fintype.card a) (Fintype.card b) := by
  rw [div_eq_iff invertibleFraction_pos.ne', invertibleFraction_eq h, invertibleFraction_eq h, ← hm, add_comm]
  simp only [fullRank, Finset.prod_range_add, zero_add]
  exact mul_comm _ _

/-- Over a field or `ZMod (p ^ e)`: the additive loss. -/
theorem miss_le {q : ℕ} (h : LocalWithResidue R q) (hm : Fintype.card a + Fintype.card b = Fintype.card m) :
    1 - invertibleFraction R m / invertibleFraction R b ≤ (q : ℝ)⁻¹ ^ Fintype.card b / (q - 1) := by
  rw [invertibleFraction_div h hm]; linarith [le_fullRank h.two_le (Fintype.card a) (Fintype.card b)]

/-- Over a field or `ZMod (p ^ e)`: the success probability tends to 1 with the number of tries. -/
theorem le_keep {q : ℕ} (h : LocalWithResidue R q) (hm : Fintype.card a + Fintype.card b = Fintype.card m) (t : ℕ) :
    1 - (5 / 7) ^ (t + 1) - (q : ℝ)⁻¹ ^ Fintype.card b / (q - 1) ≤ keep R b m t := by
  have h1 := miss_le h hm
  have h0 : 0 ≤ 1 - invertibleFraction R b := sub_nonneg.2 invertibleFraction_le_one
  have h2 : (1 - invertibleFraction R b) ^ (t + 1) ≤ (5 / 7) ^ (t + 1) :=
    pow_le_pow_left₀ h0 (by linarith [two_sevenths_le_invertibleFraction (n := b) h]) _
  have h3 : invertibleFraction R m / invertibleFraction R b ≤ 1 := by
    rw [invertibleFraction_div h hm, ← pr_hasPivots h hm.symm]; exact pr_le_one _ _
  have := mul_nonneg (pow_nonneg h0 (t + 1)) (sub_nonneg.2 h3)
  unfold keep; linarith

end
end Toolkit.Completion

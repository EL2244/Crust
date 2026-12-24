import QuantumEvenMansour.Embedding.GramEstimate

/-! # Homogeneous functions and an approximate Parseval identity

A homogeneous function of degree `t` is a combination of indicators with harmonic coefficients, and its inner products with
the indicators are harmonic too. So the estimate for the Gram matrix compares these inner products with its length. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)

theorem le_of_sq_le_mul {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ a * b) : a ≤ b := by
  by_contra! lt
  nlinarith

variable {X : Type} [Fintype X] {s t : ℕ}

theorem Small.scale_bounds (small : Small X t) : 0 ≤ scale (card X) t - 2 / card X ∧ scale (card X) t + 2 / card X ≤ 2 := by
  have pos := small.card_pos
  have big : 4 * (t : ℝ) + 16 ≤ card X := by exact_mod_cast small.linear
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have lower : -1 ≤ ((t : ℝ) - 1) / card X - 2 / card X := by rw [← sub_div, le_div_iff₀ pos]; linarith
  have upper : ((t : ℝ) - 1) / card X + 2 / card X ≤ 1 := by rw [← add_div, div_le_one pos]; linarith
  unfold scale
  constructor <;> linarith

variable [DecidableEq X] {o : Option (Bool × X)} {I J : Table X} {x : Bool × X} {h : Table X → ℝ} {f : Perm X → ℝ}

theorem sum_ind_insert (hx : ¬Recorded J x) : ∑ y, ind (insert (entry x y) J) = √((card X - #J : ℕ) : ℝ) • ind J := by
  funext P
  have term (y : X) : ind (insert (entry x y) J) P =
      if Shared.Quantum.bothWays P x = y then √((card X - #J : ℕ) : ℝ) * ind J P else 0 := by
    rw [ind, ind, mul_ite, mul_zero, ← ite_and, card_insert_of_notMem (entry_notMem hx y), Nat.descFactorial_succ,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact if_congr ((forall_mem_insert _ _ _).trans (and_congr_left' (has_entry_iff P x y))) rfl rfl
  simp only [Finset.sum_apply, term, sum_ite_eq, mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]

/-- The span of the indicators of the pinned tables with fewer than `t` entries. -/
def below (o : Option (Bool × X)) (t : ℕ) : Submodule ℝ (Perm X → ℝ) :=
  Submodule.span ℝ {u | ∃ I, Pinned o I ∧ #I < t ∧ ind I = u}

theorem ind_mem_below (pinned : Pinned o I) (lt : #I < t) : ind I ∈ below o t := Submodule.subset_span ⟨I, pinned, lt, rfl⟩

theorem ind_mem_of_level (hI : I ∈ level o t) : ind I ∈ below o (t + 1) :=
  ind_mem_below (mem_level.1 hI).2.2 (Nat.lt_succ_of_le (mem_level.1 hI).2.1.le)

theorem below_le {V : Submodule ℝ (Perm X → ℝ)} (mem : ∀ I, Pinned o I → #I < t → ind I ∈ V) : below o t ≤ V :=
  Submodule.span_le.2 fun _ ⟨I, pinned, lt, same⟩ => same ▸ mem I pinned lt

theorem below_mono (o : Option (Bool × X)) (t : ℕ) : below o t ≤ below o (t + 1) :=
  below_le fun _ pinned lt => ind_mem_below pinned (Nat.lt_succ_of_lt lt)

theorem orthogonal_below (zero : ∀ I, Pinned o I → #I < t → ⟪ind I, f⟫ = 0) : ∀ u ∈ below o t, ⟪u, f⟫ = 0 :=
  fun _ => inner_eq_zero_of_mem_span fun _ ⟨I, pinned, lt, same⟩ => same ▸ zero I pinned lt

/-- `f` has degree at most `t` and is orthogonal to all smaller degrees. -/
structure Homogeneous (o : Option (Bool × X)) (t : ℕ) (f : Perm X → ℝ) : Prop where
  mem : f ∈ below o (t + 1)
  orthogonal : ∀ u ∈ below o t, ⟪u, f⟫ = 0

/-- The inner products with the indicators of one level. -/
def coeffs (o : Option (Bool × X)) (t : ℕ) (f : Perm X → ℝ) : Table X → ℝ := onLevel o t fun I => ⟪ind I, f⟫

theorem Homogeneous.harmonic_coeffs (hf : Homogeneous o t f) : coeffs o t f ∈ harmonic o t :=
  onLevel_mem_harmonic (fun I hI => by rw [ind_eq_zero hI, wInner_zero_left]) fun J x size pinned hx => by
    rw [← inner_sum_left, sum_ind_insert hx, smul_inner, hf.orthogonal _ (ind_mem_below pinned (by omega)), mul_zero]

theorem homogeneous_combine (hh : h ∈ harmonic o t) : Homogeneous o t (combine ind h) where
  mem := combine_mem fun _ ne => ind_mem_of_level (mem_level_of_harmonic hh ne)
  orthogonal := orthogonal_below fun _ pinned lt =>
    (inner_ind_combine hh pinned lt.le).trans (gramOp_eq_zero fun mem => lt.ne (mem_level.1 mem).2.1)

theorem coeffs_combine (hh : h ∈ harmonic o t) : coeffs o t (combine ind h) = gramOp o t h := by
  funext I
  by_cases hI : I ∈ level o t
  · exact (ite_eq_left hI).trans (inner_ind_combine hh (mem_level.1 hI).2.2 (mem_level.1 hI).2.1.le)
  · exact (ite_eq_right hI).trans (gramOp_eq_zero hI).symm

theorem inner_combine_eq (hh : h ∈ harmonic o t) (f : Perm X → ℝ) : ⟪combine ind h, f⟫ = ∑ I, h I * coeffs o t f I := by
  rw [combine_inner, coeffs, sum_mul_onLevel hh]

theorem Homogeneous.exists_harmonic (hf : Homogeneous o t f) : ∃ h ∈ harmonic o t, combine ind h = f := by
  obtain ⟨h, hh, nearest⟩ := Submodule.mem_map.1 (proj_mem ((harmonic o t).map (combine ind)) f)
  have hg := homogeneous_combine hh
  have rest : Homogeneous o t (combine ind h - f) :=
    ⟨Submodule.sub_mem _ hg.mem hf.mem, fun u hu => by
      rw [wInner_sub_right, hg.orthogonal u hu, hf.orthogonal u hu, sub_self]⟩
  have zero : ⟪combine ind (coeffs o t (combine ind h - f)), combine ind h - f⟫ = 0 := by
    rw [wInner_sub_right, ← inner_proj (Submodule.mem_map_of_mem rest.harmonic_coeffs) f, ← nearest, sub_self]
  rw [inner_combine_eq rest.harmonic_coeffs, sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at zero
  refine ⟨h, hh, sub_eq_zero.1 (eq_zero_of_inner_self (orthogonal_below (fun I pinned lt => ?_) _ rest.mem))⟩
  by_cases matching : IsMatching I
  · rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | size
    · exact rest.orthogonal _ (ind_mem_below pinned lt)
    · exact (ite_eq_left (mem_level.2 ⟨matching, size, pinned⟩)).symm.trans (mul_self_eq_zero.1 (zero I (mem_univ I)))
  · rw [ind_eq_zero matching, wInner_zero_left]

theorem combine_close (small : Small X t) (hh : h ∈ harmonic o t) :
    |⟪combine ind h, combine ind h⟫ - scale (card X) t * sqLen h| ≤ 2 / card X * sqLen h := by
  have nonneg := sqLen_nonneg h
  have difference : ⟪combine ind h, combine ind h⟫ - scale (card X) t * sqLen h =
      ∑ I, h I * (gramOp o t h I - scale (card X) t * h I) := by
    rw [inner_combine_eq hh, coeffs_combine hh, sqLen, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [difference]
  refine abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_left (gramOp_close small hh) nonneg).trans_eq (by ring)

/-- **Parseval**, from above. -/
theorem Homogeneous.parseval_le (hf : Homogeneous o t f) (small : Small X t) :
    ∑ I ∈ level o t, ⟪ind I, f⟫ ^ 2 ≤ (scale (card X) t + 2 / card X) * ⟪f, f⟫ := by
  have positive : (0 : ℝ) ≤ 2 / card X := by positivity
  have same : sqLen (coeffs o t f) = ⟪combine ind (coeffs o t f), f⟫ := by
    simp only [inner_combine_eq hf.harmonic_coeffs, sqLen, sq]
  have cauchy := inner_sq_le (combine ind (coeffs o t f)) f
  have close := mul_le_mul_of_nonneg_right (abs_le.1 (combine_close small hf.harmonic_coeffs)).2 (self_inner_nonneg f)
  rw [← same] at cauchy
  rw [← sqLen_onLevel]
  refine le_of_sq_le_mul (a := sqLen (coeffs o t f)) (mul_nonneg ?_ (self_inner_nonneg f)) (by linarith)
  linarith [small.scale_bounds.1]

/-- **Parseval**, from below. -/
theorem Homogeneous.le_parseval (hf : Homogeneous o t f) (small : Small X t) :
    (scale (card X) t - 2 / card X) * ⟪f, f⟫ ≤ ∑ I ∈ level o t, ⟪ind I, f⟫ ^ 2 := by
  obtain ⟨h, hh, same⟩ := hf.exists_harmonic
  have cauchy : ⟪combine ind h, f⟫ ^ 2 ≤ sqLen h * sqLen (coeffs o t f) := by
    rw [inner_combine_eq hh]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have close := (abs_le.1 (combine_close small hh)).1
  rw [same] at cauchy close
  rw [← sqLen_onLevel]
  refine le_of_sq_le_mul (b := sqLen (coeffs o t f)) (sqLen_nonneg _) ?_
  linarith [mul_le_mul_of_nonneg_left cauchy (sq_nonneg (scale (card X) t - 2 / card X)),
    mul_le_mul_of_nonneg_left close (mul_nonneg small.scale_bounds.1 (sqLen_nonneg (coeffs o t f)))]

end QuantumEvenMansour.Waves

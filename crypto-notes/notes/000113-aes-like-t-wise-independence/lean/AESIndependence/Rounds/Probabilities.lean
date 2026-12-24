import AESIndependence.Rounds.Keyed
import Shared.Probability.Birthday

/-!
# From the length of the bias to probabilities

The operator `keyed` is the transition operator of the cipher with random keys. The even permutations average every bias
to zero, so a cipher that does their work shrinks every bias. The uniform probability of a tuple is at least `N ^ (-t)`,
so a bias that is much shorter than this means a small relative error. The first and last keys save one factor `N`.
-/

noncomputable section
namespace AESIndependence
open Equiv Function
open scoped RealInnerProductSpace

variable {V E : Type} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t r : ℕ} {c ε : ℝ} {x y : Fin t → V}

/-- The paper's `p₀`. -/
theorem sends_uniformPermutation (hx : Injective x) (hy : Injective y) :
    sends (uniformPermutation V) x y = 1 / (Fintype.card V).descFactorial t := by
  classical
  exact (pr_perm_forall_eq hx hy).trans (by rw [Fintype.card_fin])

theorem PointwiseClose.mono {E : Law (V → V)} {ε' : ℝ} (h : PointwiseClose E t ε) (le : ε ≤ ε') :
    PointwiseClose E t ε' :=
  fun x y hx hy => (h x y hx hy).trans (mul_le_mul_of_nonneg_right le (Law.pr_nonneg _ _))

theorem avg_tuples_apply (X : Subgroup (Perm V)) (f : TupleSpace V t) (y : Fin t → V) :
    (tuples V t).avg X f y = (unif X).ex fun g => tuples V t g f y := by
  have := Fintype.ofFinite X
  rw [OrthRep.avg_apply, ex_unif, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, inv_mul_eq_div]

theorem sum_avg_tuples (X : Subgroup (Perm V)) (f : TupleSpace V t) : ∑ y, (tuples V t).avg X f y = ∑ y, f y := by
  have constant : (tuples V t).Fixed X (.toLp 2 fun _ => 1) := fun _ _ => rfl
  simpa [inner_eq_sum] using constant.inner_avg f

variable [DecidableEq V]

/-- Even permutations can take any tuple to any other, so they average every bias to zero. -/
theorem IsBias.avg_alternating {f : TupleSpace V t} (hf : IsBias f.ofLp) (ht : t + 2 ≤ Fintype.card V) :
    (tuples V t).avg (alternatingGroup V) f = 0 := by
  classical
  have repeated (y) (hy : ¬Injective y) : (tuples V t).avg (alternatingGroup V) f y = 0 := by
    rw [avg_tuples_apply]
    exact (Law.ex_congr _ fun g => hf.1 _ fun h => hy (Injective.of_comp h)).trans (Law.ex_const _ 0)
  refine PiLp.ext fun x => (em (Injective x)).elim (fun hx => ?_) (repeated x)
  have constant (y) : (tuples V t).avg (alternatingGroup V) f y =
      if Injective y then (tuples V t).avg (alternatingGroup V) f x else 0 := by
    split_ifs with hy
    · obtain ⟨g, hg, maps⟩ := alternatingGroup.exists_extending_pair (by simpa using ht) hx hy
      conv_lhs => rw [← (tuples V t).fixed_avg _ f g hg]
      simp [tuples_apply, ← maps]
    · exact repeated y hy
  have total := (sum_avg_tuples (alternatingGroup V) f).trans hf.2
  rw [Finset.sum_congr rfl fun y _ => constant y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at total
  exact (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (a := x) (by simpa)))

/-- The distribution that is concentrated on the tuple `x`. -/
def point (x : Fin t → V) : TupleSpace V t := EuclideanSpace.single x 1

theorem inner_point (f : TupleSpace V t) (y : Fin t → V) : ⟪f, point y⟫ = f y := by simp [inner_eq_sum, point]

theorem tuples_point (g : Perm V) (x y : Fin t → V) :
    tuples V t g (point x) y = if ∀ i, g (x i) = y i then 1 else 0 :=
  (PiLp.single_apply 2 ..).trans <|
    if_congr (funext_iff.trans (forall_congr' fun _ => g.symm_apply_eq.trans eq_comm)) rfl rfl

theorem avg_point (X : Subgroup (Perm V)) (x y : Fin t → V) :
    (tuples V t).avg X (point x) y = (unif X).pr fun g => ∀ i, g.1 (x i) = y i := by
  simp only [avg_tuples_apply, tuples_point, Law.pr_eq]

theorem avg_top_point (x y : Fin t → V) : (tuples V t).avg ⊤ (point x) y = sends (uniformPermutation V) x y :=
  (avg_point ⊤ x y).trans <| congrArg (·.pr fun g : Perm V => ∀ i, g (x i) = y i) <|
    law_bijective (e := fun g : (⊤ : Subgroup (Perm V)) => g.1) ⟨Subtype.val_injective, fun g => ⟨⟨g, trivial⟩, rfl⟩⟩

variable [AddCommGroup V]

omit [DecidableEq V] in
/-- `keyed` is the mean of the cipher over its keys. -/
theorem OrthRep.inner_keyed_eq_ex (ρ : OrthRep (Perm V) E) (π : ℕ → Perm V) (r : ℕ) (f w : E) :
    ⟪ρ.keyed ((List.range r).map π) f, w⟫ = (unif _).ex fun keys => ⟪ρ (keyAlternating π r keys) f, w⟫ := by
  have key (f w : E) : ⟪ρ.avg (translations V) f, w⟫ = (unif V).ex fun u => ⟪ρ (addKey u) f, w⟫ := by
    rw [ρ.avg_translations, real_inner_smul_left, sum_inner, ex_unif, inv_mul_eq_div]
  have last (n : ℕ) (φ : V → (Fin n → V) → ℝ) : ((unif (Fin (n + 1) → V)).ex fun k => φ (k (.last n)) (Fin.init k)) =
      (unif V).ex fun u => (unif _).ex (φ u) :=
    (congrArg (·.ex (uncurry φ)) (law_bijective (Fin.snocEquiv fun _ : Fin (n + 1) => V).symm.bijective)).trans
      (ex_unif_pair _)
  induction r generalizing w with
  | zero => exact (key f w).trans ((last 0 fun u _ => ⟪ρ (addKey u) f, w⟫).trans (by simp only [Law.ex_const])).symm
  | succ r ih =>
    refine Eq.trans ?_ (last _ fun u k => ⟪ρ (addKey u * π r * keyAlternating π r k) f, w⟫).symm
    rw [List.range_succ, List.map_append, ρ.keyed_append, List.map_singleton, ρ.keyed_single,
      (ρ.fixed_keyed _ f).avg_eq, key]
    simp only [ρ.mul_apply, ρ.inner_map_left (addKey _), ρ.inner_map_left (π r), ih]

theorem transition_withRandomKeys (π : ℕ → Perm V) (r : ℕ) (f : TupleSpace V t) (y : Fin t → V) :
    transition (withRandomKeys π r) f.ofLp y = (tuples V t).keyed ((List.range r).map π) f y := by
  rw [← inner_point, OrthRep.inner_keyed_eq_ex]
  simp only [transition, sends, withRandomKeys, Law.pr_eq, ex_law, ← Law.ex_const_mul, ← Law.ex_sum, ← tuples_point,
    inner_point]
  simp [tuples_apply, point]

theorem Mixes.shrinksBias {π : ℕ → Perm V} (h : Mixes ((List.range r).map π) t (alternatingGroup V) c) (hc : 0 ≤ c)
    (ht : t + 2 ≤ Fintype.card V) : ShrinksBias (withRandomKeys π r) t c := fun f hf => by
  have length (f : TupleSpace V t) : ‖f‖ = √(∑ x, f x ^ 2) := by simp [EuclideanSpace.norm_eq]
  simpa only [length, ← transition_withRandomKeys] using
    h.damps.norm_le hc (IsBias.avg_alternating (f := .toLp 2 f) hf ht)

/-- One key spreads a tuple over `N` tuples. -/
theorem sq_norm_avg_point (ht : 1 ≤ t) (x : Fin t → V) :
    ‖(tuples V t).avg (translations V) (point x)‖ ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [← (OrthRep.isProjection _ _).inner_self, real_inner_comm, inner_point, OrthRep.avg_translations]
  simp [tuples_point]

/-- The error in one probability is an inner product of two vectors of squared length at most `1 / N`, with the cipher
between them. -/
theorem ShrinksBias.abs_sends_sub_le {π : ℕ → Perm V} (h : ShrinksBias (withRandomKeys π r) t c) (hc : 0 ≤ c)
    (ht : 1 ≤ t) (hx : Injective x) (y : Fin t → V) :
    |sends (withRandomKeys π r) x y - sends (uniformPermutation V) x y| ≤ c / Fintype.card V := by
  set ρ := tuples V t with hρ
  obtain ⟨bias, hbias⟩ : ∃ f, f = ρ.avg (translations V) (point x) - ρ.avg ⊤ (point x) := ⟨_, rfl⟩
  have isBias : IsBias bias.ofLp := by
    have repeated (X z) (hz : ¬Injective z) : ρ.avg X (point x) z = 0 :=
      (avg_point X x z).trans (Law.pr_eq_zero _ fun g hg => hz (funext hg ▸ g.1.injective.comp hx))
    exact ⟨fun z hz => by simp [hbias, repeated _ z hz], by simp [hbias, hρ, sum_avg_tuples]⟩
  have short : ‖bias‖ ≤ ‖ρ.avg (translations V) (point y)‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hbias, ← ρ.avg_avg_of_ge (le_top (a := translations V)), (ρ.isProjection ⊤).sq_norm_sub, sq_norm_avg_point ht,
      sq_norm_avg_point ht]
    exact sub_le_self _ (sq_nonneg _)
  have shrunk := h _ isBias
  simp only [transition_withRandomKeys, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)] at shrunk
  have stationary (gs) : ρ.keyed gs (ρ.avg ⊤ (point x)) = ρ.avg ⊤ (point x) := by
    induction gs with
    | nil => exact ρ.avg_avg_of_le le_top _
    | cons g gs ih => rw [ρ.keyed_cons, ρ.avg_avg_of_le le_top, ρ.fixed_avg ⊤ _ g trivial, ih]
  calc _ = |⟪ρ.keyed ((List.range r).map π) bias, ρ.avg (translations V) (point y)⟫| := by
        rw [← (ρ.isProjection _).isSymmetric, (ρ.fixed_keyed _ _).avg_eq, inner_point, hbias, map_sub, ρ.keyed_avg,
          stationary, PiLp.sub_apply, avg_top_point, ← transition_withRandomKeys]
        simp [transition, point]
    _ ≤ c * ‖ρ.avg (translations V) (point y)‖ * ‖ρ.avg (translations V) (point y)‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (shrunk.trans (mul_le_mul_of_nonneg_left short hc)) (norm_nonneg _))
    _ = _ := by rw [mul_assoc, ← sq, sq_norm_avg_point ht, div_eq_mul_inv]

/-- **Lemma 9.1(b).** A cipher that shrinks every bias by the factor `c` has relative error at most `c N ^ (t - 1)`. -/
theorem ShrinksBias.pointwiseClose {π : ℕ → Perm V} (h : ShrinksBias (withRandomKeys π r) t c) (hc : 0 ≤ c)
    (ht : 1 ≤ t) : PointwiseClose (withRandomKeys π r) t (c * Fintype.card V ^ (t - 1)) := fun x y hx hy => by
  have pos : 0 < (Fintype.card V).descFactorial t :=
    Nat.descFactorial_pos.2 (by simpa using Fintype.card_le_of_injective x hx)
  refine (h.abs_sends_sub_le hc ht hx y).trans ?_
  rw [sends_uniformPermutation hx hy, mul_one_div,
    div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 pos), mul_assoc, ← pow_succ,
    Nat.sub_add_cancel ht]
  exact mul_le_mul_of_nonneg_left (mod_cast Nat.descFactorial_le_pow _ _) hc

end AESIndependence

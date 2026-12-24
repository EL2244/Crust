import OneWayActions.Towers.Printed.Subspaces
import OneWayActions.Towers.Linear.FourthMoment
import OneWayActions.Towers.Linear.Fair
import Shared.Algebra.Counting.RandomMatrix

/-!
# Lemma 7.2: one piece

The share of a functional is almost a Fourier coefficient of the voters' mean opinion on `B'`. That opinion is close to the
restriction of one bounded function on the whole space, which has few large coefficients, and a fourth moment shows that the
small ones do not add up on a uniform subspace.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Matrix Classical AddChar ComplexConjugate
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] {N m : ℕ} {ψ : AddChar F ℂ}

/-! ## Means over a subspace -/

/-- A uniform member of `W`. -/
def inside (W : Submodule F (Fin N → F)) : Law (Fin N → F) := law (Subtype.val : W → _)

theorem card_submodule (W : Submodule F (Fin N → F)) : card W = card F ^ finrank F W := Module.card_eq_pow_finrank

theorem ex_inside (W : Submodule F (Fin N → F)) (h : (Fin N → F) → ℝ) :
    (inside W).ex h = (∑ x, if x ∈ W then h x else 0) / card F ^ finrank F W := by
  rw [inside, ex_law, ex_unif, card_submodule, ← Finset.sum_filter, 
    ← Finset.sum_subtype (p := (· ∈ W)) (Finset.univ.filter (· ∈ W)) (by simp) h]
  simp

theorem cex_inside (W : Submodule F (Fin N → F)) (h : (Fin N → F) → ℂ) :
    (inside W).cex h = (∑ x, if x ∈ W then h x else 0) / card F ^ finrank F W := by
  rw [inside, law, Law.cex_map, cex_unif, card_submodule, ← Finset.sum_filter,
    ← Finset.sum_subtype (p := (· ∈ W)) (Finset.univ.filter (· ∈ W)) (by simp) h]
  simp

/-- The indicator that two functionals agree on `W` is a mean of characters. -/
theorem cex_inside_dot (primitive : ψ.IsPrimitive) (W : Submodule F (Fin N → F)) (v u : Fin N → F) :
    ((inside W).cex fun x => ψ.dot v x * conj (ψ.dot u x)) = if AgreeOn W v u then 1 else 0 := by
  have sum := sum_comp_eq_ite W.subtype.toAddMonoidHom (ψ.dot (v - u))
  have agree : (∀ x : W, ψ.dot (v - u) (W.subtype.toAddMonoidHom x) = 1) ↔ AgreeOn W v u := by
    refine ⟨fun trivial x mem => sub_eq_zero.1 (not_not.1 fun ne => primitive ne (AddChar.ext _ _ fun t => ?_)),
      fun same x => ?_⟩
    · simpa [dot_apply, dotProduct_comm x, mul_sub, mul_comm] using trivial ⟨t • x, W.smul_mem t mem⟩
    · simp [dot_apply, dotProduct_comm _ x.1, same x.1 x.2]
  have each (x : W) : ψ.dot v x * conj (ψ.dot u x) = ψ.dot (v - u) (W.subtype.toAddMonoidHom x) := by
    simp [dot_apply, map_sub_eq_mul_conj]
  rw [inside, law, Law.cex_map, cex_unif, Finset.sum_congr rfl fun x _ => each x, sum]
  simp only [agree]
  split_ifs <;> simp

/-! ## A uniform subspace creates no large Fourier coefficient -/

/-- Three uniform vectors of `Fᵐ` are dependent with probability at most `3 Q² / Qᵐ`. -/
theorem pr_dependent_le :
    ((unif (Matrix (Fin 3) (Fin m) F)).pr fun A => ¬LinearIndependent F A.row) ≤ 3 * (card F ^ 2 / card F ^ m) := by
  have two : (2 : ℝ) ≤ card F := by exact_mod_cast Fintype.one_lt_card
  refine (Law.pr_not (unif (Fin 3 → Fin m → F)) fun s => LinearIndependent F s).trans_le ?_
  rw [pr_linearIndependent, finrank_fin_fun, Fintype.card_fin]
  refine (one_sub_independentFraction_le two).trans ?_
  generalize (card F : ℝ) = q at two
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (by linarith) (by positivity)) (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 two) (sq_nonneg q)]

theorem ex_fourth_moment_le {f : (Fin N → F) → ℂ} {B : ℝ} (bounded : ∀ x, ‖f x‖ ^ 2 ≤ B) :
    ((unif (Matrix (Fin m) (Fin N) F)).ex fun S => ∑ χ, ‖coeff (fun a => f (a ᵥ* S)) χ‖ ^ 4) ≤
      ∑ χ, ‖coeff f χ‖ ^ 4 + B ^ 2 * (3 * (card F ^ 2 / card F ^ m)) := by
  have nonneg : 0 ≤ ∑ χ, ‖coeff f χ‖ ^ 4 := by positivity
  have restricted (S : Matrix (Fin m) (Fin N) F) :
      aroundParallelogram (fun a => f (a ᵥ* S)) = fun p => aroundParallelogram f fun i => p i ᵥ* S := by
    funext p
    simp only [aroundParallelogram, add_vecMul]
  calc _ = (unif (Matrix (Fin 3) (Fin m) F)).ex fun A => (unif (Matrix (Fin m) (Fin N) F)).ex fun S =>
          aroundParallelogram f (A * S : Matrix (Fin 3) (Fin N) F) := by
        simp only [sum_coeff_pow_four, restricted]
        exact (unif (Matrix (Fin m) (Fin N) F)).ex_comm (unif (Matrix (Fin 3) (Fin m) F)) fun S A =>
          aroundParallelogram f (A * S : Matrix (Fin 3) (Fin N) F)
    _ ≤ (unif (Matrix (Fin 3) (Fin m) F)).ex fun A =>
          ∑ χ, ‖coeff f χ‖ ^ 4 + B ^ 2 * if ¬LinearIndependent F A.row then 1 else 0 := by
        refine Law.ex_mono _ fun A => ?_
        split_ifs with independent
        · have far : ¬Reaches A 0 0 := fun ⟨ξ, ne, t, zero⟩ =>
            ne (vecMul_injective_iff.2 independent (by simpa using zero))
          have uniform : law (fun S : Matrix (Fin m) (Fin N) F => A * S) = unif (Matrix (Fin 3) (Fin N) F) :=
            law_of_surjective (addMonoidHomMulLeft A) fun V => (exists_mul_eq_of_not_reaches far V).imp fun _ => And.left
          rw [mul_zero, add_zero, sum_coeff_pow_four]
          exact (ex_unif_comp uniform (aroundParallelogram f)).le
        · exact Law.ex_le_const _ fun S => (aroundParallelogram_le bounded _).trans (by linarith)
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left pr_dependent_le (sq_nonneg B))

/-- For a bounded function there is a short list such that, usually, every large coefficient of its restriction to a uniform
subspace lies at the restriction of a member of the list. -/
theorem exists_list_of_large_coeffs (primitive : ψ.IsPrimitive) {f : (Fin N → F) → ℂ} (bounded : ∀ x, ‖f x‖ ≤ 1)
    {β δ : ℝ} (pos : 0 < β) (le_one : β ≤ 1) (large : 0 < δ) (le : m ≤ N) :
    ∃ G : Finset (Fin N → F), G.card ≤ 1 / β ∧
      ((between ⊥ ⊤ m).pr fun W => ∃ u, δ ≤ ‖(inside W).cex fun x => f x * conj (ψ.dot u x)‖ ∧ ∀ g ∈ G, ¬AgreeOn W g u) ≤
        4 * ((β + (4 / β) ^ 2 * (3 * (card F ^ 2 / card F ^ m))) / δ ^ 4) := by
  obtain ⟨Λ, rest, few, split, restBounded, moment⟩ := exists_large_coeffs bounded pos le_one
  choose vector vector_eq using (primitive.dot_bijective (ι := Fin N)).2
  refine ⟨Λ.image vector, (Nat.cast_le.2 Finset.card_image_le).trans few, ?_⟩
  -- Outside the list, the coefficient of the restriction is that of `rest`.
  have outside (W : Submodule F (Fin N → F)) (u : Fin N → F) (new : ∀ g ∈ Λ.image vector, ¬AgreeOn W g u) :
      ((inside W).cex fun x => f x * conj (ψ.dot u x)) = (inside W).cex fun x => rest x * conj (ψ.dot u x) := by
    rw [Law.cex_congr _ fun x => congrArg (· * conj (ψ.dot u x)) (split x)]
    simp only [add_mul, Finset.sum_mul, mul_assoc, Law.cex_add, Law.cex_sum, Law.cex_const_mul, add_eq_left]
    refine Finset.sum_eq_zero fun χ mem => ?_
    have zero := (cex_inside_dot primitive W (vector χ) u).trans (ite_eq_right (new _ (Finset.mem_image_of_mem _ mem)))
    rw [vector_eq] at zero
    rw [zero, mul_zero]
  refine (Law.pr_mono _ (E' := fun W => ∃ u, δ ≤ ‖(inside W).cex fun x => rest x * conj (ψ.dot u x)‖)
    fun W ⟨u, big, new⟩ => ⟨u, outside W u new ▸ big⟩).trans ?_
  -- A uniform subspace is the row space of a matrix with independent rows.
  let rows : (Fin m → (⊤ : Submodule F (Fin N → F))) ≃ Matrix (Fin m) (Fin N) F :=
    ⟨fun s => of fun i => (s i).1, fun S i => ⟨S i, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  have quarter : 1 / 4 < (unif (Fin m → (⊤ : Submodule F (Fin N → F)))).pr fun s => LinearIndependent F s := by
    rw [pr_linearIndependent]
    exact quarter_lt_independentFraction (two_le_cast_card F) (by simpa using le)
  have markov := (unif (Matrix (Fin m) (Fin N) F)).pr_ge_le (φ := fun S => ∑ χ, ‖coeff (fun a => rest (a ᵥ* S)) χ‖ ^ 4)
    (fun _ => by positivity) (pow_pos large 4)
  rw [← map_span_cond (by simpa using le), Law.pr_map]
  refine (Law.pr_cond_le (by linarith) _).trans ?_
  refine (div_le_div_of_nonneg_left (Law.pr_nonneg _ _) (by norm_num) quarter.le).trans ?_
  rw [div_div_eq_mul_div, div_one, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (markov.trans (div_le_div_of_nonneg_right
    ((ex_fourth_moment_le restBounded).trans (add_le_add moment le_rfl)) (by positivity)))) (by norm_num)
  rw [← pr_unif_equiv rows]
  refine Law.pr_mono _ fun s ⟨u, big⟩ => ?_
  have range : (Submodule.span F (Set.range s)).map (⊤ : Submodule F (Fin N → F)).subtype =
      LinearMap.range (rows s).vecMulLinear := by
    rw [Submodule.map_span, ← Set.range_comp, range_vecMulLinear]
    rfl
  have uniform : inside (LinearMap.range (rows s).vecMulLinear) = law (· ᵥ* rows s) :=
    (law_comp (law_of_surjective (rows s).vecMulLinear.rangeRestrict.toAddMonoidHom
      (rows s).vecMulLinear.surjective_rangeRestrict) Subtype.val).symm
  have coefficient : ((inside (LinearMap.range (rows s).vecMulLinear)).cex fun x => rest x * conj (ψ.dot u x)) =
      coeff (fun a => rest (a ᵥ* rows s)) (ψ.dot (rows s *ᵥ u)) := by
    rw [uniform, coeff_eq_cex, law, Law.cex_map]
    refine Law.cex_congr _ fun a => ?_
    rw [dot_apply, dot_apply, dotProduct_comm (rows s *ᵥ u), dotProduct_mulVec, dotProduct_comm]
  rw [range, coefficient] at big
  exact (pow_le_pow_left₀ large.le big 4).trans (Finset.single_le_sum
    (f := fun χ => ‖coeff (fun a => rest (a ᵥ* rows s)) χ‖ ^ 4) (fun _ _ => by positivity) (Finset.mem_univ _))

/-! ## Shares are Fourier coefficients -/

variable {D : Type}

theorem cex_congr_support (ν : Law D) {h h' : D → ℂ} (same : ∀ ω ∈ ν.support, h ω = h' ω) : ν.cex h = ν.cex h' :=
  Complex.ext (ν.ex_congr_support fun ω mem => congrArg _ (same ω mem)) (ν.ex_congr_support fun ω mem => congrArg _ (same ω mem))

theorem cex_ite (ν : Law D) (E : D → Prop) (h : D → ℂ) :
    (ν.cex fun ω => if E ω then h ω else 0) = ν.pr E * (ν.cond E).cex h := by
  apply Complex.ext <;> simp [Law.pr_mul_ex_cond, apply_ite Complex.re, apply_ite Complex.im]

variable (ψ) (φ : D → Law (Option (Fin N → F))) (B : D → Submodule F (Fin N → F))

/-- The mean of `χ (φ x)` over the coins of `φ ω`, where `χ ⊥ = 0`. -/
def opinion (x : Fin N → F) (ω : D) : ℂ := (φ ω).cex fun vote => vote.elim 0 fun v => ψ.dot v x

/-- Its mean given `x`, when the descriptor is drawn from `ν`. This is the paper's `f` or `f'`. -/
def meanOpinion (ν : Law D) (x : Fin N → F) : ℂ := if x = 0 then 0 else (ν.cond (x ∈ B ·)).cex (opinion ψ φ x)

theorem norm_opinion_le (x : Fin N → F) (ω : D) : ‖opinion ψ φ x ω‖ ≤ 1 :=
  norm_cex_le_one _ fun vote => by cases vote <;> simp

theorem norm_meanOpinion_le (ν : Law D) (x : Fin N → F) : ‖meanOpinion ψ φ B ν x‖ ≤ 1 := by
  unfold meanOpinion
  split_ifs
  exacts [by simp, norm_cex_le_one _ (norm_opinion_le ψ φ x)]

variable {ψ B}

/-- If `B` is uniform in `W`, then the share of `u` is almost a Fourier coefficient on `W`. -/
theorem share_le_coeff (primitive : ψ.IsPrimitive) {ν : Law D} {W : Submodule F (Fin N → F)} {ρ : ℕ}
    (uniform : ν.map B = between ⊥ W ρ) (le : ρ ≤ finrank F W) (u : Fin N → F) :
    (ν.ex fun ω => (φ ω).pr fun vote => ∃ v, vote = some v ∧ AgreeOn (B ω) v u) ≤
      1 / card F ^ ρ + ‖(inside W).cex fun x => meanOpinion ψ φ B ν x * conj (ψ.dot u x)‖ := by
  have support (ω : D) (mem : ω ∈ ν.support) : B ω ≤ W ∧ finrank F (B ω) = ρ :=
    ((mem_support_between bot_le (by simp) le).1 (uniform ▸ Law.mem_support_map.2 ⟨ω, mem, rfl⟩)).2
  have indicator (ω : D) : (((φ ω).pr fun vote => ∃ v, vote = some v ∧ AgreeOn (B ω) v u : ℝ) : ℂ) =
      (inside (B ω)).cex fun x => opinion ψ φ x ω * conj (ψ.dot u x) := by
    simp only [opinion, ← Law.cex_mul_const]
    rw [Law.cex_comm, Law.pr_eq, ← Law.cex_ofReal]
    refine Law.cex_congr _ fun vote => ?_
    cases vote with
    | none => simp
    | some v => simpa [apply_ite Complex.ofReal] using (cex_inside_dot primitive (B ω) v u).symm
  let T (x : Fin N → F) : ℂ := ν.pr (x ∈ B ·) * ((ν.cond (x ∈ B ·)).cex (opinion ψ φ x) * conj (ψ.dot u x))
  have expansion : ((ν.ex fun ω => (φ ω).pr fun vote => ∃ v, vote = some v ∧ AgreeOn (B ω) v u : ℝ) : ℂ) =
      (∑ x, T x) / card F ^ ρ := by
    rw [← Law.cex_ofReal, cex_congr_support ν fun ω mem => by rw [indicator, cex_inside, (support ω mem).2]]
    simp only [div_eq_mul_inv, Law.cex_mul_const, Law.cex_sum, cex_ite, T]
  set p : ℝ := (card F ^ ρ - 1) / (card F ^ finrank F W - 1)
  have other (x : Fin N → F) (ne : x ≠ 0) :
      T x = p * if x ∈ W then meanOpinion ψ φ B ν x * conj (ψ.dot u x) else 0 := by
    simp only [T, meanOpinion, ite_eq_right ne]
    split_ifs with mem
    · rw [← Law.pr_map ν B (x ∈ ·), uniform, pr_mem_between mem ne le]
    · rw [Law.pr_eq_zero_iff.2 fun ω hω inB => mem ((support ω hω).1 inB)]
      simp
  have total : ∑ x, T x = T 0 + p * (card F ^ finrank F W *
      (inside W).cex fun x => meanOpinion ψ φ B ν x * conj (ψ.dot u x)) := by
    rw [cex_inside, mul_div_cancel₀ _ (by simp), ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_congr rfl fun x h => other x (Finset.ne_of_mem_erase h),
      ← Finset.mul_sum]
    simp [meanOpinion]
  have zero : ‖T 0‖ ≤ 1 := by
    simp only [T, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (Law.pr_nonneg _ _), norm_apply,
      mul_one]
    exact mul_le_one₀ (Law.pr_le_one _ _) (norm_nonneg _) (norm_cex_le_one _ (norm_opinion_le ψ φ 0))
  have one : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  have small : (1 : ℝ) ≤ card F ^ ρ := one_le_pow₀ one
  have powers : (card F : ℝ) ^ ρ ≤ card F ^ finrank F W := pow_le_pow_right₀ one le
  have nonneg : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have weight : p * card F ^ finrank F W ≤ card F ^ ρ := by
    rcases (sub_nonneg.2 (small.trans powers)).eq_or_lt with flat | pos
    · simp only [p, ← flat, div_zero, zero_mul]
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ pos]
      linarith
  refine ((le_abs_self _).trans_eq ((Complex.norm_real _).symm.trans (congrArg _ expansion))).trans ?_
  rw [total, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by linarith), add_mul, one_div_mul_cancel (by linarith)]
  refine (norm_add_le _ _).trans (add_le_add zero ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg nonneg, norm_pow, Complex.norm_natCast, ← mul_assoc,
    mul_comm]
  exact mul_le_mul_of_nonneg_left weight (norm_nonneg _)

/-! ## Lemma 7.2 -/

variable {Ω : Type} {classes : D → Setoid Ω} {μ μ' : Law D} {given : D → Law D} {ε ε' θ : ℝ}

/-- Given `x` the sample is fair, so `f'` is close to `f` in the mean. -/
theorem Piece.ex_deviation_le (P : Piece F classes μ μ' given ε ε') (nonneg : 0 ≤ ε')
    (φ : D → Law (Option (Fin P.N → F))) :
    (μ'.ex fun ω' => (inside (P.B ω')).ex fun x =>
      ‖meanOpinion ψ φ P.B (given ω') x - meanOpinion ψ φ P.B μ x‖ ^ 2) ≤ 4 * ε' := by
  have dimension (ω' : D) (mem : ω' ∈ μ'.support) : finrank F (P.B ω') = P.m :=
    ((mem_support_between bot_le (by simp) (by simpa using P.dimensions.2)).1
      (P.uniform' ▸ Law.mem_support_map.2 ⟨ω', mem, rfl⟩)).2.2
  have swap (h : D → (Fin P.N → F) → ℝ) : (μ'.ex fun ω' => (inside (P.B ω')).ex (h ω')) =
      (∑ x, μ'.pr (x ∈ P.B ·) * (μ'.cond (x ∈ P.B ·)).ex (h · x)) / card F ^ P.m := by
    rw [μ'.ex_congr_support fun ω' mem => by rw [ex_inside, dimension ω' mem]]
    simp only [Law.ex_div_const, Law.ex_sum, Law.pr_mul_ex_cond]
  have each (x : Fin P.N → F) : ((μ'.cond (x ∈ P.B ·)).ex fun ω' =>
      ‖meanOpinion ψ φ P.B (given ω') x - meanOpinion ψ φ P.B μ x‖ ^ 2) ≤ 4 * ε' := by
    by_cases zero : x = 0
    · simp [meanOpinion, zero, nonneg]
    have fair := P.correlation x zero (fun ω => opinion ψ φ x ω - meanOpinion ψ φ P.B μ x)
      (by simp [Law.cex_sub, meanOpinion, zero])
    simp only [Law.cex_sub, Law.cex_const] at fair
    simp only [meanOpinion, ite_eq_right zero] at fair ⊢
    refine fair.trans ((mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun ω => ?_) nonneg).trans_eq (mul_comm _ _))
    have := (norm_sub_le _ _).trans (add_le_add (norm_opinion_le ψ φ x ω)
      (norm_cex_le_one (μ.cond (x ∈ P.B ·)) (norm_opinion_le ψ φ x)))
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (by norm_num)
  have constant := swap fun _ _ => 4 * ε'
  simp only [Law.ex_const] at constant
  rw [swap, constant]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (each x) (Law.pr_nonneg _ _))
    (by positivity)

/-- **Lemma 7.2 (one piece).** For every randomized `φ ω` in `B* ∪ {⊥}` there are at most `λ ^ (-1 / 3)` functionals such that,
except with probability `10⁴ θ⁻⁴ λ ^ (1 / 3)` over `ω'`, every heavy functional on `B'` is the restriction of one of them. -/
theorem Piece.exists_list (P : Piece F classes μ μ' given ε ε') (coupled : Coupled classes μ μ' given) (pos : 0 < θ)
    (small : 0 < ε' ∧ ε' ≤ 1) (wide : 64 / θ ^ 2 ≤ card F ^ P.ρ) (φ : D → Law (Option (Fin P.N → F))) :
    ∃ G : Finset (Fin P.N → F), G.card ≤ 1 / ε' ^ (1 / 3 : ℝ) ∧
      (μ'.pr fun ω' => ∃ u, (θ ≤ (given ω').ex fun ω => (φ ω).pr fun vote => ∃ v, vote = some v ∧ AgreeOn (P.B ω) v u) ∧
        ∀ g ∈ G, ¬AgreeOn (P.B ω') g u) ≤ 10 ^ 4 / θ ^ 4 * ε' ^ (1 / 3 : ℝ) := by
  obtain ⟨ψ, primitive⟩ := exists_isPrimitive F
  have cube : (ε' ^ (1 / 3 : ℝ)) ^ 3 = ε' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul small.1.le]
    norm_num
  have βpos : 0 < ε' ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos small.1 _
  have βle : ε' ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one small.1.le small.2 (by norm_num)
  generalize ε' ^ (1 / 3 : ℝ) = β at cube βpos βle ⊢
  by_cases! possible : 1 < θ
  · refine ⟨∅, by simp [βpos.le], (Law.pr_eq_zero _ fun ω' ⟨u, heavy, _⟩ => ?_).trans_le (by positivity)⟩
    linarith [heavy.trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)]
  obtain ⟨G, few, listed⟩ := exists_list_of_large_coeffs primitive (norm_meanOpinion_le ψ φ P.B μ) βpos βle (half_pos pos)
    P.dimensions.2
  rw [← P.uniform', Law.pr_map] at listed
  have far := (μ'.pr_ge_le (fun ω' => Law.ex_nonneg _ _ fun _ => sq_nonneg _) (pow_pos (by positivity : 0 < θ / 4) 2)).trans
    (div_le_div_of_nonneg_right (P.ex_deviation_le (ψ := ψ) small.1.le φ) (sq_nonneg _))
  refine ⟨G, few, le_trans (Law.pr_mono_support _ ?_) ((Law.pr_or_le _ _ _).trans ((add_le_add listed far).trans ?_))⟩
  · rintro ω' mem ⟨u, heavy, new⟩
    have dimension : finrank F (P.B ω') = P.m :=
      ((mem_support_between bot_le (by simp) (by simpa using P.dimensions.2)).1
        (P.uniform' ▸ Law.mem_support_map.2 ⟨ω', mem, rfl⟩)).2.2
    have large := heavy.trans (share_le_coeff φ primitive (P.nested ω' mem) (dimension ▸ P.dimensions.1) u)
    have tiny : 1 / (card F : ℝ) ^ P.ρ ≤ θ / 4 := by
      refine (one_div_le_one_div_of_le (by positivity) wide).trans ?_
      rw [one_div_div]
      nlinarith
    refine or_iff_not_imp_left.2 fun little => ?_
    replace little := not_le.1 fun big => little ⟨u, big, new⟩
    have apart : θ / 4 ≤ ‖(inside (P.B ω')).cex fun x =>
        (meanOpinion ψ φ P.B (given ω') x - meanOpinion ψ φ P.B μ x) * conj (ψ.dot u x)‖ := by
      simp only [sub_mul, Law.cex_sub]
      exact le_trans (by linarith) (norm_sub_norm_le _ _)
    refine (pow_le_pow_left₀ (by positivity) apart 2).trans ((Law.norm_cex_sq_le _ _).trans_eq ?_)
    simp only [norm_mul, Complex.norm_conj, norm_apply, mul_one]
  · have power : (0 : ℝ) < card F ^ P.m := pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
    have dependent : (card F : ℝ) ^ 2 / card F ^ P.m ≤ β ^ 3 := by
      rw [cube, div_le_iff₀' power]
      exact (div_le_iff₀ small.1).1 P.large'
    calc _ ≤ 4 * ((β + (4 / β) ^ 2 * (3 * β ^ 3)) / (θ / 2) ^ 4) + 4 * β / (θ / 4) ^ 2 * (1 / θ ^ 2) := by
          refine add_le_add (by gcongr) (le_trans ?_ (le_mul_of_one_le_right (by positivity)
            (one_le_one_div (by positivity) (pow_le_one₀ pos.le possible))))
          rw [← cube]
          gcongr
          exact pow_le_of_le_one βpos.le βle three_ne_zero
      _ = 3200 / θ ^ 4 * β := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num

end OneWayActions.Printed

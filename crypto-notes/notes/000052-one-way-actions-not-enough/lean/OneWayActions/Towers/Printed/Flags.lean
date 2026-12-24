import OneWayActions.Towers.Printed.Gaps
import OneWayActions.Towers.Printed.Subspaces
import OneWayActions.Towers.Linear.Fair
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.RankNormalForm

/-!
# The maximal correlation of a flag

This is Lemma 7.1. For a fixed `R` of full rank, a function of `R * Y` has only those Fourier frequencies in `Y` that lie in
the row space of `R`, and a given nonzero frequency lies there with probability at most `Q ^ (-g)`.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Matrix AddChar Classical
open Fintype (card)

/-- Functions of two descriptors are no more correlated than the descriptors. -/
theorem CorrelationLe.map {D D' E E' : Type} {μ : Law D} {μ' : Law D'} {given : D' → Law D} {ε : ℝ}
    (h : CorrelationLe μ μ' given ε) (p : D → E) (p' : D' → E') {given' : E' → Law E}
    (same : ∀ ω' ∈ μ'.support, (given ω').map p = given' (p' ω')) : CorrelationLe (μ.map p) (μ'.map p') given' ε :=
  fun f zero => (μ'.ex_congr_support fun ω' mem => congrArg (fun ν : Law E => ‖ν.cex f‖ ^ 2) (same ω' mem).symm).trans_le
    (h (fun ω => f (p ω)) zero)

/-- If every frequency occurs in a fraction at most `p` of some functions, then their mean is small. -/
theorem ex_norm_cex_sq_le {X K : Type} [AddCommGroup X] [Fintype X] (ν : Law K) (G : K → X → ℂ) {p : ℝ}
    (rare : ∀ χ, (ν.pr fun k => coeff (G k) χ ≠ 0) ≤ p) :
    ((unif X).ex fun x => ‖ν.cex fun k => G k x‖ ^ 2) ≤ p * ν.ex fun k => (unif X).ex fun x => ‖G k x‖ ^ 2 := by
  have cauchySchwarz (c : K → ℂ) : ‖ν.cex c‖ ^ 2 ≤ (ν.pr fun k => c k ≠ 0) * ν.ex fun k => ‖c k‖ ^ 2 :=
    calc _ ≤ (ν.ex fun k => if c k ≠ 0 then ‖c k‖ else 0) ^ 2 := by
          gcongr
          exact (ν.norm_cex_le c).trans_eq (ν.ex_congr fun k => by by_cases zero : c k = 0 <;> simp [zero])
      _ ≤ _ := ν.ex_ite_sq_le _ _
  calc _ = ∑ χ, ‖ν.cex fun k => coeff (G k) χ‖ ^ 2 := by rw [← parseval]; simp only [coeff_cex]
    _ ≤ ∑ χ, p * ν.ex fun k => ‖coeff (G k) χ‖ ^ 2 := Finset.sum_le_sum fun χ _ =>
        (cauchySchwarz _).trans (mul_le_mul_of_nonneg_right (rare χ) (ν.ex_nonneg _ fun _ => sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, ← Law.ex_sum]; simp only [parseval]

variable {F : Type} [Field F] [Fintype F] {k k' N g : ℕ}

variable (F) in
/-- A uniform matrix of full rank. -/
abbrev fullRank (k' k : ℕ) : Law (Matrix (Fin k') (Fin k) F) := (unif (Matrix (Fin k') (Fin k) F)).cond fun R => R.rank = k'

theorem quarter_le_pr_rank_eq (le : k' ≤ k) : 1 / 4 ≤ (unif (Matrix (Fin k') (Fin k) F)).pr fun R => R.rank = k' := by
  simpa using le_pr_rank_eq (K := F) (m := Fin k') (n := Fin k) (r := k') (by simp) (by simpa using le)

theorem rank_eq_of_mem_fullRank (le : k' ≤ k) {R : Matrix (Fin k') (Fin k) F} (mem : R ∈ (fullRank F k' k).support) :
    R.rank = k' :=
  ((Law.mem_support_cond (lt_of_lt_of_le (by norm_num) (quarter_le_pr_rank_eq le))).1 mem).2

/-- The rows of a uniform matrix of full rank span a uniform subspace, in whatever space they are coordinates for. -/
theorem map_span_fullRank {X : Type} [AddCommGroup X] [Module F X] [Finite X] (e : (Fin k → F) →ₗ[F] X)
    (injective : Function.Injective e) (le : k' ≤ k) :
    (fullRank F k' k).map (fun R => Submodule.span F (Set.range fun i => e (R i))) =
      between ⊥ (LinearMap.range e) k' := by
  let φ := LinearEquiv.ofInjective e injective
  let rows (R : Matrix (Fin k') (Fin k) F) : Fin k' → LinearMap.range e := fun i => φ (R i)
  have uniform : (unif _).map rows = unif _ :=
    law_bijective (Equiv.piCongrRight fun _ : Fin k' => φ.toEquiv).bijective
  have independent (R : Matrix (Fin k') (Fin k) F) : LinearIndependent F (rows R) ↔ R.rank = k' :=
    ((φ.toLinearMap.linearIndependent_iff (v := R.row) φ.ker).trans rank_eq_card_height_iff_linearIndependent.symm).trans
      (by rw [Fintype.card_fin])
  rw [← map_span_cond (r := k') (W := LinearMap.range e) (by rw [← φ.finrank_eq]; simpa using le), ← uniform, Law.cond_map,
    Law.map_map]
  simp only [independent]
  refine Law.map_congr _ fun R => ?_
  simp only [Function.comp_def, Submodule.map_span, ← Set.range_comp]
  rfl

/-- A nonzero vector rarely lies in the row space. -/
theorem pr_reaches_fullRank_le (gap : k' + g ≤ k) {v : Fin k → F} (ne : v ≠ 0) :
    ((fullRank F k' k).pr fun R => Reaches R 0 v) ≤ 1 / card F ^ g := by
  have one : (1 : ℝ) < card F := by exact_mod_cast Fintype.one_lt_card
  have pos : 0 < k := Nat.pos_of_ne_zero fun zero => ne (by subst zero; exact Subsingleton.elim _ _)
  have dimension : finrank F (LinearMap.range (LinearMap.id : (Fin k → F) →ₗ[F] _)) = k := by
    rw [LinearMap.range_id, finrank_top, finrank_fin_fun]
  calc _ ≤ (fullRank F k' k).pr fun R => v ∈ Submodule.span F (Set.range fun i => LinearMap.id (R := F) (R i)) :=
        Law.pr_mono _ fun R ⟨ξ, _, t, eq⟩ => by
          rw [← eq, smul_zero, add_zero]
          exact (Submodule.mem_span_range_iff_exists_fun F).2 ⟨ξ, (vecMul_eq_sum ξ R).symm⟩
    _ = (card F ^ k' - 1) / (card F ^ k - 1) := by
        rw [← Law.pr_map _ _ (v ∈ ·), map_span_fullRank _ Function.injective_id (by omega),
          pr_mem_between (by simp) ne (by omega), dimension]
    _ ≤ _ := by
        rw [div_le_div_iff₀ (sub_pos.2 (one_lt_pow₀ one pos.ne')) (by positivity), one_mul, sub_mul, ← pow_add]
        linarith [pow_le_pow_right₀ one.le gap, one_le_pow₀ (n := g) one.le]

/-- Lemma 7.1 for a uniform `Y`. A function of `R * Y` has only the frequencies in the row space of `R`. -/
theorem ex_norm_cex_mul_sq_le (gap : k' + g ≤ k) {f : Matrix (Fin k') (Fin N) F → ℂ} (zero : (unif _).cex f = 0) :
    ((unif (Matrix (Fin k) (Fin N) F)).ex fun Y => ‖(fullRank F k' k).cex fun R => f (R * Y)‖ ^ 2) ≤
      1 / card F ^ g * (unif _).ex fun Y' => ‖f Y'‖ ^ 2 := by
  have uniform (R : Matrix (Fin k') (Fin k) F) (mem : R ∈ (fullRank F k' k).support) :
      law (fun Y : Matrix (Fin k) (Fin N) F => R * Y) = unif _ := by
    obtain ⟨R', right⟩ := rank_eq_card_height_iff_exists_right_inverse.1
      ((rank_eq_of_mem_fullRank (by omega) mem).trans (Fintype.card_fin k').symm)
    exact law_of_surjective (AddMonoidHom.mk' (fun Y : Matrix (Fin k) (Fin N) F => R * Y) (Matrix.mul_add R))
      fun Y => ⟨R' * Y, show R * (R' * Y) = Y by rw [← Matrix.mul_assoc, right, Matrix.one_mul]⟩
  refine (ex_norm_cex_sq_le _ (fun R Y => f (R * Y)) fun χ => ?_).trans_eq (congrArg _ ?_)
  · by_cases trivial : χ = 1
    · refine (Law.pr_eq_zero_iff.2 fun R mem occurs => occurs ?_).trans_le (by positivity)
      rw [trivial, coeff_one, ← zero, ← uniform R mem]
      rfl
    · obtain ⟨D, moved⟩ := ne_one_iff.1 trivial
      obtain ⟨v, shift⟩ := exists_not_trivial_on_kernel (ρ := k') χ (zero_vecMul D) moved
      have unmoved (R : Matrix (Fin k') (Fin k) F) (occurs : coeff (fun Y => f (R * Y)) χ ≠ 0) : Reaches R 0 v := by
        by_contra far
        obtain ⟨D, kernel, -, moved⟩ := shift R far
        have shifted := coeff_comp_add (fun Y => f (R * Y)) D χ
        simp only [Matrix.mul_add, kernel, add_zero] at shifted
        exact moved ((mul_eq_right₀ occurs).1 shifted.symm)
      by_cases ne : v = 0
      · refine (Law.pr_eq_zero_iff.2 fun R mem occurs => ?_).trans_le (by positivity)
        obtain ⟨ξ, nonzero, t, eq⟩ := unmoved R occurs
        exact nonzero (rank_eq_card_height_iff.1
          ((rank_eq_of_mem_fullRank (by omega) mem).trans (Fintype.card_fin k').symm) ξ (by simpa [ne] using eq))
      · exact (Law.pr_mono _ unmoved).trans (pr_reaches_fullRank_le gap ne)
  · exact (Law.ex_congr_support _ fun R mem => ex_unif_comp (uniform R mem) fun Y' => ‖f Y'‖ ^ 2).trans (Law.ex_const _ _)

/-- Restricting `Y` to a set of density `δ` loses a factor `1 / δ`. -/
theorem correlation_of_mapsTo {S : Matrix (Fin k) (Fin N) F → Prop} {T : Matrix (Fin k') (Fin N) F → Prop}
    (hS : 0 < (unif _).pr S) (hT : 0 < (unif _).pr T) (gap : k' + g ≤ k)
    (mapsTo : ∀ Y, S Y → ∀ R ∈ (fullRank F k' k).support, T (R * Y)) :
    CorrelationLe ((unif _).cond T) ((unif _).cond S) (fun Y => (fullRank F k' k).map (· * Y))
      (1 / card F ^ g / (unif _).pr S) := by
  intro f zero
  let extended (Y' : Matrix (Fin k') (Fin N) F) : ℂ := if T Y' then f Y' else 0
  have mean : (unif _).cex extended = 0 := by
    have part (c : ℂ → ℝ) (c0 : c 0 = 0) (h : ((unif _).cond T).ex (fun Y' => c (f Y')) = 0) :
        ((unif _).ex fun Y' => c (extended Y')) = 0 := by
      have := Law.pr_mul_ex_cond (unif _) T fun Y' => c (f Y')
      rw [h, mul_zero] at this
      exact (Law.ex_congr _ fun Y' => by simp only [extended, apply_ite c, c0]).trans this.symm
    exact Complex.ext (part Complex.re rfl (congrArg Complex.re zero)) (part Complex.im rfl (congrArg Complex.im zero))
  have norm : ((unif _).ex fun Y' => ‖extended Y'‖ ^ 2) ≤ ((unif _).cond T).ex fun Y' => ‖f Y'‖ ^ 2 :=
    calc _ = (unif _).pr T * ((unif _).cond T).ex fun Y' => ‖f Y'‖ ^ 2 :=
          (Law.ex_congr _ fun Y' => by simp only [extended]; split_ifs <;> simp).trans (Law.pr_mul_ex_cond _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_left (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (Law.pr_le_one _ _)
  rw [Law.ex_cond hS, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (le_trans (Law.ex_mono _ fun Y => ?_)
    ((ex_norm_cex_mul_sq_le gap mean).trans (mul_le_mul_of_nonneg_left norm (by positivity)))) hS.le
  split_ifs with mem
  · rw [Law.cex_map, Law.cex_eq_sum_support, Law.cex_eq_sum_support]
    refine le_of_eq (congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun R hR => ?_))
    simp only [extended, ite_eq_left (mapsTo Y mem R hR)]
  · exact sq_nonneg _

/-- **Lemma 7.1, for matrices.** Let `Y` be uniform in a set of density `δ`, and `R` uniform of rank `k' ≤ k - g`, such that
`R * Y` is uniform in some set. Then the square of the maximal correlation of `Y` and `R * Y` is at most `Q ^ (-g) / δ`. -/
theorem correlation_matrices (S : Set (Matrix (Fin k) (Fin N) F)) (T : Set (Matrix (Fin k') (Fin N) F))
    (dense : S.Nonempty) (gap : k' + g ≤ k)
    (uniform : (((unif _).cond (· ∈ S)).bind fun Y =>
      ((unif (Matrix (Fin k') (Fin k) F)).cond fun R => R.rank = k').map (· * Y)) = (unif _).cond (· ∈ T)) :
    CorrelationLe ((unif _).cond (· ∈ T)) ((unif _).cond (· ∈ S))
      (fun Y => ((unif (Matrix (Fin k') (Fin k) F)).cond fun R => R.rank = k').map (· * Y))
      (1 / card F ^ g / (unif _).pr (· ∈ S)) := by
  have hS : 0 < (unif _).pr (· ∈ S) := Law.pr_pos_iff.2 ⟨dense.some, mem_support_unif _, dense.some_mem⟩
  rcases (Law.pr_nonneg (unif _) (· ∈ T)).eq_or_lt with empty | hT
  · rw [Law.cond_of_pr_eq_zero empty.symm, ← Law.cond_eq_self (μ := unif (Matrix (Fin k') (Fin N) F))
      (E := fun _ => True) fun _ _ => trivial]
    exact correlation_of_mapsTo hS (by simp) gap fun _ _ _ _ => trivial
  · refine correlation_of_mapsTo hS hT gap fun Y mem R hR => ((Law.mem_support_cond hT).1 (uniform ▸ ?_)).2
    exact Law.mem_support_bind.2 ⟨Y, (Law.mem_support_cond hS).2 ⟨mem_support_unif _, mem⟩,
      Law.mem_support_map.2 ⟨R, hR, rfl⟩⟩

variable {X : Type} [AddCommGroup X] [Module F X] [Finite X] {ρ m : ℕ}

/-- A uniform flag is the pair of row spaces of `R * Y` and `Y`, and matrices of full rank have density at least 1/4. -/
theorem correlation_flags_bot (gap : ρ + g ≤ m) (upper : m ≤ finrank F X) :
    CorrelationLe (between (⊥ : Submodule F X) ⊤ ρ) (between ⊥ ⊤ m) (fun W => between ⊥ W ρ) (4 / card F ^ g) := by
  let e := (Module.finBasis F X).equivFun.symm
  have quarter := quarter_le_pr_rank_eq (F := F) upper
  have full {r s : ℕ} {A : Matrix (Fin r) (Fin s) F} : A.rank = r ↔ ∀ v, v ᵥ* A = 0 → v = 0 := by
    rw [← rank_eq_card_height_iff, Fintype.card_fin]
  have matrices := correlation_of_mapsTo (S := fun Y : Matrix (Fin m) (Fin (finrank F X)) F => Y.rank = m)
    (T := fun Y : Matrix (Fin ρ) (Fin (finrank F X)) F => Y.rank = ρ) (by linarith)
    (lt_of_lt_of_le (by norm_num) (quarter_le_pr_rank_eq (by omega))) gap fun Y hY R hR =>
      full.2 fun v zero => full.1 (rank_eq_of_mem_fullRank (by omega) hR) v (full.1 hY _ (by rwa [vecMul_vecMul]))
  have subspaces := matrices.map (fun Y => Submodule.span F (Set.range fun i => e.toLinearMap (Y i)))
    (fun Y => Submodule.span F (Set.range fun i => e.toLinearMap (Y i))) (given' := fun W => between ⊥ W ρ) fun Y hY => by
      have injective : Function.Injective (e.toLinearMap ∘ₗ Y.vecMulLinear) :=
        e.injective.comp ((injective_iff_map_eq_zero _).2 (full.1 (rank_eq_of_mem_fullRank upper hY)))
      rw [Law.map_map]
      refine (map_span_fullRank _ injective (by omega)).trans ?_
      rw [LinearMap.range_comp, range_vecMulLinear, Submodule.map_span, ← Set.range_comp]
      rfl
  rw [map_span_fullRank _ e.injective (by omega), map_span_fullRank _ e.injective upper, e.range] at subspaces
  refine subspaces.mono ?_
  rw [div_le_iff₀ (by linarith), div_mul_eq_mul_div]
  gcongr
  linarith

/-- **Lemma 7.1, for flags.** A uniform flag of subspaces whose dimensions differ by at least `g` has squared maximal
correlation at most `4 Q ^ (-g)`. The same holds for flags above a given `U`, which are flags of the quotient. -/
theorem correlation_flags {U : Submodule F X} (lower : finrank F U ≤ ρ) (gap : ρ + g ≤ m) (upper : m ≤ finrank F X) :
    CorrelationLe (between U ⊤ ρ) (between U ⊤ m) (fun W => between U W ρ) (4 / card F ^ g) := by
  have : Finite (X ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  have top {r : ℕ} (lower : finrank F U ≤ r) (upper : r ≤ finrank F X) :
      (between ⊥ ⊤ (r - finrank F U)).map (Submodule.comap U.mkQ) = between U ⊤ r := by
    rw [← map_comap_mkQ le_top lower (by rwa [finrank_top]), Submodule.map_top, U.range_mkQ]
  have dimension := U.finrank_quotient_add_finrank
  rw [← top lower (by omega), ← top (r := m) (by omega) upper]
  refine (correlation_flags_bot (by omega) (by omega)).map _ _ fun W mem => ?_
  have image : W.comap U.mkQ ∈ (between U ⊤ m).support := top (r := m) (by omega) upper ▸ Law.mem_support_map.2 ⟨W, mem, rfl⟩
  obtain ⟨le, -, rank⟩ := (mem_support_between le_top (by omega) (by rwa [finrank_top])).1 image
  rw [← map_comap_mkQ le lower (by omega), Submodule.map_comap_eq_of_surjective U.mkQ_surjective]

end OneWayActions.Printed

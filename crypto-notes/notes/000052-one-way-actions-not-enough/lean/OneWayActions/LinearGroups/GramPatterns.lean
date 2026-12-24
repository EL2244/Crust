import OneWayActions.LinearGroups.Kernels
import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.ComplexMean

/-!
# A set of pairs of wide matrices contains every pattern of products, unless its density is exponentially small

Let some fraction of all pairs `(A, B)` of wide matrices have a property. Then we can find several pairs with that property
for which all the products `Aᵤ Bᵥᵀ` with `u ≠ v` take any values that we care to prescribe. We expand the equations with an
additive character. The main term is a power of the density, and a term whose multipliers have rank `r` is at most
`Q ^ (-r d / 2)`. This is Lemma 8.3.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix ComplexConjugate
open Fintype (card)

variable {E ι : Type} [Field E] [Fintype E] {ψ : AddChar E ℂ}

/-! ## Character sums -/

section Sums
variable {U V : Type} [AddCommGroup U] [Finite U] [AddCommGroup V] [Module E V] [Finite V]

open Classical in
/-- A character averages to zero along a nonzero functional. -/
theorem cex_character (primitive : ψ.IsPrimitive) (φ : V →ₗ[E] E) :
    ((unif V).cex fun v => ψ (φ v)) = if φ = 0 then 1 else 0 := by
  split_ifs with zero
  · simp [zero]
  · have uniform := law_of_surjective φ.toAddMonoidHom (φ.surjective_of_ne_zero zero)
    have sum : ∑ x, ψ x = 0 := AddChar.sum_eq_zero_of_ne_one (by simpa using primitive (a := 1) one_ne_zero)
    calc _ = (law φ.toAddMonoidHom).cex ψ := rfl
      _ = 0 := by rw [uniform, cex_unif, sum, zero_div]

/-- **A bilinear phase is nearly orthogonal to every product `g v * f u`,** unless it often vanishes identically. -/
theorem norm_cex_bilinear_sq_le (primitive : ψ.IsPrimitive) (β : U →+ V →ₗ[E] E) {f : U → ℂ} {g : V → ℂ}
    (hf : ∀ u, ‖f u‖ ≤ 1) (hg : ∀ v, ‖g v‖ ≤ 1) :
    ‖(unif V).cex fun v => g v * (unif U).cex fun u => f u * ψ (β u v)‖ ^ 2 ≤ (unif U).pr (β · = 0) := by
  classical
  set h := fun v => (unif U).cex fun u => f u * ψ (β u v)
  have square (v : V) : ((‖h v‖ ^ 2 : ℝ) : ℂ) =
      (unif U).cex fun u => (unif U).cex fun u' => f u * conj (f u') * ψ (β (u - u') v) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Law.conj_cex, ← Law.cex_mul_const]
    refine Law.cex_congr _ fun u => ?_
    rw [← Law.cex_const_mul]
    refine Law.cex_congr _ fun u' => ?_
    rw [map_sub, LinearMap.sub_apply, AddChar.map_sub_eq_mul_conj, map_mul]
    ring
  have mean : (((unif V).ex fun v => ‖h v‖ ^ 2 : ℝ) : ℂ) =
      (unif U).cex fun u => (unif U).cex fun u' => f u * conj (f u') * if β (u - u') = 0 then 1 else 0 := by
    rw [← Law.cex_ofReal, Law.cex_congr _ square, Law.cex_comm]
    refine Law.cex_congr _ fun u => ?_
    rw [Law.cex_comm]
    refine Law.cex_congr _ fun u' => ?_
    rw [Law.cex_const_mul, cex_character primitive]
  calc _ ≤ (unif V).ex fun v => ‖g v * h v‖ ^ 2 := Law.norm_cex_sq_le _ _
    _ ≤ (unif V).ex fun v => ‖h v‖ ^ 2 := Law.ex_mono _ fun v => by
        rw [norm_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hg v)) 2
    _ ≤ ‖(((unif V).ex fun v => ‖h v‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ (unif U).pr (β · = 0) := by
        rw [mean]
        refine (Law.norm_cex_le _ _).trans (Law.ex_le_const _ fun u => (Law.norm_cex_le _ _).trans ?_)
        rw [← pr_unif_equiv (Equiv.subLeft u), Law.pr_eq]
        refine Law.ex_mono _ fun u' => ?_
        rw [Equiv.subLeft_apply]
        split_ifs
        · rw [mul_one, norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (hf u) (norm_nonneg _) (hf u')
        · simp

end Sums

/-! ## Matrices of a given rank -/

section Rank
variable {α β ν : Type} [Fintype α] [Fintype β] [Fintype ν]

/-- A matrix of rank `r` annihilates a uniform matrix with `d` columns with probability at most `Q ^ (-r d)`. -/
theorem pr_mul_eq_zero_le (X : Matrix α β E) :
    ((unif (Matrix β ν E)).pr fun A => X * A = 0) ≤ 1 / card E ^ (X.rank * card ν) := by
  classical
  generalize rank : X.rank = r
  obtain ⟨L, R, rfl, hL, hR⟩ := exists_rank_factorization rank
  obtain ⟨L', left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hL.trans (Fintype.card_fin r).symm)
  obtain ⟨R', right⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (hR.trans (Fintype.card_fin r).symm)
  have uniform := law_of_surjective (AddMonoidHom.mk' (fun A : Matrix β ν E => R * A) (Matrix.mul_add R))
    fun Y => ⟨R' * Y, show R * (R' * Y) = Y by rw [← Matrix.mul_assoc, right, Matrix.one_mul]⟩
  calc _ ≤ (unif (Matrix β ν E)).pr fun A => R * A = 0 := Law.pr_mono _ fun A zero => by
        have := congrArg (L' * ·) zero
        simpa only [← Matrix.mul_assoc, left, Matrix.one_mul, Matrix.mul_zero] using this
    _ = 1 / card (Matrix (Fin r) ν E) := pr_eq_of_unif uniform 0
    _ = _ := by rw [← Nat.card_eq_fintype_card, Matrix, Nat.card_fun, Nat.card_fun]; simp [← pow_mul, mul_comm]

/-- A matrix of rank at most `r` is a product, so there are few of them. -/
theorem card_rank_le (r : ℕ) : Nat.card {X : Matrix α β E // X.rank ≤ r} ≤ card E ^ ((card α + card β) * r) := by
  classical
  choose L R product using fun X : {X : Matrix α β E // X.rank ≤ r} => rank_le_iff_exists_mul.1 X.2
  refine (Nat.card_le_card_of_injective (fun X => (L X, R X)) fun X X' eq => Subtype.ext ?_).trans_eq ?_
  · obtain ⟨left, right⟩ : L X = L X' ∧ R X = R X' := Prod.ext_iff.1 eq
    rw [product X, product X', left, right]
  · simp [Matrix, ← pow_mul, ← pow_add, mul_add, mul_comm]

end Rank

/-! ## The expansion -/

variable [Fintype ι] [DecidableEq ι] {k d : ℕ}

variable (E ι k) in
/-- One multiplier for each entry of each equation, with those of the index `s` stacked in one matrix. -/
abbrev Multipliers : Type := ∀ s : ι, Matrix ({t // t ≠ s} × Fin k) (Fin k) E

/-- The matrices with an index other than `s`, one above the other. -/
def others (s : ι) (B : ι → Matrix (Fin k) (Fin d) E) : Matrix ({t // t ≠ s} × Fin k) (Fin d) E :=
  of fun p => B p.1 p.2

variable (D : Matrix (Fin k) (Fin d) E → Matrix (Fin k) (Fin d) E → Prop) (Z : ι → ι → Matrix (Fin k) (Fin k) E)

/-- How far the products `Aₛ Bₜᵀ` are from their prescribed values. -/
def gap (A B : ι → Matrix (Fin k) (Fin d) E) (s : ι) : Matrix (Fin k) ({t // t ≠ s} × Fin k) E :=
  A s * (others s B)ᵀ - of fun i p => Z s p.1 i p.2

/-- The combination of all the equations with the multipliers `Ξ`. -/
def phase (A B : ι → Matrix (Fin k) (Fin d) E) : Multipliers E ι k →ₗ[E] E where
  toFun Ξ := ∑ s, (Ξ s * gap Z A B s).trace
  map_add' := by simp [Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

omit [Fintype E] in
theorem products_of_phase_eq_zero {A B : ι → Matrix (Fin k) (Fin d) E} (zero : phase Z A B = 0) {u v : ι} (ne : u ≠ v) :
    A u * (B v)ᵀ = Z u v := by
  ext i j
  have entry : ∑ s, ((Pi.single u (single (⟨v, ne.symm⟩, j) i 1) : Multipliers E ι k) s * gap Z A B s).trace = 0 :=
    LinearMap.congr_fun zero _
  rw [Finset.sum_eq_single u (fun s _ h => by simp [Pi.single_eq_of_ne h]) (by simp), Pi.single_eq_same,
    trace_single_mul, smul_eq_mul, one_mul] at entry
  exact sub_eq_zero.1 entry

omit [Fintype E] in
/-- The phase is an affine function of `Aₛ`. -/
theorem phase_update (A B : ι → Matrix (Fin k) (Fin d) E) (Ξ : Multipliers E ι k) (s : ι) (a : Matrix (Fin k) (Fin d) E) :
    phase Z (Function.update A s a) B Ξ =
      phase Z (Function.update A s 0) B Ξ + (Ξ s * (a * (others s B)ᵀ)).trace := by
  change ∑ u, _ = ∑ u, _ + _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_right_comm]
  congr 1
  · simp only [gap, Function.update_self, Matrix.zero_mul, Matrix.mul_sub, Matrix.mul_zero, trace_sub, trace_zero]
    ring
  · exact Finset.sum_congr rfl fun u h => by simp [gap, Function.update_of_ne (Finset.ne_of_mem_erase h)]

open Classical in
variable (ψ) in
/-- The term of the expansion with the multipliers `Ξ`. -/
def term (Ξ : Multipliers E ι k) : ℂ :=
  (unif (ι → Matrix (Fin k) (Fin d) E)).cex fun B => (unif (ι → Matrix (Fin k) (Fin d) E)).cex fun A =>
    (if ∀ v, D (A v) (B v) then 1 else 0) * ψ (phase Z A B Ξ)

/-- The main term is a power of the density. -/
theorem term_zero : term ψ D Z 0 = (((twoMatrices E k d).pr fun p => D p.1 p.2) ^ card ι : ℝ) := by
  classical
  rw [twoMatrices, unif_prod_unif, ← pr_unif_forall,
    ← pr_unif_equiv (Equiv.arrowProdEquivProdArrow ι _ _).symm, ← unif_prod_unif, Law.pr_prod', ← Law.cex_ofReal]
  refine Law.cex_congr _ fun B => ?_
  rw [Law.pr_eq, ← Law.cex_ofReal]
  refine Law.cex_congr _ fun A => ?_
  simp [apply_ite Complex.ofReal]

/-- If there is no pattern, then the terms add up to zero. -/
theorem sum_term_eq_zero (primitive : ψ.IsPrimitive)
    (none : ¬∃ A B : ι → Matrix (Fin k) (Fin d) E, (∀ v, D (A v) (B v)) ∧ ∀ u v, u ≠ v → A u * (B v)ᵀ = Z u v) :
    ∑ Ξ, term ψ D Z Ξ = 0 := by
  classical
  simp only [term, ← Law.cex_sum, ← Finset.mul_sum]
  refine (Law.cex_congr _ fun B => (Law.cex_congr _ fun A => ?_).trans (Law.cex_const _ 0)).trans (Law.cex_const _ 0)
  split_ifs with good
  · have cancels := cex_character primitive (phase Z A B)
    rw [ite_eq_right fun zero => none ⟨A, B, good, fun _ _ => products_of_phase_eq_zero Z zero⟩, cex_unif,
      div_eq_zero_iff] at cancels
    rw [cancels.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_zero]
  · exact zero_mul _

/-- A mean over all tuples, with the entry `s` drawn again. -/
theorem cex_update {M : Type} [Finite M] [Nonempty M] (s : ι) (φ : (ι → M) → ℂ) :
    (unif (ι → M)).cex φ = (unif (ι → M)).cex fun x => (unif M).cex fun a => φ (Function.update x s a) := by
  rw [unif_fun]
  conv_lhs => rw [Law.iid, ← Law.pi_resample_one _ s]
  rfl

/-- **A term is small if one of its multipliers has a large rank.** -/
theorem norm_term_sq_le (primitive : ψ.IsPrimitive) (Ξ : Multipliers E ι k) (s : ι) :
    ‖term ψ D Z Ξ‖ ^ 2 ≤ 1 / card E ^ ((Ξ s).rank * d) := by
  classical
  let β : Matrix (Fin k) (Fin d) E →+ (ι → Matrix (Fin k) (Fin d) E) →ₗ[E] E := .mk'
    (fun a =>
      { toFun B := (Ξ s * (a * (others s B)ᵀ)).trace
        map_add' B B' := by
          rw [show others s (B + B') = others s B + others s B' from rfl]
          simp [Matrix.mul_add]
        map_smul' c B := by
          rw [show others s (c • B) = c • others s B from rfl]
          simp })
    fun a a' => LinearMap.ext fun B => by simp [Matrix.add_mul, Matrix.mul_add]
  have vanishes (a : Matrix (Fin k) (Fin d) E) (zero : β a = 0) : Ξ s * a = 0 := by
    ext ⟨t, i⟩ j
    have entry : (Ξ s * (a * (others s (Pi.single t.1 (single i j (1 : E))))ᵀ)).trace = 0 := LinearMap.congr_fun zero _
    have one : others s (Pi.single t.1 (single i j (1 : E))) = single (t, i) j 1 := by
      ext ⟨t', i'⟩ j'
      by_cases same : t' = t
      · subst same
        simp [others, single_apply]
      · simp [others, single_apply, Pi.single_eq_of_ne (Subtype.coe_ne_coe.2 same), Ne.symm same]
    rwa [one, transpose_single, ← Matrix.mul_assoc, trace_mul_single, op_smul_eq_smul, one_smul] at entry
  have rare : (unif _).pr (β · = 0) ≤ 1 / card E ^ ((Ξ s).rank * d) :=
    (Law.pr_mono _ vanishes).trans ((pr_mul_eq_zero_le (Ξ s)).trans_eq (by rw [Fintype.card_fin]))
  rw [term, cex_update s, Law.cex_comm]
  refine (Law.norm_cex_sq_le _ _).trans (Law.ex_le_const _ fun b => ?_)
  rw [Law.cex_congr _ fun B => cex_update s _, Law.cex_comm]
  refine (Law.norm_cex_sq_le _ _).trans (Law.ex_le_const _ fun A => le_trans (le_of_eq ?_)
    ((norm_cex_bilinear_sq_le primitive β (f := fun a => if D a b then 1 else 0)
      (g := fun B => (if ∀ v ≠ s, D (A v) (B v) then 1 else 0) *
        ψ (phase Z (Function.update A s 0) (Function.update B s b) Ξ))
      (fun _ => by split_ifs <;> simp) fun _ => by split_ifs <;> simp).trans rare))
  congr 2
  refine Law.cex_congr _ fun B => ?_
  rw [← Law.cex_const_mul]
  refine Law.cex_congr _ fun a => ?_
  have same : others s (Function.update B s b) = others s B := by
    ext ⟨t, i⟩ j
    simp [others, Function.update_of_ne t.2]
  have split : (∀ v, D (Function.update A s a v) (Function.update B s b v)) ↔ (∀ v ≠ s, D (A v) (B v)) ∧ D a b := by
    refine ⟨fun h => ⟨fun v ne => by simpa [ne] using h v, by simpa using h s⟩, fun h v => ?_⟩
    by_cases eq : v = s
    · simpa [eq] using h.2
    · simpa [eq] using h.1 v eq
  rw [phase_update, same, AddChar.map_add_eq_mul]
  simp only [split]
  change _ = _ * (_ * ψ (Ξ s * (a * (others s B)ᵀ)).trace)
  by_cases first : ∀ v ≠ s, D (A v) (B v) <;> by_cases second : D a b <;> simp [first, second]

/-- Few families of multipliers have all their ranks at most `r`. -/
theorem card_ranks_le (r : ℕ) :
    Nat.card {Ξ : Multipliers E ι k // ∀ s, (Ξ s).rank ≤ r} ≤ card E ^ (card ι ^ 2 * k * r) := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun s (X : Matrix ({t // t ≠ s} × Fin k) (Fin k) E) => X.rank ≤ r)),
    Nat.card_pi]
  refine (Finset.prod_le_pow_card _ _ (card E ^ (card ι * k * r)) fun s _ => (card_rank_le r).trans_eq ?_).trans_eq ?_
  · have pos : 0 < card ι := Fintype.card_pos_iff.2 ⟨s⟩
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  · rw [Finset.card_univ, ← pow_mul]
    congr 1
    ring

omit [DecidableEq ι] in
/-- **Lemma 8.3. Every pattern occurs** among the pairs with the property `D`, unless their density is exponentially small.
The paper has seven indices, and writes `W` and `U` for `A` and `Bᵀ`. -/
theorem exists_pattern
    (dense : 2 * (card E : ℝ) ^ ((card ι : ℝ) ^ 2 * k - d / 2) < ((twoMatrices E k d).pr fun p => D p.1 p.2) ^ card ι) :
    ∃ A B : ι → Matrix (Fin k) (Fin d) E, (∀ v, D (A v) (B v)) ∧ ∀ u v, u ≠ v → A u * (B v)ᵀ = Z u v := by
  classical
  by_contra none
  obtain ⟨ψ, primitive⟩ := AddChar.exists_isPrimitive E
  have pos : (0 : ℝ) < card E := Nat.cast_pos.2 Fintype.card_pos
  set x : ℝ := card E ^ ((card ι : ℝ) ^ 2 * k - d / 2)
  set y : ℝ := card E ^ (-d / 2 : ℝ)
  have xpos : 0 < x := Real.rpow_pos_of_pos pos _
  have ypos : 0 < y := Real.rpow_pos_of_pos pos _
  have xy : card E ^ (card ι ^ 2 * k) * y = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_add pos]
    congr 1
    push_cast
    ring
  have half : x ≤ 1 / 2 := by
    linarith [pow_le_one₀ (n := card ι) (Law.pr_nonneg _ _) (Law.pr_le_one (twoMatrices E k d) fun p => D p.1 p.2)]
  -- Each term is at most `y` to the power of its largest rank.
  have each (Ξ : Multipliers E ι k) (ne : Ξ ≠ 0) :
      ‖term ψ D Z Ξ‖ ≤ ∑ r ∈ Finset.range k, if ∀ s, (Ξ s).rank ≤ r + 1 then y ^ (r + 1) else 0 := by
    obtain ⟨s₀, nonzero⟩ := Function.ne_iff.1 ne
    obtain ⟨s, -, largest⟩ := Finset.exists_max_image Finset.univ (fun s => (Ξ s).rank) ⟨s₀, Finset.mem_univ _⟩
    have positive : 0 < (Ξ s₀).rank := Nat.pos_of_ne_zero fun zero => nonzero <| by
      obtain ⟨L, R, product⟩ := rank_le_iff_exists_mul.1 zero.le
      rw [product]
      ext
      simp [Matrix.mul_apply]
    obtain ⟨r, rank⟩ := Nat.exists_eq_add_one_of_ne_zero (positive.trans_le (largest s₀ (Finset.mem_univ _))).ne'
    have width : r + 1 ≤ k := rank.ge.trans ((Ξ s).rank_le_card_width.trans_eq (Fintype.card_fin k))
    have small : ‖term ψ D Z Ξ‖ ≤ y ^ (r + 1) := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
        ((norm_term_sq_le D Z primitive Ξ s).trans_eq ?_)
      rw [rank, ← pow_mul, ← Real.rpow_natCast y, ← Real.rpow_mul pos.le, one_div, ← Real.rpow_natCast,
        ← Real.rpow_neg pos.le]
      congr 1
      push_cast
      ring
    refine le_trans ?_ (Finset.single_le_sum (fun r _ => by positivity) (Finset.mem_range.2 width))
    rwa [ite_eq_left fun t => rank ▸ largest t (Finset.mem_univ t)]
  have geometric (n : ℕ) : ∑ r ∈ Finset.range n, x ^ (r + 1) ≤ 2 * x := by
    induction n with
    | zero => simp [xpos.le]
    | succ n ih =>
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun r _ => pow_succ' x (r + 1), ← Finset.mul_sum, zero_add,
        pow_one]
      linarith [mul_le_mul_of_nonneg_left (ih.trans (by linarith : 2 * x ≤ 1)) xpos.le]
  have main : term ψ D Z 0 = -∑ Ξ ∈ Finset.univ.erase 0, term ψ D Z Ξ :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ _ (Finset.mem_univ _)).trans (sum_term_eq_zero D Z primitive none))
  refine dense.not_ge ?_
  calc _ ≤ ‖term ψ D Z 0‖ := by rw [term_zero, Complex.norm_real]; exact le_abs_self _
    _ ≤ ∑ Ξ ∈ Finset.univ.erase 0, ‖term ψ D Z Ξ‖ := by rw [main, norm_neg]; exact norm_sum_le _ _
    _ ≤ ∑ Ξ : Multipliers E ι k, ∑ r ∈ Finset.range k, if ∀ s, (Ξ s).rank ≤ r + 1 then y ^ (r + 1) else 0 :=
        (Finset.sum_le_sum fun Ξ h => each Ξ (Finset.ne_of_mem_erase h)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity)
    _ ≤ ∑ r ∈ Finset.range k, x ^ (r + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← xy, mul_pow, ← pow_mul, ← Fintype.card_subtype,
          ← Nat.card_eq_fintype_card]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_ranks_le (r + 1)) (by positivity)
    _ ≤ 2 * x := geometric k

end OneWayActions.LinearGroups

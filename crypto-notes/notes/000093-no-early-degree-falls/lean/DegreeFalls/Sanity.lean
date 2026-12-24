import DegreeFalls.Curve
import DegreeFalls.Falls
import Shared.Probability.Basic
import Shared.ProofSystems.Algebraic
import Shared.ProofSystems.Derivation.Basic

/-!
# The definitions mean what they should

The theorems deny that there are degree falls. This file shows that the notions are not empty: falls do occur, the
derivations and the random systems include the ones that a reader expects, and the hypotheses can be met.
`MinRank/Sanity.lean` does the same for MinRank.
-/

namespace DegreeFalls
open Finset

variable {M n D : ℕ} {F : Fin M → BoolPoly (Fin n)}

/-- The trivial syzygies are syzygies. -/
theorem sum_mul_eq_zero_of_trivial (f : Quadratics M n) {u : Fin M → Λ 𝔽₂ (Fin n)} (h : u ∈ trivialSyzygies f.form) :
    ∑ i, u i * f.form i = 0 := by
  obtain ⟨U, symm, hU⟩ := mem_trivialSyzygies.1 h
  rw [sum_congr rfl fun i hi => by rw [sub_eq_zero.1 (Ideal.mem_bot.1 (hU i hi))], sum_symmetric symm]
  simp [f.graded.mul_self]

/-- **Regularity is the condition in the definition of semi-regular sequences** over `𝔽₂`: modulo the earlier forms,
each form annihilates only its own multiples. Hodges, Molina and Schlather (Definition 2.2) call this
`(D + 1)`-semi-regular. -/
theorem Quadratics.regularUpTo_iff_each (f : Quadratics M n) :
    f.RegularUpTo D ↔ ∀ i, ∀ u ∈ Λ.supported 𝔽₂ {s | #s + 2 ≤ D},
      u * f.form i ∈ Ideal.span (f.form '' Set.Iio i) → u ∈ Ideal.span (f.form '' Set.Iic i) := by
  have step (i : Fin M) : Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f.form (Iic i) ↔
      Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f.form (Iio i) ∧ ∀ u ∈ Λ.supported 𝔽₂ {s | #s + 2 ≤ D},
        u * f.form i ∈ Ideal.span (f.form '' Set.Iio i) → u ∈ Ideal.span (f.form '' Set.Iic i) := by
    rw [← Iio_insert, regular_insert f.graded (isLowerSet_Iic D) (by simp), RegularForm, bot_sup_eq, sup_comm,
      ← Set.Iio_insert (a := i), Set.image_insert_eq, Ideal.span_insert]
    simp [idealOf, piece]
  rw [Quadratics.regularUpTo_iff]
  refine ⟨fun reg i => ((step i).1 (reg.subset f.graded (isLowerSet_Iic D) (subset_univ _))).2, fun each => ?_⟩
  suffices ∀ c ≤ M, Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f.form {i | i.val < c} by simpa using this M le_rfl
  intro c hc
  induction c with
  | zero => simp
  | succ c ih =>
    have := (step ⟨c, hc⟩).2 ⟨by convert ih (Nat.le_of_succ_le hc) using 1; ext; simp [Fin.lt_def], each _⟩
    convert this using 1
    ext
    simp [Fin.le_def, Nat.lt_succ_iff]

/-- What is derived from the equations holds at their solutions. -/
theorem Derivable.sound {P : BoolPoly (Fin n)} (h : Derivable F D P) {x : Fin n → 𝔽₂} (solution : ∀ i, F i x = 0) :
    P x = 0 := by
  induction h with
  | equation i => exact solution i
  | add _ _ hP hQ => rw [Pi.add_apply, hP, hQ, add_zero]
  | mul _ _ _ _ hP => rw [Pi.mul_apply, hP, mul_zero]

open MvPolynomial ProofSystems in
/-- **The derivations include those of the polynomial calculus,** as the shared library defines it: with formal
polynomials, and with the axioms `x² - x` beside the equations. -/
theorem derivable_of_refutable {p : Fin M → MvPolynomial (Fin n) 𝔽₂}
    (refutable : PolynomialCalculus.RefutableInDegree (fun q => (∃ i, q = p i) ∨ ∃ v, q = X v ^ 2 - X v) D) :
    Derivable (fun i x => eval x (p i)) D 1 := by
  obtain ⟨lines, ⟨derivation, one⟩, degrees⟩ := refutable
  let value : MvPolynomial (Fin n) 𝔽₂ →+* BoolPoly (Fin n) := RingHom.pi eval
  let Follows (q : MvPolynomial (Fin n) 𝔽₂) := value q = 0 ∨ Derivable (fun i x => eval x (p i)) D (value q)
  have add {q r} : Follows q → Follows r → Follows (q + r) := by
    rintro (hq | hq) (hr | hr) <;> simp [Follows, hq, hr, Derivable.add]
  have scale (c : 𝔽₂) {q} (hq : Follows q) : Follows (C c * q) := by
    obtain rfl | rfl := (by decide : ∀ c : 𝔽₂, c = 0 ∨ c = 1) c
    exacts [.inl (by simp), by simpa using hq]
  suffices ∀ q ∈ lines, Follows q by simpa [Follows] using this 1 one
  refine derivation.forall_mem_within fun _ _ infers mem _ ih => ?_
  cases infers with
  | given h =>
    obtain ⟨i, rfl⟩ | ⟨v, rfl⟩ := h
    exacts [.inr (.equation i), .inl (by simp [sq, BoolPoly.mul_self])]
  | combine a b q r => exact add (scale a (ih q (by simp))) (scale b (ih r (by simp)))
  | multiply v q =>
    obtain rfl | nonzero := eq_or_ne q 0
    · exact .inl (by simp)
    have low := degrees _ mem
    rw [totalDegree_mul_of_isDomain (X_ne_zero v) nonzero, add_comm] at low
    refine (ih q (by simp)).imp (fun zero => by simp [zero]) fun derivable => ?_
    rw [map_mul]
    exact derivable.mul ⟨q, le_rfl, fun _ => rfl⟩ ⟨X v, le_rfl, fun _ => rfl⟩ low

open MvPolynomial ProofSystems in
/-- So regular quadratic parts allow no refutation in the polynomial calculus within degree `D` (Section 4). -/
theorem Quadratics.RegularUpTo.not_refutable {f : Quadratics M n} (reg : f.RegularUpTo D) (hD : 2 ≤ D)
    {p : Fin M → MvPolynomial (Fin n) 𝔽₂} (parts : f.ArePartsOf fun i x => eval x (p i)) :
    ¬ PolynomialCalculus.RefutableInDegree (fun q => (∃ i, q = p i) ∨ ∃ v, q = X v ^ 2 - X v) D := fun refutable =>
  one_ne_zero (((regularity_excludes_falls n M D f _ hD parts reg).2 1 (derivable_of_refutable refutable)).2 (.const 1))

/-- **Degree falls occur.** A quadratic system without a solution has a fall, and is refuted, within degree `n + 2`. -/
theorem falls_of_unsolvable (quadratic : ∀ i, HasDegreeLE (F i) 2) (unsolvable : ∀ x, ∃ i, F i x = 1) :
    HasDegreeFall F (n + 2) ∧ Derivable F (n + 2) 1 := by
  choose violated h using unsolvable
  let u (i : Fin M) : BoolPoly (Fin n) := fun x => if violated x = i then 1 else 0
  have one : ∑ i, u i * F i = 1 := funext fun x => by simp [u, Finset.sum_apply, h]
  have degree (i) : u i ∈ BoolPoly.supported {s | #s ≤ n} :=
    BoolPoly.mem_supported_iff_monomials.2 fun s _ => by simpa using card_le_univ s
  refine ⟨⟨1, ?_, 1, .const 1, by simp [mac_one]⟩, ?_⟩ <;> rw [← one]
  · exact sum_mem fun i _ => mul_mem_products (A := fun _ => {s | #s + 2 ≤ n + 2}) (by simpa using degree i)
  · have zero : Derivable F (n + 2) (0 * F (violated 0)) :=
      .mul (.equation _) (quadratic _) (.const 0) (add_comm 2 n).le
    exact sum_induction _ _ (fun _ _ => .add) (by simpa using zero) fun i _ =>
      .mul (.equation i) (quadratic i) (BoolPoly.hasDegreeLE_iff.2 (degree i)) (add_comm 2 n).le

/-- **Some systems have a fall at once.** Two different equations with the same quadratic part give one in degree `2`,
however many variables there are. -/
theorem fall_of_same_part {i j : Fin M} (different : F i ≠ F j) (same : HasDegreeLE (F i - F j) 1) (hD : 2 ≤ D) :
    HasDegreeFall F D := by
  have row (i) : F i ∈ Mac F D := Submodule.subset_span ⟨∅, i, hD, (one_mul _).symm⟩
  exact ⟨_, sub_mem (row i) (row j), 1, same, by simpa [mac_one, sub_eq_zero] using different⟩

/-- **The ranges of Theorems 1.1 and 1.2 are not empty,** whatever the constant `C`, and the thresholds in them are
unbounded. Take `n = c²` and `M = c³`. -/
theorem exists_in_range {C : ℝ} (pos : 0 < C) (t : ℝ) :
    ∃ n M : ℕ, 0 < n ∧ 0 < M ∧ C * (n + n) ≤ M ∧ M ≤ (n * n : ℝ) / C ∧ t ≤ n * n / M := by
  obtain ⟨c, hc⟩ := exists_nat_ge (max (2 * C) t)
  obtain ⟨hC, ht⟩ := max_le_iff.1 hc
  have c_pos : (0 : ℝ) < c := by linarith
  have natural : 0 < c := Nat.cast_pos.1 c_pos
  refine ⟨c ^ 2, c ^ 3, by positivity, by positivity, ?_, ?_, ?_⟩ <;> push_cast
  · linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (c : ℝ))]
  · rw [le_div_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_right hC (pow_pos c_pos 3).le, mul_pos pos (pow_pos c_pos 3)]
  · exact ht.trans_eq (by field_simp)

/-- **The inequalities (6.1) can be met** close to the curve of Theorem 1.2: here `mn / M` is about `24`, and
`(√5 + √6)²` is about `22`. -/
theorem curve_example : ∃ f : Bilinears 10385 500 500, f.RegularUpTo 5 6 :=
  examples_from_a_curve 500 500 5 6 47 43 752 11137 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- **The main result covers uniform systems, with or without a planted solution.** Draw `M` uniform polynomials of
degree at most `2`. The probability in `NoEarlyDegreeFalls` bounds the chance that they have a fall, either as they are
or after their constant terms are changed to plant any solution `x`. -/
theorem pr_uniform_or_planted_le :
    (unif (Fin M → lowDegree (Fin n) 𝔽₂ 2)).pr
        (fun F => HasDegreeFall (fun i => (F i).1) D ∨ ∃ x, HasDegreeFall (fun i y => (F i).1 y - (F i).1 x) D)
      ≤ (unif (Quadratics M n)).pr fun f => ∃ F, f.ArePartsOf F ∧ HasDegreeFall F D := by
  let top : (Fin M → lowDegree (Fin n) 𝔽₂ 2) →+ Quadratics M n :=
    .mk' (fun F i s => BoolPoly.coeff s.1 (F i).1) fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
  have quadratic (c : {s : Finset (Fin n) // #s = 2} → 𝔽₂) : HasDegreeLE (∑ s, c s • BoolPoly.monomial s.1) 2 :=
    BoolPoly.hasDegreeLE_iff.2 (sum_mem fun s _ => Submodule.smul_mem _ _ (BoolPoly.monomial_mem_supported s.2.le))
  have coeff (c : {s : Finset (Fin n) // #s = 2} → 𝔽₂) (t) :
      BoolPoly.coeff t.1 (∑ s, c s • BoolPoly.monomial s.1) = c t := by
    simp [BoolPoly.coeff_monomial, ← Subtype.ext_iff]
  have parts (F) : (top F).ArePartsOf fun i => (F i).1 := fun i => by
    refine BoolPoly.hasDegreeLE_iff.2 (BoolPoly.mem_supported.2 fun t (ht : ¬ #t ≤ 1) => ?_)
    by_cases two : #t = 2
    · rw [map_sub, coeff _ ⟨t, two⟩]
      exact sub_self _
    · exact BoolPoly.mem_supported.1 (BoolPoly.hasDegreeLE_iff.1 (HasDegreeLEIn.sub (F i).2 (quadratic _))) t
        (by omega : ¬ #t ≤ 2)
  have onto : Function.Surjective top := fun f => ⟨fun i => ⟨_, quadratic (f i)⟩, funext fun i => funext (coeff (f i))⟩
  rw [← pr_unif_comp (law_of_surjective top onto)]
  refine Law.pr_mono _ ?_
  rintro F (fall | ⟨x, fall⟩)
  · exact ⟨_, parts F, fall⟩
  · exact ⟨_, fun i => (HasDegreeLEIn.sub (parts F i) (.const ((F i).1 x))).congr fun _ => sub_right_comm _ _ _, fall⟩

end DegreeFalls

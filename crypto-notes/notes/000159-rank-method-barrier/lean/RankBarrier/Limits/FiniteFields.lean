import RankBarrier.Limits.Lists
import Shared.Algebra.Fields.Defs
import Shared.LinearAlgebra.Logb

/-!
# From the algebraic closure down to a finite field (Theorem 8.5)

Lemma 8.3 is used twice. First the parameters are moved from the closure into a small extension `L` of `F`, which keeps
`1 - δ` of the rank. Then the output over `L` is replaced by a linear combination of its coordinates over `F`, which keeps
`1 - a/q` of it.
-/

namespace RankBarrier

open MvPolynomial Module

variable {F K ι : Type} [Field F] [Field K] [Algebra F K] {n d a : ℕ} {δ v : ℝ}

theorem kappa_extension : kappa K a δ = kappa F a δ := by rw [kappa, kappa, Algebra.ringChar_eq F K]

/-- A matrix over `F` is a matrix over any extension of `F`. -/
theorem PolyMatrix.exists_extension (N : PolyMatrix F ι a) : ∃ N' : PolyMatrix K ι a, ∀ c : ι → K, N'.rank c = N.rank c :=
  ⟨⟨N.rows, N.cols, N.entries.map (map (algebraMap F K)), fun i j => (totalDegree_map_le _ _).trans (N.degree_le i j)⟩,
    fun c => congrArg Matrix.rank (Matrix.ext fun _ _ => eval_map _ c _)⟩

theorem PolyMatrix.rank_algebraMap (N : PolyMatrix F ι a) (c : ι → F) : N.rank (fun u => algebraMap F K (c u)) = N.rank c :=
  Eq.trans (congrArg Matrix.rank (Matrix.ext fun _ _ => (comp_aeval_apply c (Algebra.ofId F K) _).symm))
    (Matrix.rank_map (algebraMap F K) _)

variable [Fintype F]

variable (F) in
/-- The algebraic closure of a finite field has subfields of every degree. -/
theorem exists_subfield {k : ℕ} (hk : k ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra F L)
    (_ : L →ₐ[F] AlgebraicClosure F), finrank F L = k ∧ Fintype.card L = Fintype.card F ^ k :=
  ⟨FiniteField.ExtensionOfDegree F k, _, _, _, IsAlgClosed.lift, FiniteField.finrank_extensionOfDegree F hk,
    FiniteField.card_extension F hk⟩

/-- **Some coordinate over `F` of a point over `L` keeps `1 - a/q` of the rank.** -/
theorem PolyMatrix.exists_coordinate (N : PolyMatrix F ι a) {L : Type} [Field L] [Fintype L] [Algebra F L] (φ : L →ₐ[F] K)
    (c : ι → L) :
    ∃ π : L →ₗ[F] F, (1 - a / Fintype.card F : ℝ) * N.rank (fun u => φ (c u)) ≤ N.rank fun u => π (c u) := by
  let b := finBasis F L
  let combination (η : Fin (finrank F L) → K) (u : ι) : K := ∑ i, algebraMap F K (b.repr (c u) i) * η i
  obtain ⟨η, large⟩ := (by
    obtain ⟨N', same⟩ := N.exists_extension (K := K)
    simp only [← same]
    simpa only [mul_one] using! (N'.isPolyMap (c := combination) fun u =>
      .sum fun i _ => .const_mul _ (hasDegreeLE_apply i)).exists_subfield_point (algebraMap F K) fun i => φ (b i) :
    ∃ η, (1 - a / Fintype.card F : ℝ) * N.rank (combination fun i => φ (b i)) ≤ N.rank (combination (algebraMap F K ∘ η)))
  have whole : (combination fun i => φ (b i)) = fun u => φ (c u) := _root_.funext fun u => by
    simp only [combination, ← Algebra.smul_def, ← map_smul, ← map_sum, b.sum_repr]
  have part : combination (algebraMap F K ∘ η) = fun u => algebraMap F K ((∑ i, η i • b.coord i) (c u)) :=
    _root_.funext fun u => by simp [combination, LinearMap.sum_apply, mul_comm]
  exact ⟨∑ i, η i • b.coord i, by rwa [whole, part, N.rank_algebraMap] at large⟩

theorem Statements.Standing.two_le (h : Statements.Standing n d a δ) : (2 : ℝ) ≤ a * d / δ :=
  le_trans (by exact_mod_cast Nat.mul_le_mul h.a_pos h.two_le_d) (le_div_self (by positivity) h.δ_pos h.δ_lt_one.le)

/-- An extension of degree `O(log (ad/δ))` has `a(d + 1)/δ` elements. -/
private theorem exists_degree (h : Statements.Standing n d a δ) :
    ∃ k : ℕ, k ≠ 0 ∧ k ≤ 3 * Real.logb 2 (a * d / δ) ∧ a * (d + 1) / δ ≤ 2 ^ k := by
  have two := h.two_le
  obtain ⟨-, hd, ha, hδ, hδ'⟩ := h
  have one : 1 ≤ Real.logb 2 (a * d / δ) := (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).2 (by simpa using two)
  have power : (a * d / δ : ℝ) ≤ 2 ^ ⌈Real.logb 2 (a * d / δ)⌉₊ :=
    (Real.logb_le_iff_le_pow (by norm_num) (by linarith)).1 (Nat.le_ceil _)
  refine ⟨⌈Real.logb 2 (a * d / δ)⌉₊ + 1, by omega, ?_, ?_⟩
  · push_cast
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  · calc _ ≤ (a * (d + d) / δ : ℝ) := by gcongr; exact_mod_cast (by omega : 1 ≤ d)
      _ ≤ _ := by linear_combination 2 * power

/-- **Theorem 8.5 for any model.** It is enough that every coordinate `π f` of an output `f` over a small extension `L` of
`F` is easy over `F`. -/
theorem IsEasyCone.finiteBarrier [AddMonoid ι] {W X : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)}
    {Easy' : AddMonoidAlgebra (AlgebraicClosure F) ι → Prop} {Easy : AddMonoidAlgebra F ι → Prop}
    (cone : IsEasyCone a δ (W (AlgebraicClosure F)) Easy' (X (AlgebraicClosure F)) v)
    (family : IsPolynomialFamily (d + 1) X) (h : Statements.Standing n d a δ) (hq : a < Fintype.card F)
    (descend : ∀ (L : Type) [Field L] [Fintype L] [Algebra F L] (π : L →ₗ[F] F),
      Module.finrank F L ≤ 3 * Real.logb 2 (a * d / δ) → ∀ f ∈ sums (kappa F a δ * v) (X L),
        AddMonoidAlgebra.map π.toAddMonoidHom f ∈ W F ∧ Easy (AddMonoidAlgebra.map π.toAddMonoidHom f)) :
    FiniteBarrier F a δ W Easy := by
  intro N
  obtain ⟨k, pos, small, enough⟩ := exists_degree h
  obtain ⟨L, _, _, _, φ, rfl, card⟩ := exists_subfield F pos
  have loss : ((a * (d + 1) : ℕ) / Fintype.card L : ℝ) ≤ δ := by
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) h.δ_pos.le ((div_le_iff₀' h.δ_pos).1 (le_trans (by simpa using enough) ?_
      (b := 2 ^ finrank F L)))
    exact_mod_cast (Nat.pow_le_pow_left Fintype.one_lt_card _).trans card.ge
  obtain ⟨N', same⟩ := N.exists_extension (K := AlgebraicClosure F)
  obtain ⟨_, Φ, degree, outputs, defeats⟩ := cone.exists_generator family h φ.toRingHom
  obtain ⟨ξ₀, overClosure⟩ := defeats N'
  obtain ⟨ξ, overL⟩ := (N'.isPolyMap degree.coeff).exists_subfield_point φ.toRingHom ξ₀
  obtain ⟨f, hf, output⟩ := outputs ξ
  obtain ⟨π, overF⟩ := N.exists_coordinate φ f.coeff
  obtain ⟨mem, easy⟩ := descend L π small f (kappa_extension (F := F) (K := AlgebraicClosure F) ▸ hf)
  refine ⟨_, mem, easy, fun g hg => ?_⟩
  have hδ : 0 ≤ 1 - δ := sub_nonneg.2 h.δ_lt_one.le
  have ha : (0 : ℝ) ≤ 1 - a / Fintype.card F := sub_nonneg.2 (div_le_one_of_le₀ (Nat.cast_le.2 hq.le) (Nat.cast_nonneg _))
  have overL : (1 - δ) * N'.rank (Φ ξ₀).coeff ≤ N.rank fun u => φ (f.coeff u) := by
    rw [← same]
    rw [← output] at overL
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left loss 1) (Nat.cast_nonneg _)).trans overL
  calc _ = (1 - a / Fintype.card F) * ((1 - δ) * ((1 - δ) * N'.rank g.coeff)) := by rw [same]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (overClosure g hg) hδ).trans overL) ha).trans overF

end RankBarrier

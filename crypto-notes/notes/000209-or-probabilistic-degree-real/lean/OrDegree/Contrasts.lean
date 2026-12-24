import OrDegree.Facts
import OrDegree.Background.ProbabilisticDegree
import Shared.Probability.RandomLinear
import Shared.Probability.Fourier.Abelian
import Shared.Probability.Concentration.Binomial

/-!
# The contrasts: no error, and positive characteristic (Sections 1 and 2.6)

Without error, OR needs full degree. Modulo a prime it needs only bounded degree, and accordingly the growth lemma fails
there: the values of a long sum have nowhere to spread, so its zeros are both common and easy to escape.
-/

namespace OrDegree

open Finset Filter Topology MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F]

/-- An exact polynomial for `1 - OR` is nonzero at just one point, so it has full degree by the Schwartz–Zippel lemma. -/
theorem pdeg_zero_OR : pdeg F 0 (OR ι) = Fintype.card ι := by
  refine le_antisymm (pdeg_le_of_exact le_rfl (hasCubeDegreeLE_card _)) ?_
  obtain ⟨p, degree, error⟩ := exists_optimal F le_rfl (OR ι)
  obtain ⟨P, hP⟩ := p.support_nonempty
  have exact (x) : P x = bit (OR ι x) := not_not.1 (Law.pr_eq_zero_iff.1 ((error x).antisymm (p.pr_nonneg _)) P hP)
  have point : Function.support (fun x => 1 - P x) = {origin} := by
    ext x
    rw [Function.mem_support, Set.mem_singleton_iff, ← OR_eq_false, exact]
    cases OR ι x <;> simp
  have large := schwartz_zippel ((HasDegreeLEIn.const 1).sub (degree P hP)) (point ▸ Set.singleton_nonempty _)
  rw [point, show μ {origin} = _ from pr_unif_eq (origin : ι → Bool),
    one_div_le_one_div (by positivity) (mod_cast Fintype.card_pos)] at large
  simpa [pow_le_pow_iff_right₀] using large

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The `(p - 1)`st power of a random linear form computes OR with error `1 / p`, and `t` of them have error `1 / pᵗ`. -/
theorem pdeg_OR_le_of_charP (t : ℕ) : pdeg F ((1 / p) ^ t) (OR ι) ≤ t * (p - 1) := by
  let P (a : Fin t → ι → ZMod p) (x : ι → Bool) := 1 - ∏ r, (1 - (a r ⬝ᵥ cubePoint x) ^ (p - 1))
  have degree (a) : HasCubeDegreeLE (P a) (t * (p - 1)) :=
    .sub (.const 1) <| .mono (.prod fun r _ => .sub (.const 1) <|
      .pow (.sum fun i _ => (degree_bit i).const_mul (a r i)) (p - 1)) (by simp)
  refine pdeg_le ((unif _).iid (Fin t)) (fun a x => ZMod.castHom dvd_rfl F (P a x)) (fun a _ => (degree a).map _)
    fun x => ?_
  cases value : OR ι x
  · simp [OR_eq_false.1 value, P, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt]
  · obtain ⟨i, hi⟩ := OR_eq_true.1 value
    have ne : (cubePoint x : ι → ZMod p) ≠ 0 := fun h => by simpa [cubePoint, hi] using congrFun h i
    calc _ ≤ ((unif (ι → ZMod p)).iid (Fin t)).pr fun a => ∀ r, a r ⬝ᵥ cubePoint x = 0 := by
          refine Law.pr_mono _ fun a wrong r => by_contra fun hit => wrong ?_
          simp only [P]
          rw [prod_eq_zero (mem_univ r) (by rw [ZMod.pow_card_sub_one_eq_one hit, sub_self]), sub_zero, map_one, bit_true]
      _ = _ := by
          rw [Law.pr_iid_forall _ (· ⬝ᵥ cubePoint x = 0), pr_eq_of_unif (law_dotProduct_left ne), ZMod.card,
            Fintype.card_fin]

/-- A long sum of random bits is nearly uniform modulo `p`, since each of its nontrivial Fourier coefficients is the `n`th
power of a number inside the unit circle. -/
theorem tendsto_pr_sum_eq_zero :
    Tendsto (fun n => (unif (Fin n → Bool)).pr fun x => ∑ i, (bit (x i) : ZMod p) = 0) atTop (𝓝 (1 / p)) := by
  classical
  have fourier (n : ℕ) : (((unif (Fin n → Bool)).pr fun x => ∑ i, (bit (x i) : ZMod p) = 0 : ℝ) : ℂ) =
      (∑ ψ : AddChar (ZMod p) ℂ, ((ψ 1 + 1) / 2) ^ n) / p := by
    have := ((Law.pi fun _ : Fin n => (unif Bool).map (bit (F := ZMod p))).map fun x => ∑ i, x i).mass_eq_sum_charFun 0
    simp only [Law.charFun_sum] at this
    simp only [Law.charFun_map, cex_unif, Law.mass_map] at this
    rw [Law.pi_map, Law.pr_map, ← unif_pi] at this
    simpa [div_pow] using this
  have each (ψ : AddChar (ZMod p) ℂ) : Tendsto (((ψ 1 + 1) / 2) ^ ·) atTop (𝓝 (if ψ = 1 then 1 else 0)) := by
    split_ifs with trivial
    · simp [trivial]
    have ne : ψ 1 ≠ 1 := (AddChar.zmod_char_ne_one_iff p ψ).1 trivial
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    simpa [div_eq_inv_mul, -smul_add] using (norm_midpoint_lt_iff (by simp)).2 ne
  rw [← tendsto_ofReal_iff]
  simpa [fourier] using (tendsto_finsetSum univ fun ψ _ => each ψ).div_const (p : ℂ)

omit [DecidableEq ι] in
theorem mem_supp_sum (c : F) (x : ι → Bool) :
    x ∈ supp (∑ i, X i - C c : MvPolynomial ι F) ↔ ∑ i, (bit (x i) : F) ≠ c := by
  simp [supp, cubePoint, bit, sub_eq_zero]

/-- One free coordinate is enough to escape from a zero of `x₁ + ⋯ + xₙ - c`, over any field. -/
theorem escapeProb_sum (c : F) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : escapeProb (∑ i, X i - C c : MvPolynomial ι F) η =
    (1 - (1 - η) ^ Fintype.card ι) * (unif (ι → Bool)).pr fun x => ∑ i, (bit (x i) : F) = c := by
  have mem := mem_supp_sum (ι := ι) F c
  generalize (∑ i, X i - C c : MvPolynomial ι F) = Q at mem
  have escapes (R : Finset ι) : μ (cylinder (supp Q) R \ supp Q) =
      if Disjoint univ R then 0 else (unif (ι → Bool)).pr fun x => ∑ i, (bit (x i) : F) = c := by
    obtain rfl | ⟨i, hi⟩ := R.eq_empty_or_nonempty
    · simp [μ]
    rw [ite_eq_right (not_disjoint_iff.2 ⟨i, mem_univ i, hi⟩)]
    refine Law.pr_congr _ fun x => ⟨fun h => by simpa [mem] using h.2, fun zero => ?_⟩
    refine ⟨⟨Function.update x i (!x i), (mem _).2 fun zero' => ?_,
      fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hi hj).symm _ _⟩, by simpa [mem]⟩
    have same := sub_eq_zero.2 (zero'.trans zero.symm)
    rw [← sum_sub_distrib, Fintype.sum_eq_single i fun j hj => by simp [hj]] at same
    simpa using bit_injective (sub_eq_zero.1 same)
  simp only [escapeProb, escapes, Law.ex_ite, pr_randomSubset_disjoint h0 h1, card_univ, mul_zero, zero_add]

theorem sum_bit_eq_zero_iff (x : ι → Bool) : ∑ i, (bit (x i) : F) = 0 ↔ ∑ i, (bit (x i) : ZMod p) = 0 := by
  simp only [bit, sum_boole, CharP.cast_eq_zero_iff _ p]

theorem tendsto_escapeProb_sum {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    Tendsto (fun n => escapeProb (∑ i, X i : MvPolynomial (Fin n) F) η) atTop (𝓝 (1 / p)) := by
  have formula (n : ℕ) := escapeProb_sum (ι := Fin n) F 0 h0.le h1
  simp only [map_zero, sub_zero, sum_bit_eq_zero_iff F p] at formula
  have free := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 h1) (sub_lt_self 1 h0)).const_sub 1
  simpa [formula] using free.mul (tendsto_pr_sum_eq_zero p)

/-- The support of a long sum grows by a factor that tends to `p / (p - 1)`, however small `η` is. Lemma 2.1 would bound the
factor by `exp (3 η^(1/3))`. -/
theorem tendsto_growth_sum {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    Tendsto (fun n => ((randomSubset (Fin n) η).ex fun R => μ (cylinder (supp (∑ i, X i : MvPolynomial (Fin n) F)) R)) /
      μ (supp (∑ i, X i : MvPolynomial (Fin n) F))) atTop (𝓝 (p / (p - 1))) := by
  have one : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have support : Tendsto (fun n => μ (supp (∑ i, X i : MvPolynomial (Fin n) F))) atTop (𝓝 (1 - 1 / p)) := by
    refine ((tendsto_pr_sum_eq_zero p).const_sub 1).congr fun n => ?_
    rw [← Law.pr_not]
    exact Law.pr_congr _ fun x => by simpa [sum_bit_eq_zero_iff F p] using (mem_supp_sum F 0 x).symm
  have ne : (1 - 1 / p : ℝ) ≠ 0 := (sub_pos.2 ((div_lt_one (by linarith)).2 one)).ne'
  have limit : (p / (p - 1) : ℝ) = (1 / p + (1 - 1 / p)) / (1 - 1 / p) := by
    rw [add_sub_cancel, one_sub_div (by linarith), one_div_div]
  rw [limit]
  refine (((tendsto_escapeProb_sum F p h0 h1).add support).div support ne).congr fun n => ?_
  simp only [Pi.div_apply, escapeProb, μ_diff (subset_cylinder _ _), Law.ex_sub, Law.ex_const, sub_add_cancel]

end OrDegree

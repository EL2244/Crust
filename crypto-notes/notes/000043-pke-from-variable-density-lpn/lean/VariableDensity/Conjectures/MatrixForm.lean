import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Triangular
import VariableDensity.Monotonicity
import VariableDensity.Statements

/-!
# The assumption as a problem about a matrix (Section 2.1)

With each string written as a run, a label is the inner product of a row and a secret, both of variable density. Boyle et al.
state their Conjecture 6.3 for this matrix problem, and the paper reads it as a statement about circuits that are given the
strings themselves. A small circuit sees more that way, since it cannot read a long run.

Nothing is lost by that reading. The matrix form also gives our assumption, for a smaller multiple `d` of `n` in place of
`D`: the runs of at most `2 ^ d` bits can be turned back into strings, and the longer strings almost never match.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter Finset Matrix

variable {w D d q Q S : ℕ} {ε : ℝ}

/-- **The function is almost LPN already.** A label is a sum of entries at secret positions, one for each string of the
key. -/
theorem F_eq_dotProduct (k x : Strings w D) : F k x = runs x ⬝ᵥ runs k := by
  simp only [F, dotProduct, runs, Fintype.sum_prod_type, Fintype.sum_sigma, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]

/-! ## Keeping the strings of at most `d` bits -/

/-- A key or an input without its strings of more than `d` bits. -/
def truncate (le : d ≤ D) (x : Strings w D) : Strings w d := fun j => Fin.take d le (x j)

theorem law_truncate (le : d ≤ D) : law (truncate (w := w) le) = unif _ :=
  law_pi_unif (X := fun _ (x : (i : Fin D) → Str (i + 1)) (i : Fin d) => (x (i.castLE le) : Str (i + 1))) fun _ => by
    rw [law, unif_pi, unif_pi]
    exact Law.pi_map_comp _ (Fin.castLE_injective le)

theorem truncate_rarely_matters (le : d ≤ D) (k : Strings w D) :
    ((unif _).pr fun x => F (truncate le k) (truncate le x) ≠ F k x) ≤ w * D / 2 ^ d :=
  calc _ ≤ (unif (Strings w D)).pr fun x => ∃ p : Fin w × Fin D, d ≤ p.2 ∧ x p.1 p.2 = k p.1 p.2 :=
        Law.pr_mono _ fun x differ => by_contra fun none => differ <| sum_congr rfl fun j _ =>
          Fintype.sum_of_injective _ (Fin.castLE_injective le) _ _
            (fun i long => ite_eq_right fun same => none ⟨(j, i), not_lt.1 fun lt => long ⟨⟨i, lt⟩, rfl⟩, same⟩) fun _ => rfl
    _ ≤ Fintype.card (Fin w × Fin D) * (1 / 2 ^ d) := Law.pr_exists_le_card_mul_const _ fun (j, i) => by
        by_cases long : d ≤ i
        · have uniform : (law fun x : Strings w D => x j i) = unif _ :=
            (law_comp (law_apply (K := fun _ : Fin w => (i : Fin D) → Str (i + 1)) j) (· i)).trans (law_apply i)
          simp only [long, true_and, pr_eq_of_unif uniform]
          exact one_div_le_one_div_of_le (by positivity) (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) long.step)
        · simp [long]
    _ = _ := by simp [div_eq_mul_inv]

/-- From the matrix problem to the function, at one length. -/
theorem samples_indist_of_matrix (le : d ≤ D) (few : q ≤ Q)
    (hard : (matrixProblem w D Q).DecisionHard (S + q * (w * (d * (d * 2 ^ d)))) ε) :
    samples w d q ≈[S, q * (w * D / 2 ^ d) + ε] unif _ := by
  let inputs (x : Fin Q → Strings w D) (s : Fin q) := truncate le (x (s.castLE few))
  have uniform : law inputs = unif _ :=
    (law_comp (law_restrict (Fin.castLE_injective few)) fun x s => truncate le (x s)).trans
      (law_pi_unif fun _ => law_truncate le)
  -- A circuit turns the short runs of the first `q` rows back into strings.
  let decode (z : Matrix (Fin Q) (Fin w × Σ i : Fin D, Str (i + 1)) F2 × Str Q) (s : Fin q) : Strings w d × F2 :=
    (fun j i b => ∑ u : Str (i + 1), u b * z.1 (s.castLE few) ⟨j, i.castLE le, u⟩, z.2 (s.castLE few))
  have decode_runs (x y) : decode (.of fun s => runs (x s), y) = fun s => (inputs x s, y (s.castLE few)) :=
    funext fun s => Prod.ext (funext fun j => funext fun i => funext fun b =>
      show ∑ u : Str (i + 1), u b * (if inputs x s j i = u then 1 else 0) = _ by simp) rfl
  have cheap : HasCirc decode (q * (w * (d * (d * 2 ^ d)))) := by
    refine (HasCirc.pi_const fun s => .prodMk (t := 0) (.pi_const fun j => .pi_const (s := d * 2 ^ d) fun i => ?_)
      (IsProj.hasCirc (by fun_prop))).mono (by simp)
    refine (HasCirc.pi_const fun b => .sum (s := 0) univ fun u _ =>
      ((Noise.isProj_entry IsProj.id.fst _ _).const_mul _).hasCirc).mono ?_
    simpa using Nat.mul_le_mul i.isLt (Nat.pow_le_pow_right two_pos i.isLt)
  -- Uniform labels then give uniform pairs, and true labels give samples whose labels still count the long strings.
  have ideal : ((matrixProblem w D Q).matrix.prod (unif _)).map decode = unif _ :=
    calc _ = ((law inputs).prod (law fun (y : Str Q) (s : Fin q) => y (s.castLE few))).map fun z s => (z.1 s, z.2 s) :=
          (unif _).bind_congr fun x => (unif _).map_congr (decode_runs x)
      _ = _ := by
        rw [uniform, law_restrict (Fin.castLE_injective few), unif_prod_unif]
        exact law_pi_pair_unif (X := fun _ z => z) fun _ => law_id
  have real : (matrixProblem w D Q).sample.map decode =
      (unif (Strings w D)).bind fun k => law fun x s => (inputs x s, F k (x (s.castLE few))) := by
    simp only [NoisyEquations.sample_eq, matrixProblem, Law.map_bind, Law.bind_map, Law.map_pure, decode_runs, add_zero,
      F_eq_dotProduct]
    exact Law.bind_comm _ _ _
  -- In each of the `q` samples, the long strings rarely matter.
  refine Indist.trans (Close.indist ?_) (ideal ▸ Indist.map hard cheap le_rfl)
  simp only [real, samples, examples, ← law_truncate (w := w) le, law_bind, ← law_comp uniform]
  refine .bind _ fun k => (close_map_map _ _ _).mono ?_
  simpa [funext_iff] using (unif (Fin Q → Strings w D)).pr_exists_le_card_mul_const fun s : Fin q =>
    (pr_unif_comp (law_apply (K := fun _ => Strings w D) (s.castLE few)) _).trans_le (truncate_rarely_matters le k)

/-- The total advantage, when `X = 2 ^ (ε n)` bounds the samples and everything polynomial, and `2 ^ d` is about `X ^ 5`. -/
theorem matrix_advantage_le {X C : ℝ} {n : ℕ} (large : 3 ≤ X ∧ C ≤ X ∧ w ≤ X ∧ D ≤ X ∧ d ≤ X) (few : q ≤ X)
    (long : X ^ 5 ≤ 2 ^ d) (short : 2 ^ d ≤ X ^ 6) (hard : X ^ 13 ≤ 2 ^ n) :
    q * (w * D / 2 ^ d) + C * (q + q * (w * (d * (d * 2 ^ d))) : ℕ) / 2 ^ n ≤ X⁻¹ := by
  obtain ⟨three, _, _, _, _⟩ := large
  have : q ≤ X ^ 10 := few.trans (le_self_pow₀ (by linarith only [three]) (by norm_num))
  calc _ ≤ X * (X * X / X ^ 5) + X * (X ^ 10 + X * (X * (X * (X * X ^ 6)))) / X ^ 13 := by push_cast; gcongr
    _ ≤ _ := by field_simp; linarith only [three]

/-- **Conjecture 6.3 for the matrix problem, read for circuits, gives the assumption.** -/
theorem FirstConjectureForMatrices.variableDensityLPN (first : FirstConjectureForMatrices) : VariableDensityLPN := by
  obtain ⟨c₁, c₁_pos, c₂, c₂_pos, C, conjecture⟩ := first
  obtain ⟨ε, ε_pos, small⟩ := exists_pos_mul_lt (lt_min c₂_pos one_pos) 13
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ ε * n ∧ 3 ≤ (2 : ℝ) ^ (ε * n) ∧ C ≤ (2 : ℝ) ^ (ε * n) ∧ ⌈c₁ * n⌉₊ ≤ (2 : ℝ) ^ (ε * n) ∧
      ⌈c₂ * n⌉₊ ≤ (2 : ℝ) ^ (ε * n) ∧ ⌈5 * ε * n⌉₊ ≤ (2 : ℝ) ^ (ε * n) := by clear conjecture small; growth
  refine ⟨ε, ε_pos, c₁, c₁_pos, 5 * ε, by positivity, ?_⟩
  filter_upwards [conjecture, large] with n conjecture ⟨one, large⟩
  have below_c₂ := mul_le_mul_of_nonneg_right (lt_min_iff.1 small).1.le n.cast_nonneg
  have below_one := mul_le_mul_of_nonneg_right (lt_min_iff.1 small).2.le n.cast_nonneg
  have few : size (ε * n) ≤ 2 ^ ⌈c₂ * n⌉₊ := size_le_two_pow (by linarith only [below_c₂, one, Nat.le_ceil (c₂ * n)])
  refine (samples_indist_of_matrix (Nat.ceil_mono (by linarith only [below_c₂, one])) few
    (conjecture _ (Nat.le_add_right_of_le (one_le_size (by linarith only [one]))))).mono le_rfl ?_
  rw [Real.rpow_neg zero_le_two]
  apply matrix_advantage_le large (size_le _) <;>
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Real.rpow_le_rpow_left_iff one_lt_two] <;>
    push_cast
  · linarith only [Nat.le_ceil (5 * ε * n)]
  · linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * ε * n), one]
  · linarith only [below_one]

end VariableDensity

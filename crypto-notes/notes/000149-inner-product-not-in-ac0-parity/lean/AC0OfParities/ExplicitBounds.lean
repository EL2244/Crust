import AC0OfParities.Statements
import AC0OfParities.Weights

/-!
# The explicit bounds

It remains to choose the weights. With all weights 1 we get Theorem 7.1(i). With weight 1 on `x` and weight `D` on `y` we get
Theorem 7.1(ii), and for `D = 1` this is Theorem 6.1. Lemmas 2.3 and 3.1 are the mask and the matching for `D = 1`.
-/

noncomputable section

namespace AC0OfParities

variable {m D : ℕ}

/-! ## The generalized inner product -/

theorem farFromPolynomials_GIP [NeZero D] (hm : 1 ≤ m) :
    FarFromPolynomials (polynomials _ D) (GIP m (D + 1)) (m / (2 ^ D * D ^ 2)) := by
  have total (_ : Fin m) : ∑ _ : Fin (D + 1), 1 = D + 1 := by simp
  rw [← div_div, div_eq_inv_mul (m : ℝ)]
  refine farFromPolynomials_of_weights total (Equiv.curry _ _ _).symm (fun _ => rfl) (fun p hp => ?_) (N := 2 ^ D * 2) (by simp)
    (fun n hn i => ?_) hm
  · exact (blocks total).sign_mem (n := 1) (fun v : Fin m × Fin (D + 1) => variable_mem total v.1 v.2) hp (by simp)
  · simpa only [div_eq_inv_mul] using mass_walk_le (Fintype.card_fin _) hn i

/-- **Theorem 7.1(i).** -/
theorem hard_for_polynomials : HardForPolynomials := fun _ D hm hD =>
  have : NeZero D := .of_pos hD
  (farFromPolynomials_GIP hm).hard (sumClosed_polynomials _ _) (by positivity)

/-! ## Inner product -/

/-- The variables of inner product, arranged in pairs. -/
def pairs (m : ℕ) : (Fin m → Fin 2 → ZMod 2) ≃ (Fin m ⊕ Fin m → ZMod 2) where
  toFun z := Sum.elim (z · 0) (z · 1)
  invFun z i := ![z (.inl i), z (.inr i)]
  left_inv z := by funext i j; fin_cases j <;> rfl
  right_inv z := by funext v; cases v <;> rfl

theorem IP_pairs (z : Fin m → Fin 2 → ZMod 2) : IP m (pairs m z) = ∑ i, ∏ j, z i j := by simp [IP, pairs]

/-- Each `xᵢ` has weight 1 and each `yᵢ` has weight `D`. -/
theorem pair_weights (m D : ℕ) (_ : Fin m) : ∑ j, ![1, D] j = D + 1 := by simp [add_comm]

theorem sign_mem_of_split [NeZero D] {a} (ha : a ∈ splitPolynomials m D 1) :
    (asSign fun z => a (pairs m z)) ∈ (blocks (pair_weights m D)).Λ := by
  obtain ⟨p, hp, q, hq, rfl⟩ := ha
  convert mul_mem ((blocks (pair_weights m D)).sign_mem (x := fun z i => z i 0) (variable_mem _ · 0) hp (by simp))
    ((blocks (pair_weights m D)).sign_mem (x := fun z i => z i 1) (variable_mem _ · 1) hq (by simp))
  exact funext fun z => bitSign_add _ _

theorem farFromPolynomials_IP [NeZero D] (hm : 1 ≤ m) {A} (hA : A ⊆ splitPolynomials m D 1) :
    FarFromPolynomials A (IP m) (2 * m / D ^ 2) :=
  farFromPolynomials_of_weights (pair_weights m D) (pairs m) IP_pairs (fun _ ha => sign_mem_of_split (hA ha)) (N := 1) (by simp)
    (fun n hn i => (mass_walk_pair_le (Fintype.card_fin 2) i).trans (by gcongr; linarith)) hm

/-- **Theorem 7.1(ii).** -/
theorem hard_for_split_polynomials : HardForSplitPolynomials := fun _ D hm hD =>
  have : NeZero D := .of_pos hD
  (farFromPolynomials_IP hm subset_rfl).hard (sumClosed_splitPolynomials _ _ _) (by positivity)

/-- A parity of `(x, y)` is a parity of `x` plus a parity of `y`. -/
theorem parities_subset_split : parities (Fin m ⊕ Fin m) ⊆ splitPolynomials m 1 1 := fun p hp => by
  obtain ⟨a, c, eq⟩ := hasDegreeLEIn_one_iff.1 hp
  refine ⟨_, HasDegreeLEIn.affine .univ (a ∘ .inl) 0, _, HasDegreeLEIn.affine .univ (a ∘ .inr) c, funext fun z => ?_⟩
  simp [eq, add_assoc]

theorem farFromPolynomials_parities {m : ℕ} (hm : 1 ≤ m) : FarFromPolynomials (parities _) (IP m) (2 * m) := by
  simpa using farFromPolynomials_IP hm parities_subset_split

/-- **Theorem 6.1.** -/
theorem hard_for_parities : HardForParities := fun _ hm =>
  (farFromPolynomials_parities hm).hard (sumClosed_polynomials _ _) (by positivity)

/-! ## Granular functions -/

/-- By Fourier inversion, a function with integer Fourier coefficients lies in `Λ`. -/
theorem Granular.smul_mem {w : ℕ} {F : (Fin m ⊕ Fin m → ZMod 2) → ℝ} (hF : Granular w F) :
    (ϖ 1 ^ w • fun z => F (pairs m z)) ∈ (blocks (pair_weights m 1)).Λ := by
  choose n hn using hF
  have character (a : Fin m ⊕ Fin m → ZMod 2) : (a ⬝ᵥ ·) ∈ parities _ :=
    HasDegreeLEIn.sum fun v _ => (hasDegreeLE_apply v).const_mul (a v)
  convert sum_mem (t := .univ) fun a _ =>
    mul_mem (intCast_mem _ (n a)) (sign_mem_of_split (parities_subset_split (character a))) using 1
  funext z
  simp [ϖ, ← Cube.sum_coeffAt_mul_bitSign F (pairs m z), Finset.mul_sum, ← mul_assoc, hn, asSign]

/-- **Lemma 2.3.** -/
theorem granular_agreement : GranularAgreement := fun m w F hF => by
  have agree : ((unif _).pr fun z => F z = bitSign (IP m z)) ≤ (walk (Fin 2) m).pr (· ≤ w) := by
    simp only [← pr_unif_equiv (pairs m), IP_pairs]
    exact (blocks (pair_weights m 1)).pr_eq_sign_le hF.smul_mem
  refine ⟨?_, agree.trans (by simpa only [mul_one_div] using pr_walk_le (mass_walk_pair_le (m := m) (Fintype.card_fin 2)) w)⟩
  have differ := sub_le_sub_left agree 1
  simp only [← Law.pr_not, not_le] at differ
  rw [pr_lt_walk_pair (Fintype.card_fin 2), pr_unif', BitType.card_cube, Fintype.card_sum, Fintype.card_fin, ← two_mul,
    Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff_of_pos_right (by positivity)] at differ
  exact Nat.cast_le.1 differ

/-- **Lemma 3.1.** -/
theorem granular_xor_lemma : GranularXorLemma := fun m w P hP => by
  have long (n) (hn : 32 * (w + 1) ^ 2 ≤ n) : (walk (Fin 2) n).pr (|·| ≤ (2 * w : ℕ)) ≤ 1 / 2 := by
    have root : (8 * w + 8 : ℝ) ≤ √(2 * n + 1) := Real.le_sqrt_of_sq_le (by norm_cast; linarith)
    exact pr_abs_walk_le_half (mass_walk_pair_le (Fintype.card_fin 2)) (by push_cast; linarith)
  simp only [← pr_unif_equiv (pairs m), IP_pairs]
  exact AdaptedBasis.pr_eq_bit_le_half_pow (δ := step) _ (fun _ => rfl) le_rfl hP.smul_mem long (Nat.div_mul_le_self _ _)

end AC0OfParities

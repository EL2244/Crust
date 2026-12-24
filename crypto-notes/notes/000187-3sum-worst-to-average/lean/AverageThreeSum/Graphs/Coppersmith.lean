import AverageThreeSum.Graphs.Coppersmith.Rank
import AverageThreeSum.Statements
import Shared.LinearAlgebra.Exponents
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.HammingBall

/-!
# Some thin products do take nearly quadratic time

Coppersmith (1982) proved `ThinProducts α` for `α = 0.172`. We prove the weaker case `α = 0.14`, from an identity of
Schönhage (1981).

A column times a row of length 3 takes nine multiplications. With a tenth, an approximate algorithm also gives an inner
product of length 4. The Kronecker product of `10 k` copies of this algorithm does many separate products of a
`3 ^ (9 k) × 4 ^ k` matrix and one of the transposed shape. Up to a factor that is polynomial in `k`, their results have
as many entries as the algorithm has multiplications. Recursion gives one large product at the same rate. So we can take
`α = log 4 / (9 log 3)`, which is just over 0.14.
-/

noncomputable section
namespace AverageThreeSum
open Shared Filter Finset Polynomial

/-! ## Schönhage's identity -/

/-- An outer product of length 3, beside an inner product of length 4. -/
def outerAndInner : Fin 3 ⊕ Fin 4 → Fin 3 ⊕ Fin 4 → (Fin 3 × Fin 3) ⊕ Unit → ℚ
  | .inl i, .inl j, .inl p => if p.1 = i ∧ p.2 = j then 1 else 0
  | .inr k, .inr k', .inr _ => if k = k' then 1 else 0
  | _, _, _ => 0

/-- The two vectors of an inner product can be spread over `3 × 3` matrices with the same inner product, such that each
column of the first and each row of the second has sum zero. -/
private theorem exists_spread : ∃ u v : Fin 4 → Fin 3 × Fin 3 → ℚ, (∀ k j, ∑ i, u k (i, j) = 0) ∧
    (∀ k i, ∑ j, v k (i, j) = 0) ∧ ∀ k k', ∑ p, u k p * v k' p = if k = k' then 1 else 0 := by
  let difference (a : ℕ) (i : Fin 3) : ℚ := if i = a then 1 else if i = 2 then -1 else 0
  refine ⟨fun k p => if p.2.val = k % 2 then difference (k / 2) p.1 else 0,
    fun k p => if p.1.val = k / 2 then difference (k % 2) p.2 else 0, ?_⟩
  decide +kernel +zetaReduce

/-- The entry `i` of a vector of the outer product, plus `X` times a linear form in a vector of the inner product. -/
private def perturbed (i : Fin 3) (form : Fin 4 → ℚ) : Fin 3 ⊕ Fin 4 → ℚ[X] :=
  Sum.elim (if i = · then 1 else 0) fun k => monomial 1 (form k)

private theorem coeff_perturbed (i form x) : (perturbed i form x).coeff 0 = if .inl i = x then 1 else 0 := by
  rcases x with j | k
  · by_cases same : i = j <;> simp [perturbed, same]
  · exact coeff_monomial_of_ne _ zero_ne_one

/-- Nine products of perturbed entries approximate the outer product. Their sum exceeds a tenth product, that of the
sums of the entries, by `X²` times the inner product. -/
theorem approximable_outerAndInner : Approximable 2 10 outerAndInner := by
  obtain ⟨u, v, columns, rows, inner⟩ := exists_spread
  let a (s : Option (Fin 3 × Fin 3)) : Fin 3 ⊕ Fin 4 → ℚ[X] := s.elim (Sum.elim 1 0) fun p => perturbed p.1 (u · p)
  let b (s : Option (Fin 3 × Fin 3)) : Fin 3 ⊕ Fin 4 → ℚ[X] := s.elim (Sum.elim 1 0) fun p => perturbed p.2 (v · p)
  let c (s : Option (Fin 3 × Fin 3)) : (Fin 3 × Fin 3) ⊕ Unit → ℚ[X] :=
    Sum.elim (if s = some · then X ^ 2 else 0) fun _ => s.elim (-1) 1
  refine ⟨_, tensorRank_le_card a b c fun _ _ _ => rfl, fun x y z => ?_⟩
  rcases z with p | z
  · refine ⟨a p x * b p y, by rw [mul_comm (X ^ 2)]; simp [c], ?_⟩
    simp only [a, b, Option.elim_some, mul_coeff_zero, coeff_perturbed, ite_zero_mul_ite_zero]
    cases x <;> cases y <;> simp [outerAndInner]
  · refine ⟨C _, ?_, coeff_C_zero⟩
    simp only [Fintype.sum_option, a, b, c, Option.elim, Sum.elim_inr, Pi.one_apply, mul_one]
    rcases x with i | k <;> rcases y with j | k' <;> simp only [perturbed, outerAndInner, Sum.elim_inl, Sum.elim_inr]
    · simp [Fintype.sum_prod_type]
    · simp [Fintype.sum_prod_type_right, ← map_sum, rows]
    · simp [Fintype.sum_prod_type, ← map_sum, columns]
    · simp only [monomial_mul_monomial, ← map_sum, inner, X_pow_mul_C, C_mul_X_pow_eq_monomial]
      simp

/-! ## Its powers -/

private theorem isLeft_of_ne_zero {x y z} (term : outerAndInner x y z ≠ 0) :
    x.isLeft = y.isLeft ∧ x.isLeft = z.isLeft := by
  cases x <;> cases y <;> cases z <;> simp_all [outerAndInner]

/-- Taking the outer product in `m` of the factors and the inner product in the other `k` gives a product of matrices.
Different choices of the `m` factors have no variable in common. -/
theorem sideBySide_le_power (m k : ℕ) :
    tensorRank (sideBySide {s : Finset (Fin (m + k)) // #s = m} (matMulTensor ℚ (3 ^ m) (4 ^ k) (3 ^ m))) ≤
      tensorRank (kroneckerPower (m + k) outerAndInner) := by
  have split (s : {s : Finset (Fin (m + k)) // #s = m}) :
      ∃ e : Fin (m + k) ≃ Fin m ⊕ Fin k, ∀ t, t ∈ s.val ↔ (e t).isLeft := by
    have rest : #s.valᶜ = k := by simp [card_compl, s.2]
    refine ⟨(finSumEquivOfFinset s.2 rest).symm, (finSumEquivOfFinset s.2 rest).surjective.forall.2 fun t => ?_⟩
    rw [Equiv.symm_apply_apply]
    cases t <;> simp [mem_compl.1 (orderEmbOfFin_mem _ rest _)]
  have numeral (b n : ℕ) : ∃ digit : Fin (b ^ n) → Fin n → Fin b, ∀ v w, (∀ i, digit v i = digit w i) ↔ v = w :=
    ⟨_, fun _ _ => funext_iff.symm.trans finFunctionFinEquiv.symm.injective.eq_iff⟩
  choose e chosen using split
  choose digit same using numeral
  refine tensorRank_le_of_eq_comp (fun x t => (e x.1 t).map (digit _ _ x.2.1) (digit _ _ x.2.2))
    (fun y t => (e y.1 t).map (digit _ _ y.2.2) (digit _ _ y.2.1))
    (fun z t => (e z.1 t).map (fun i => (digit _ _ z.2.2 i, digit _ _ z.2.1 i)) fun _ => ()) ?_
  rintro ⟨s, x⟩ ⟨s', y⟩ ⟨s'', z⟩
  by_cases equal : s = s' ∧ s = s''
  · obtain ⟨rfl, rfl⟩ := equal
    rw [kroneckerPower, ← (e s).symm.prod_comp]
    simp only [sideBySide, matMulTensor, and_self, ite_true, Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.map_inl,
      Sum.map_inr, outerAndInner, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one, forall_and, same]
    exact if_congr (by tauto) rfl rfl
  · refine (ite_eq_right equal).trans (Eq.symm (by_contra fun nonzero => equal ?_))
    have sides (t : Fin (m + k)) := isLeft_of_ne_zero (prod_ne_zero_iff.1 nonzero t (mem_univ t))
    simp only [Sum.isLeft_map] at sides
    simp only [Subtype.ext_iff, Finset.ext_iff, chosen, ← sides, implies_true, and_self]

/-- In the expansion of `(9 + 1) ^ (10 k)`, the largest term is the one with `9 k` nines. -/
private theorem ten_pow_le {k : ℕ} (pos : 0 < k) :
    10 ^ (9 * k + k) ≤ (9 * k + k + 1) * ((9 * k + k).choose (9 * k) * 9 ^ (9 * k)) := by
  have mode := inv_le_mass_binomial_mean (Nat.le_add_right (9 * k) k)
  rw [show ((9 * k : ℕ) / (9 * k + k : ℕ) : ℝ) = 9 / 10 by push_cast; field_simp; norm_num,
    mass_binomial (by norm_num) (by norm_num), Nat.add_sub_cancel_left, show (1 - 9 / 10 : ℝ) = 1 / 10 by norm_num,
    div_pow, div_pow, div_mul_div_comm, one_pow, mul_one, ← pow_add, ← mul_div_assoc, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)] at mode
  exact_mod_cast mode

/-- Each level of the recursion takes only `O(k³)` multiplications for an entry of its result. -/
theorem exists_recursion {k : ℕ} (pos : 0 < k) : ∃ s, ∀ j,
    matMulRank ℚ ((3 ^ (9 * k)) ^ j) ((4 ^ k) ^ j) ((3 ^ (9 * k)) ^ j) ≤ ((20 * k + 1) ^ 3 * 9 ^ (9 * k)) ^ j * s := by
  have choices := Fintype.card_finset_len (α := Fin (9 * k + k)) (9 * k)
  rw [Fintype.card_fin] at choices
  have := Fintype.card_pos_iff.1 ((Nat.choose_pos (Nat.le_add_right ..)).trans_eq choices.symm)
  refine ⟨_, matMulRank_pow_le_of_batch ((sideBySide_le_power (9 * k) k).trans ?_)⟩
  calc _ ≤ (2 * (9 * k + k) + 1) ^ 2 * 10 ^ (9 * k + k) := (approximable_outerAndInner.power _).rank_le
    _ ≤ (20 * k + 1) ^ 2 * ((20 * k + 1) * ((9 * k + k).choose (9 * k) * 9 ^ (9 * k))) :=
      Nat.mul_le_mul (by gcongr ?_ ^ 2; omega) ((ten_pow_le pos).trans (by gcongr; omega))
    _ = _ := by rw [choices]; ring

/-! ## The exponent -/

/-- It is enough to multiply matrices whose sizes are powers of fixed numbers. -/
theorem exponentAtMost_of_powers {A B q s : ℕ} {α w : ℝ} (base : 1 < A) (nonneg : 0 ≤ α ∧ 0 ≤ w)
    (wide : (A : ℝ) ^ α ≤ B) (few : q ≤ (A : ℝ) ^ w) (rank : ∀ j, matMulRank ℚ (A ^ j) (B ^ j) (A ^ j) ≤ q ^ j * s) :
    ExponentAtMost (fun n => matMulRank ℚ n ⌊(n : ℝ) ^ α⌋₊ n) w := by
  obtain ⟨_, _⟩ := nonneg
  refine .of_le_mul (s * (A : ℝ) ^ w) fun δ pos => (eventually_ge_atTop 1).mono fun n one => ?_
  obtain ⟨j, below, above⟩ := exists_nat_pow_near (Nat.one_le_cast (α := ℝ).2 one) (Nat.one_lt_cast.2 base)
  have outer : n ≤ A ^ (j + 1) := by exact_mod_cast above.le
  have inner : ⌊(n : ℝ) ^ α⌋₊ ≤ B ^ (j + 1) := Nat.floor_le_of_le <|
    calc _ ≤ ((A : ℝ) ^ (j + 1)) ^ α := by gcongr
      _ ≤ _ := by rw [← Real.rpow_pow_comm A.cast_nonneg, Nat.cast_pow]; gcongr
  calc _ ≤ (q : ℝ) ^ (j + 1) * s := by exact_mod_cast (matMulRank_mono ℚ outer inner outer).trans (rank _)
    _ ≤ ((A : ℝ) ^ w) ^ (j + 1) * s := by gcongr
    _ = s * (A : ℝ) ^ w * ((A : ℝ) ^ j) ^ w := by rw [← Real.rpow_pow_comm A.cast_nonneg]; ring
    _ ≤ s * (A : ℝ) ^ w * (n : ℝ) ^ w := by gcongr
    _ ≤ _ := by gcongr; exacts [Nat.one_le_cast.2 one, by linarith]

/-- **Coppersmith's theorem, for `α = 0.14`.** For large `k`, the factor `O(k³)` is a tiny power of the size. -/
theorem some_thin_products : SomeThinProducts := .of_forall_pos fun δ (slack : 0 < δ) => by
  have large : ∀ᶠ k : ℕ in atTop, 0 < k ∧ (20 * k + 1 : ℝ) ^ 3 ≤ ((3 : ℝ) ^ (9 * k)) ^ δ := by growth
  obtain ⟨k, pos, small⟩ := large.exists
  obtain ⟨s, rank⟩ := exists_recursion pos
  refine exponentAtMost_of_powers (Nat.one_lt_pow (by omega) (by omega)) ⟨by norm_num, by linarith⟩ ?wide ?few rank
  case wide =>
    push_cast
    rw [pow_mul, ← Real.rpow_pow_comm (by norm_num)]
    gcongr
    numerical
  case few =>
    push_cast
    rw [add_comm 2, Real.rpow_add (by positivity), Real.rpow_two, pow_right_comm _ _ 2]
    gcongr
    norm_num

end AverageThreeSum

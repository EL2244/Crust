import Shared.Algebra.Codes.Independence
import Shared.Probability.Independence
import Shared.Probability.Concentration.Chebyshev

/-! # Hashing a cluster into every cell (Lemma 15.3)

The points are hashed by a polynomial, and cell `j` consists of the points whose values lie in the `j`-th interval of length
`s`. For any large family of disjoint small sets, some polynomial puts a whole member into each of the first `y` cells. The
field has prime order here, where the paper takes characteristic two. -/

noncomputable section
namespace SymmetricActions.Layouts
open Finset

variable {ι α : Type} {n ζ y s : ℕ} {T : Finset ι} {D : ι → Finset (Fin n)}

section Independent
variable [Fintype α] [Nonempty α] [DecidableEq α] {μ : Law (Fin n → α)} (uniform : μ.KWiseUniform (2 * ζ))
include uniform

theorem pr_inside (B : Finset α) {S : Finset (Fin n)} (small : #S ≤ 2 * ζ) :
    (μ.pr fun f => ∀ p ∈ S, f p ∈ B) = (#B / Fintype.card α) ^ #S := by
  have same := congrArg (·.pr id) (uniform.map_eq_law small (f := fun f => ∀ p ∈ S, f p ∈ B)
    fun f g h => propext (forall₂_congr fun p hp => by rw [h p hp]))
  simp only [law, Law.pr_map, id] at same
  rw [same, unif_fun, Law.pr_pi_forall_mem _ S fun _ z => z ∈ B]
  simp [pr_unif, div_pow]

/-- By Chebyshev's inequality, a cell is rarely without a member. -/
theorem pr_no_member_le (size : ∀ x ∈ T, #(D x) = ζ) (apart : (T : Set ι).PairwiseDisjoint D) (B : Finset α)
    (pos : (0 : ℝ) < #T * (#B / Fintype.card α) ^ ζ) :
    (μ.pr fun f => ¬∃ x ∈ T, ∀ p ∈ D x, f p ∈ B) ≤ 1 / (#T * (#B / Fintype.card α) ^ ζ) := by
  let X (x : ι) (f : Fin n → α) : ℝ := if ∀ p ∈ D x, f p ∈ B then 1 else 0
  have each (x) (hx : x ∈ T) : μ.ex (X x) = (#B / Fintype.card α) ^ ζ := by
    rw [← Law.pr_eq, pr_inside uniform B (by rw [size x hx]; omega), size x hx]
  have mean : (μ.ex fun f => ∑ x ∈ T, X x f) = #T * (#B / Fintype.card α) ^ ζ := by
    rw [Law.ex_sum, sum_congr rfl each, sum_const, nsmul_eq_mul]
  have variance : (μ.variance fun f => ∑ x ∈ T, X x f) ≤ μ.ex fun f => ∑ x ∈ T, X x f := by
    rw [Law.ex_sum, μ.variance_sum_of_uncorrelated T X fun x hx z hz ne => ?_]
    · exact sum_le_sum fun x _ => μ.variance_le_ex _ fun f => by simp only [X]; split_ifs <;> simp
    have both : #(D x ∪ D z) = ζ + ζ := by rw [card_union_of_disjoint (apart hx hz ne), size x hx, size z hz]
    rw [each x hx, each z hz, ← pow_add, ← both, ← pr_inside uniform B (by omega), Law.pr_eq]
    exact μ.ex_congr fun f => by simp only [X, forall_mem_union, ite_zero_mul_ite_zero, mul_one]
  refine (μ.pr_mono fun f none => ?_).trans ((μ.pr_eq_zero_le_variance_div _ (mean ▸ pos.ne')).trans ?_)
  · exact sum_eq_zero fun x hx => ite_eq_right fun h => none ⟨x, hx, h⟩
  · rw [mean] at variance ⊢
    rw [div_le_div_iff₀ (pow_pos pos 2) pos]
    nlinarith

/-- By Markov's inequality, the cells are small at least half of the time. So some outcome has both properties. -/
theorem exists_outcome (size : ∀ x ∈ T, #(D x) = ζ) (apart : (T : Set ι).PairwiseDisjoint D)
    (B : ℕ → Finset α) (card : ∀ j < y, #(B j) = s) (hζ : 0 < ζ) (hy : 0 < y) (hs : 0 < s) (wide : n ≤ Fintype.card α)
    (many : 2 * y * Fintype.card α ^ ζ < #T * s ^ ζ) :
    0 < μ.pr fun f => (∀ j < y, ∃ x ∈ T, ∀ p ∈ D x, f p ∈ B j) ∧ #{p | f p ∈ (range y).biUnion B} ≤ 2 * (y * s) := by
  have pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have many : (2 * y : ℝ) < #T * (s / Fintype.card α) ^ ζ := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos pos ζ)]
    exact_mod_cast many
  have mean := lt_of_le_of_lt (by positivity) many
  have empty : (μ.pr fun f => ∃ j ∈ range y, ¬∃ x ∈ T, ∀ p ∈ D x, f p ∈ B j) < 1 / 2 :=
    calc _ ≤ ∑ _j ∈ range y, 1 / (#T * (s / Fintype.card α : ℝ) ^ ζ) :=
          (μ.pr_exists_mem_le _ _).trans <| sum_le_sum fun j hj => by
            obtain rfl := card j (mem_range.1 hj)
            exact pr_no_member_le uniform size apart _ mean
      _ < _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_lt_iff₀ mean]; linarith
  have crowded : (μ.pr fun f => (2 * (y * s) : ℝ) < #{p | f p ∈ (range y).biUnion B}) ≤ 1 / 2 := by
    have few : #((range y).biUnion B) ≤ y * s :=
      (card_biUnion_le_card_mul _ _ _ fun j hj => (card j (mem_range.1 hj)).le).trans (by simp)
    have each (p : Fin n) := pr_inside uniform ((range y).biUnion B) (S := {p}) (by rw [card_singleton]; omega)
    simp only [mem_singleton, forall_eq, card_singleton, pow_one] at each
    refine (μ.pr_gt_le (fun _ => Nat.cast_nonneg _) (by positivity)).trans ?_
    have : (n * #((range y).biUnion B) : ℝ) ≤ Fintype.card α * (y * s) := by exact_mod_cast Nat.mul_le_mul wide few
    rw [μ.ex_card_filter univ fun p f => f p ∈ (range y).biUnion B, sum_congr rfl fun p _ => each p, sum_const, card_fin,
      nsmul_eq_mul, div_le_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ pos]
    linarith
  refine lt_of_lt_of_le ?_ (μ.pr_mono (E := fun f => ¬((∃ j ∈ range y, ¬∃ x ∈ T, ∀ p ∈ D x, f p ∈ B j) ∨
    (2 * (y * s) : ℝ) < #{p | f p ∈ (range y).biUnion B})) fun f good => ?_)
  · rw [Law.pr_not, sub_pos]
    exact (μ.pr_or_le _ _).trans_lt (by linarith)
  · exact ⟨fun j hj => by_contra fun h => good (.inl ⟨j, mem_range.2 hj, h⟩), by exact_mod_cast not_lt.1 (not_or.1 good).2⟩

end Independent

/-- The cell of the point `p`, under the polynomial with the coefficients `c` modulo `P`. -/
def cellOf {m : ℕ} (s P : ℕ) (c : Fin m → ℕ) (p : ℕ) : ℕ := (∑ i, c i * p ^ i.val) % P / s

/-- **Lemma 15.3.** Some polynomial of degree below `2 ζ` puts a member of the family into each of `y` small cells. -/
theorem exists_hash (size : ∀ x ∈ T, #(D x) = ζ) (apart : (T : Set ι).PairwiseDisjoint D) (hζ : 0 < ζ)
    (hy : 0 < y) (hs : 0 < s) (fits : y * s ≤ n) (many : 2 * y * (2 * n) ^ ζ < #T * s ^ ζ) :
    ∃ (P : Fin (2 * n + 1)) (c : Fin (2 * ζ) → Fin (2 * n + 1)),
      (∀ j < y, ∃ x ∈ T, ∀ p ∈ D x, cellOf s P (c ·) p = j) ∧ #{p : Fin n | cellOf s P (c ·) p < y} ≤ 2 * (y * s) := by
  obtain ⟨P, prime, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul n ((Nat.mul_pos hy hs).trans_le fits).ne'
  have := Fact.mk prime
  have inj : Function.Injective fun p : Fin n => (p.val : ZMod P) := fun p q h => Fin.ext <| by
    simpa only [ZMod.val_natCast_of_lt (p.2.trans lt), ZMod.val_natCast_of_lt (q.2.trans lt)] using congrArg ZMod.val h
  have card (j : ℕ) (hj : j < y) : #{z : ZMod P | z.val / s = j} = s := by
    refine (card_bij (t := range s) (fun z _ => z.val % s) (fun z _ => mem_range.2 (Nat.mod_lt _ hs))
      (fun z hz z' hz' eq => ZMod.val_injective P ?_) fun i hi => ?_).trans (card_range s)
    · rw [← Nat.div_add_mod z.val s, ← Nat.div_add_mod z'.val s, (mem_filter.1 hz).2, (mem_filter.1 hz').2, eq]
    · rw [mem_range] at hi
      have val : ((s * j + i : ℕ) : ZMod P).val = s * j + i := ZMod.val_natCast_of_lt (by nlinarith)
      exact ⟨(s * j + i : ℕ), mem_filter.2 ⟨mem_univ _, by rw [val, Nat.mul_add_div hs, Nat.div_eq_of_lt hi, add_zero]⟩,
        by rw [val, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩
  have pos := exists_outcome (LinearCode.kWiseUniform_polynomial inj (2 * ζ)) size apart _ card hζ hy hs
    (by rw [ZMod.card]; omega) (by rw [ZMod.card]; exact lt_of_le_of_lt (by gcongr) many)
  rw [law, Law.pr_map] at pos
  obtain ⟨c, full, small⟩ := Law.exists_of_pr_pos _ pos
  have value (p : ℕ) : cellOf s P (fun i => (c i).val) p = (∑ i, c i * (p : ZMod P) ^ i.val).val / s := by
    rw [cellOf, ← ZMod.val_natCast]
    simp
  refine ⟨⟨P, by omega⟩, fun i => ⟨(c i).val, by have := (c i).val_lt; omega⟩, by simpa [value] using full, ?_⟩
  simpa [value] using small

end SymmetricActions.Layouts

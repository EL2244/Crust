import AaronsonAmbainis.Sharpness.RareEvents
import AaronsonAmbainis.Statements.Sharpness

/-!
# Incompatible polynomials with small influences (Remark 9.5)

Arrange rare events in an `m × m` grid. The first polynomial vanishes if in some row exactly one event happens. The second
is drawn at random, and says that a given event is the only one of its row to happen. That event has a large influence, but
it is any of `m²`.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset

namespace Sharpness
variable {Ω : ProductSpace} {m r : ℕ} {β : ℝ}

/-- The cells of row `u`. -/
def row (u : Fin m) : Finset (Fin m × Fin m) := {u} ×ˢ univ

@[simp] theorem mem_row {u : Fin m} {c : Fin m × Fin m} : c ∈ row u ↔ c.1 = u := by
  simp only [row, mem_product, mem_singleton, mem_univ, and_true]

@[simp] theorem card_row (u : Fin m) : #(row u) = m := by
  rw [row, card_product]
  simp

namespace RareEvents
variable (B : RareEvents Ω (Fin m × Fin m) r β)

/-- The polynomial `f`, which is nonzero if no event is alone in its row. -/
def noneAlone (x : Ω) : ℝ := ∏ u, (1 - ∑ c ∈ row u, B.y c x)

/-- The polynomial `gᵤᵥ`, which is nonzero if the event `c = (u, v)` is alone in its row. -/
def alone (c : Fin m × Fin m) (x : Ω) : ℝ := B.y c x * ∏ c' ∈ (row c.1).erase c, (1 - B.y c' x)

theorem disjoint_supports (c : Fin m × Fin m) (x : Ω) : B.noneAlone x = 0 ∨ B.alone c x = 0 := by
  refine or_iff_not_imp_right.2 fun nonzero => prod_eq_zero (mem_univ c.1) ?_
  have happens := (B.zero_or_one c x).resolve_left (left_ne_zero_of_mul nonzero)
  have others (c') (h : c' ∈ (row c.1).erase c) : B.y c' x = 0 := (B.zero_or_one c' x).resolve_right fun one =>
    right_ne_zero_of_mul nonzero (prod_eq_zero h (by rw [one, sub_self]))
  rw [← add_sum_erase _ _ (mem_row.2 rfl : c ∈ row c.1), happens, sum_eq_zero others, add_zero, sub_self]

/-! ## Degrees and norms -/

theorem isUnitPolynomial_noneAlone : IsUnitPolynomial (m * r) (normalized B.noneAlone) := by
  obtain ⟨x, possible, nothing⟩ := B.possible ∅
  refine isUnitPolynomial_normalized ?_ possible (by simp [noneAlone, nothing])
  exact .mono (.prod fun u _ => DegreeAtMost.const_sub (.sum fun c _ => B.degree c) 1) (by simp)

theorem isUnitPolynomial_alone (c : Fin m × Fin m) : IsUnitPolynomial (m * r) (normalized (B.alone c)) := by
  obtain ⟨x, possible, only⟩ := B.possible {c}
  refine isUnitPolynomial_normalized ?_ possible ?_
  · refine ((B.degree c).mul (.prod (s := (row c.1).erase c) fun c' _ => (B.degree c').const_sub 1)).mono ?_
    rw [sum_const, smul_eq_mul, add_comm, ← Nat.add_one_mul, card_erase_add_one (mem_row.2 rfl), card_row]
  · rw [alone, prod_eq_one fun c' h => by simp [only, ne_of_mem_erase h]]
    simp [only]

/-! ## Influences -/

theorem influence_noneAlone (few : m * β ≤ 1 / 2) (i : Ω.Coord) : influence (normalized B.noneAlone) i ≤ 4 * β := by
  refine B.influence_le i (row (B.block i).1) (by rwa [card_row])
    (fun x => ∏ u ∈ univ.erase (B.block i).1, (1 - ∑ c ∈ row u, B.y c x))
    (fun x z same => prod_congr rfl fun u hu => congrArg (1 - ·) (sum_congr rfl fun c hc => same c ?_))
    fun x => (mul_prod_erase _ _ (mem_univ _)).symm
  rw [insert_eq_of_mem (mem_row.2 rfl)]
  simpa only [mem_row, mem_row.1 hc] using ne_of_mem_erase hu

theorem influence_alone (half : β ≤ 1 / 2) {c : Fin m × Fin m} {i : Ω.Coord} (other : c ≠ B.block i) :
    influence (normalized (B.alone c)) i ≤ 4 * β := by
  let rest (x : Ω) := B.y c x * ∏ c' ∈ ((row c.1).erase c).erase (B.block i), (1 - B.y c' x)
  have apart : B.Determine (· ≠ B.block i) rest := fun x z same =>
    congrArg₂ (· * ·) (same c other) (prod_congr rfl fun c' h => by rw [same c' (ne_of_mem_erase h)])
  by_cases same_row : B.block i ∈ (row c.1).erase c
  · refine B.influence_le i {B.block i} (by simpa using half) rest (by simpa using apart) fun x => ?_
    rw [alone, ← mul_prod_erase _ _ same_row, sum_singleton, mul_left_comm]
  · refine B.influence_le i ∅ (by simp) rest (by simpa using apart) fun x => ?_
    simp only [alone, rest, erase_eq_of_notMem same_row, sum_empty, sub_zero, one_mul]

theorem mean_influence_alone [NeZero m] (half : β ≤ 1 / 2) (i : Ω.Coord) :
    (unif (Fin m × Fin m)).ex (fun c => influence (normalized (B.alone c)) i) ≤ 1 / m ^ 2 + 4 * β :=
  calc _ ≤ (unif (Fin m × Fin m)).ex fun c => (if c = B.block i then 1 else 0) + 4 * β := Law.ex_mono _ fun c => by
        split_ifs with own
        · linarith [influence_normalized_le_one (B.alone c) i, B.nonneg c]
        · linarith [B.influence_alone half own]
    _ = 1 / m ^ 2 + 4 * β := by
        rw [Law.ex_add, ← Law.pr_eq, pr_unif_eq, Law.ex_const]
        simp [sq]

end RareEvents

/-! ## The size of the grid -/

/-- Take blocks of `r = 2 ⌊log₂ d⌋` coordinates, and as many rows as the degree allows. -/
theorem exists_grid {d : ℕ} (hd : 2 ≤ d) : ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ m * r ≤ d ∧ m * 2 ≤ 2 ^ r ∧ m ^ 2 ≤ 2 ^ r ∧
    1 / (m : ℝ) ≤ 4 * (Real.logb 2 d / d) := by
  obtain ⟨k, pos, below, above, le_log⟩ : ∃ k : ℕ, 0 < k ∧ 2 ^ k ≤ d ∧ d < 2 ^ k * 2 ∧ k ≤ Real.logb 2 d :=
    ⟨Nat.log 2 d, Nat.log_pos one_lt_two hd, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two d,
      by simpa using Real.natLog_le_logb d 2⟩
  have short : 2 * k ≤ 2 ^ k := Nat.mul_le_pow (by decide) k
  have rows : 0 < d / (2 * k) := Nat.div_pos (short.trans below) (by omega)
  have few : d / (2 * k) ≤ 2 ^ k := (Nat.div_le_div_left (by omega : 2 ≤ 2 * k) two_pos).trans (by omega)
  have square : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  refine ⟨d / (2 * k), 2 * k, rows, by omega, Nat.div_mul_le_self _ _, square ▸ Nat.mul_le_mul few (by omega),
    by rw [square, sq]; exact Nat.mul_le_mul few few, ?_⟩
  have many : d ≤ 4 * k * (d / (2 * k)) :=
    calc d ≤ 2 * k * (d / (2 * k) + 1) := (Nat.lt_mul_div_succ d (by omega)).le
      _ ≤ 2 * k * (2 * (d / (2 * k))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  generalize d / (2 * k) = m at rows many
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 rows) (Nat.cast_pos.2 (by omega)), one_mul]
  calc (d : ℝ) ≤ 4 * k * m := by exact_mod_cast many
    _ ≤ 4 * Real.logb 2 d * m := by gcongr

end Sharpness

open Sharpness in
/-- **Remark 9.5.** -/
theorem incompatible_polynomials : IncompatiblePolynomials := by
  intro Y _ _ _ d hd
  obtain ⟨m, r, hm, hr, degree, twice, square, many⟩ := exists_grid hd
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨n, ⟨B⟩⟩ := exists_rareEvents Y (Fin m × Fin m) hr
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have few : m * (1 / 2 ^ r : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul]
    exact_mod_cast twice
  have rare : (1 / 2 ^ r : ℝ) ≤ 1 / m ^ 2 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast square)
  have small : 1 / (m : ℝ) ^ 2 + 4 * (1 / 2 ^ r) ≤ 80 * (Real.logb 2 d / d) ^ 2 :=
    calc _ ≤ 5 * (1 / (m : ℝ)) ^ 2 := by rw [div_pow, one_pow]; linarith
      _ ≤ 5 * (4 * (Real.logb 2 d / d)) ^ 2 := by gcongr
      _ = _ := by ring
  have relax {f} (h : IsUnitPolynomial (Ω := .uniform (Fin n) Y) (m * r) f) : IsUnitPolynomial d f :=
    ⟨h.degree.mono degree, h.norm⟩
  refine ⟨n, .pure (normalized B.noneAlone), (unif (Fin m × Fin m)).map fun c => normalized (B.alone c), ?_⟩
  simp only [Law.support_pure, mem_singleton, forall_eq, Law.mem_support_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Law.ex_pure, Law.ex_map]
  refine ⟨relax B.isUnitPolynomial_noneAlone, fun i => ?_, fun c _ => relax (B.isUnitPolynomial_alone c), fun i => ?_,
    fun c _ x => ?_⟩
  · exact ((B.influence_noneAlone few i).trans (le_add_of_nonneg_left (by positivity))).trans small
  · exact (B.mean_influence_alone ((le_mul_of_one_le_left (by positivity) one).trans few) i).trans small
  · rcases B.disjoint_supports c x with zero | zero <;> simp [normalized, zero]

end AaronsonAmbainis

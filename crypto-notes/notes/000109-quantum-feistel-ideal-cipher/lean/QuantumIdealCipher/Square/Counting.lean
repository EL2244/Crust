import QuantumIdealCipher.Square.OneQuery
import QuantumIdealCipher.Square.Map

/-! # Counting the tests

With tables of `s` cells, one trip around the square costs `O(s³)` in equality tests, for `O(s²)` searches among `O(s²)`
cipher entries, and `O(s²)` in uniformity tests. The check costs `O(s²)` in both. These are the costs in Lemma 13.2, for
our circuits. No effort is made to keep the constants small. -/

noncomputable section
namespace QuantumIdealCipher
open Joint
variable {σ : Shape} {net : Network} {s q a b c : ℕ}

theorem TestKind.two_le_degree (kind : TestKind) : 2 ≤ kind.degree := by cases kind <;> decide

theorem sqrt_le_of_le_sq {x y : ℕ} (h : x ≤ y ^ 2) : √x ≤ y :=
  Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg y, by exact_mod_cast h⟩

/-- Monomials in `s` grow with their coefficient and their degree. -/
theorem monomial_le {i j : ℕ} (hs : 1 ≤ s) (coefficient : a ≤ b) (degree : i ≤ j) : a * s ^ i ≤ b * s ^ j :=
  Nat.mul_le_mul coefficient (Nat.pow_le_pow_right hs degree)

theorem cells_lt_cubic (hs : 1 ≤ s) (large : a + 2 ≤ b) : s + a * s ^ 2 < b * s ^ 3 := by
  linarith [monomial_le (i := 2) (j := 3) hs large (by omega), Nat.le_mul_self s]

/-- A query to a compressed oracle with `O(s²)` entries costs `O(s)` in equality tests and `O(1)` in uniformity
tests. -/
theorem queryCost_le (narrow : σ.keyWords + σ.width ≤ 4) {m : ℕ} (entries : m ≤ (a * s) ^ 2) (ha : 1 ≤ a)
    (kind : TestKind) : Query.cost σ m kind ≤ (4 * a * s ^ (kind.degree - 2) : ℕ) := by
  have search : √(m * (σ.keyWords + σ.width) : ℕ) ≤ (2 * (a * s) : ℕ) :=
    sqrt_le_of_le_sq ((Nat.mul_le_mul entries narrow).trans_eq (by ring))
  have test : √σ.width ≤ (2 * a : ℕ) :=
    sqrt_le_of_le_sq (le_trans (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ha) 2))
  cases kind <;> simp only [Query.cost, TestKind.degree] <;> push_cast at search test ⊢ <;> linarith

theorem Network.cipherShape_narrow (net : Network) : net.cipherShape.keyWords + net.cipherShape.width ≤ 4 := by
  have bounds := net.bounds
  change 2 - net.d + net.d ≤ 4
  omega

namespace Setting

/-- The memory is large enough for `q` queries and for circuits with the constant `a`, and it has `O(s⁴)` words. -/
structure Sizes (S : Setting net) (q a b : ℕ) : Prop where
  cells : net.capacity (net.r * q) + 2 * net.r ≤ S.cells
  cipherCells : S.cells + a * S.cells ^ 2 < S.cipherCells
  pool : a * S.cells ^ 2 ≤ S.pool
  words : S.cipherCells + S.pool + Fintype.card S.W ≤ b * S.cells ^ 4

/-- The constant in the cost of the check. -/
def checkConstant (r a b : ℕ) : ℕ := 2 * (4 * (a + b) + r + 91)

/-- A constant that covers the costs of all the circuits. -/
def costConstant (r a b : ℕ) : ℕ := 12 * (a + 1) ^ 2 + 8 * r + 8 + (checkConstant r a b + a + 1)

variable {S : Setting net}

theorem Sizes.cells_pos (sizes : S.Sizes q a b) : 1 ≤ S.cells := by
  have bounds := net.bounds
  have cells := sizes.cells
  omega

theorem card_register (S : Setting net) : Fintype.card S.joint.Register ≤
    4 * (S.cipherCells + S.pool + Fintype.card S.W + Fintype.card S.map.Words) + 4 * S.cells + net.r + 6 := by
  have bounds := net.bounds
  have ciphers : S.cipherCells * (2 - net.d + 2 * net.d) ≤ S.cipherCells * 4 := Nat.mul_le_mul_left _ (by omega)
  have work : Fintype.card S.joint.work.Words = _ := (Fintype.card_congr WorkWords.equiv).symm
  rw [← Fintype.card_congr S.joint.registers]
  simp only [Fintype.card_sum, work]
  simp
  omega

theorem Map.check_cost_le (Ψ : S.Map a) (sizes : S.Sizes q a b) (t : ℕ) (kind : TestKind) :
    (S.joint.check t).circuit.cost kind ≤ (checkConstant net.r a b * S.cells ^ 2 : ℕ) := by
  have linear : S.cells ≤ S.cells ^ 4 := Nat.le_self_pow four_ne_zero _
  have sums : (2 * S.cells + 1) ^ 4 ≤ (3 * S.cells) ^ 4 := Nat.pow_le_pow_left (by linarith [sizes.cells_pos]) 4
  have tests : Fintype.card S.joint.Register + (2 * S.cells + 1) ^ 4 ≤ ((4 * (a + b) + net.r + 91) * S.cells ^ 2) ^ 2 :=
    calc _ ≤ (4 * (a + b) + net.r + 91) * S.cells ^ 4 := by
          linarith [S.card_register, sizes.words, Ψ.words, sizes.cells_pos, Nat.mul_le_mul_left a linear,
            Nat.mul_le_mul_left net.r (sizes.cells_pos.trans linear)]
      _ ≤ _ := by
          rw [mul_pow, ← pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _)
  rw [checkConstant, mul_assoc, Nat.cast_mul]
  exact (check_cost kind).trans (mul_le_mul_of_nonneg_left (sqrt_le_of_le_sq tests) zero_le_two)

/-- The map with its budget. The real world and the guards may cost `O(s ^ e kind)`, and the other circuits `O(s³)` in
equality tests and `O(s²)` in uniformity tests. -/
def Map.bridge (Ψ : S.Map a) (sizes : S.Sizes q a b) (e : TestKind → ℕ) (lower : ∀ kind, 2 ≤ e kind)
    (upper : ∀ kind, e kind ≤ kind.degree) : S.joint.Bridge :=
  have covers {k i j : ℕ} (small : k ≤ costConstant net.r a b) (degree : i ≤ j) :
      ((k * S.cells ^ i : ℕ) : ℝ) ≤ (costConstant net.r a b * S.cells ^ j : ℕ) :=
    Nat.cast_le.2 (monomial_le sizes.cells_pos small degree)
  have constant := costConstant.eq_1 net.r a b
  { large kind := (costConstant net.r a b * S.cells ^ kind.degree : ℕ)
    small kind := (costConstant net.r a b * S.cells ^ e kind : ℕ)
    one_le kind := Nat.one_le_cast.2 (Nat.mul_pos (by omega) (Nat.pow_pos sizes.cells_pos))
    small_le kind := covers le_rfl (upper kind)
    Ψ := Ψ.circuit
    draws := a * S.cells ^ 2
    converts := Ψ.converts
    draws_le := sizes.pool
    cells_lt := (Nat.le_add_right ..).trans_lt sizes.cipherCells
    map_cost kind := (Ψ.cost kind).trans (covers (by omega) le_rfl)
    cipher_cost kind := by
      have entries : S.cells + 2 ≤ (2 * S.cells) ^ 2 := by linarith [sizes.cells_pos, Nat.le_mul_self S.cells]
      exact (queryCost_le net.cipherShape_narrow entries one_le_two kind).trans (covers (by omega) (Nat.sub_le ..))
    real_cost kind := by
      have entries : S.cells ≤ (1 * S.cells) ^ 2 := by linarith [Nat.le_mul_self S.cells]
      have degree : kind.degree - 2 ≤ e kind := le_trans (by cases kind <;> decide) (lower kind)
      calc _ ≤ 2 * net.r * ((4 * 1 * S.cells ^ (kind.degree - 2) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (queryCost_le (by simp) entries le_rfl kind) (by positivity)
        _ = (8 * net.r * S.cells ^ (kind.degree - 2) : ℕ) := by
            push_cast
            ring
        _ ≤ _ := covers (by omega) degree
    check_cost t kind := (Ψ.check_cost_le sizes t kind).trans (covers (by omega) (lower kind)) }

variable (Ψ : S.Map a) (sizes : S.Sizes q a b) {e : TestKind → ℕ} {lower : ∀ kind, 2 ≤ e kind}
  {upper : ∀ kind, e kind ≤ kind.degree}

/-- The budget covers a simulator with `O(s²)` queries, and the searches that they cause. -/
theorem Map.affords {sim : S.Answer} (cheap : Cheap sim a S.cells) : (Ψ.bridge sizes e lower upper).Affords sim := by
  refine ⟨(Nat.add_le_add_left cheap.queries _).trans sizes.cipherCells.le, fun kind => ?_⟩
  have entries : S.cells + 2 * sim.queries ≤ ((a + 1) * S.cells) ^ 2 := by
    linarith [cheap.queries, Nat.le_mul_self S.cells, Nat.zero_le ((a * S.cells) ^ 2)]
  have searches := mul_le_mul (Nat.cast_le.2 cheap.queries)
    (queryCost_le net.cipherShape_narrow entries a.succ_pos kind) (queryCost_nonneg ..) (Nat.cast_nonneg _)
  refine (add_le_add (cheap.cost kind) searches).trans ?_
  rw [← Nat.cast_mul, ← Nat.cast_add]
  refine Nat.cast_le.2 ?_
  calc _ = (a + a * (4 * (a + 1))) * S.cells ^ kind.degree := by
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' kind.two_le_degree, add_mul]
    _ ≤ 12 * (a + 1) ^ 2 * S.cells ^ kind.degree :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le a, Nat.zero_le (a ^ 2)])
    _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [costConstant, add_assoc, Nat.le_add_right])

theorem errorBound_monomial (n c s : ℕ) (e : TestKind → ℕ) :
    errorBound n (fun kind => 8 * ((c * s ^ e kind : ℕ) : ℝ)) =
      184 * c * √((s : ℝ) ^ (e .equality + e .uniformity)) / 2 ^ (n / 4 : ℝ) := by
  have product : 8 * ((c * s ^ e .equality : ℕ) : ℝ) * (8 * ((c * s ^ e .uniformity : ℕ) : ℝ)) =
      (8 * c) ^ 2 * s ^ (e .equality + e .uniformity) := by
    push_cast
    ring
  rw [errorBound, product, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- The error of the square is `O(s^(5/2) / N^(1/4))`. -/
theorem Map.error_eq (n : ℕ) : (Ψ.bridge sizes e lower upper).error n =
    184 * costConstant net.r a b * √((S.cells : ℝ) ^ 5) / 2 ^ (n / 4 : ℝ) := errorBound_monomial n _ _ TestKind.degree

theorem Map.leak_eq (n : ℕ) : (Ψ.bridge sizes e lower upper).leak n =
    184 * costConstant net.r a b * √((S.cells : ℝ) ^ (e .equality + e .uniformity)) / 2 ^ (n / 4 : ℝ) :=
  errorBound_monomial n _ _ e

end Setting
end QuantumIdealCipher

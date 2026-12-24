import SumsOfProducts.Statements
import SumsOfProducts.Formulas
import SumsOfProducts.Products
import Shared.ProofSystems.Communication.Discrepancy

/-!
# Two blocks (Section 1)

For two blocks the number of products is the rank of a matrix. Equality has full rank over `𝔽₂`. Disjoint products add
up over the reals too, and there the inner product is, up to a constant, a Hadamard matrix.
-/

noncomputable section

namespace SumsOfProducts

/-- The identity matrix has full rank. -/
theorem card_le_of_sum_eq_identity {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ] (a b : κ → ι → F)
    (h : ∀ x y, ∑ j, a j x * b j y = if x = y then 1 else 0) : Fintype.card ι ≤ Fintype.card κ := by
  have inverse : (Matrix.of b).transpose * Matrix.of a = 1 := Matrix.ext fun y x => by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm (a := y)] using h x y
  rw [← Matrix.rank_one (R := F), ← inverse]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

variable {m : ℕ}

/-- The input that consists of the strings `x` and `y`. -/
def pair (x y : Fin m → 𝔽₂) : Fin 2 × Fin m → 𝔽₂ := fun i => if i.1 = 0 then x i.2 else y i.2

/-- A product for two blocks is a function of `x` times a function of `y`. -/
theorem prod_pair {h : Fin 2 → BoolFun (Fin 2 × Fin m)} (ignores : ∀ i, Ignores (h i) (halves m i)) (x y : Fin m → 𝔽₂) :
    ∏ i, h i (pair x y) = h 1 (pair x 0) * h 0 (pair 0 y) := by
  have first {b : Fin 2} (h : b ≠ 1) : b = 0 := by omega
  rw [Fin.prod_univ_two, mul_comm]
  exact congrArg₂ (· * ·) (ignores 1 fun i out => (ite_eq_left (first out)).trans (ite_eq_left (first out)).symm)
    (ignores 0 fun i out => (ite_eq_right out).trans (ite_eq_right out).symm)

theorem prod_mem_ofDepth {X : Type} {D k : ℕ} {l : List (BoolFun X)} (short : l.length ≤ 2 ^ k)
    (h : ∀ f ∈ l, f ∈ ofDepth D) : l.prod ∈ ofDepth (D + k) := by
  induction k generalizing l with
  | zero =>
    obtain _ | ⟨f, _ | _⟩ := l
    exacts [const_mem_ofDepth 1, by simpa using h, by simp at short]
  | succ k ih =>
    rw [← List.take_append_drop (2 ^ k) l, List.prod_append]
    exact gate_mem_ofDepth (· * ·) (ih (List.length_take_le _ _) fun f hf => h f (List.mem_of_mem_take hf))
      (ih (by rw [List.length_drop]; omega) fun f hf => h f (List.mem_of_mem_drop hf))

theorem equality_is_shallow (m : ℕ) : HasDepth (equality m) (Real.logb 2 m + 2) := by
  have conjunction : equality m = (List.ofFn fun i x => if x (0, i) = x (1, i) then 1 else 0).prod := funext fun x => by
    simp [List.prod_ofFn, equality, Fintype.prod_boole]
  rw [conjunction]
  refine hasDepth_of_mem (prod_mem_ofDepth (D := 1) (k := Nat.log 2 m + 1) ?_ fun f hf => ?_) ?_
  · simpa using (Nat.lt_pow_succ_log_self (b := 2) (by omega) m).le
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact gate_mem_ofDepth (fun a b => if a = b then 1 else 0) (var_mem_ofDepth _) (var_mem_ofDepth _)
  · push_cast
    linarith [Real.natLog_two_le_logb m]

theorem equality_has_full_rank {Λ : ℝ} (sum : IsSumOnBlocks (halves m) Λ (equality m)) : m ≤ Λ := by
  obtain ⟨N, h, few, ignores, sum⟩ := sum
  have rank := card_le_of_sum_eq_identity (fun j x => h j 1 (pair x 0)) (fun j y => h j 0 (pair 0 y)) fun x y => by
    simp only [← prod_pair (ignores _), ← sum]
    simp [equality, pair, funext_iff]
  refine (Real.rpow_le_rpow_left_iff one_lt_two).1 (le_trans ?_ few)
  rw [Real.rpow_natCast]
  exact_mod_cast (by simpa using rank : 2 ^ m ≤ N)

theorem two_blocks_are_too_few : TwoBlocksAreTooFew := fun m =>
  ⟨equality_is_shallow m, fun _ => equality_has_full_rank⟩

theorem innerProduct_is_short (m : ℕ) : IsSumOnBlocks (halves m) (Real.logb 2 m) (innerProduct m) := by
  have bit {b b' : Fin 2} (other : b ≠ b') (i : Fin m) : (fun x => x (b, i)) ∈ products (halves m) :=
    mem_products_of_ignores (i := b') fun _ _ same => same _ other
  refine isSumOnBlocks_of_mem (Set.mem_of_eq_of_mem (funext fun x => ?_)
    (sum_mem_sumsOf (s := Finset.univ) (N := m) (by simp) fun i _ =>
      mul_mem_products (bit Fin.zero_ne_one i) (bit Fin.zero_ne_one.symm i))) (Real.le_rpow_logb one_lt_two _)
  simp [innerProduct]

theorem cancellation_helps : CancellationHelps := by
  refine fun m => ⟨innerProduct_is_short m, fun Λ ⟨N, h, few, ignores, sum, disjoint⟩ => le_trans ?_ few⟩
  let value (b : 𝔽₂) : ℝ := if b = 1 then 1 else 0
  have value_mul (a b) : value (a * b) = value a * value b := by
    obtain rfl | rfl := bit_cases a <;> simp [value]
  have overReals (z) : bitSign (innerProduct m z) = 1 + -2 * ∑ j, value (∏ i, h j i z) := by
    rw [sum]
    by_cases some : ∃ j, ∏ i, h j i z = 1
    · obtain ⟨j, one⟩ := some
      have zero (j') (other : j' ≠ j) := (bit_cases _).resolve_right fun h' => other (disjoint z j' j h' one)
      rw [Finset.sum_eq_single j (fun j' _ => zero j') (by simp),
        Finset.sum_eq_single j (fun j' _ other => by rw [zero j' other]; simp [value]) (by simp), one]
      norm_num [bitSign_zmod, value]
    · have zero (j) := (bit_cases _).resolve_right (not_exists.1 some j)
      simp only [zero]
      simp [bitSign_zmod, value]
  -- So the Hadamard matrix is a sum of `N + 1` products, and so is the identity.
  let a (j : Option (Fin N)) (x) : ℝ := j.elim 1 fun j => -2 * value (h j 1 (pair x 0))
  let b (j : Option (Fin N)) (y) : ℝ := j.elim 1 fun j => value (h j 0 (pair 0 y))
  have lowRank (x y : Fin m → 𝔽₂) : ∑ j, a j x * b j y = bitSign (x ⬝ᵥ y) := by
    rw [show x ⬝ᵥ y = innerProduct m (pair x y) from rfl, overReals, Fintype.sum_option]
    simp only [a, b, Option.elim, prod_pair (ignores _), value_mul, Finset.mul_sum, mul_assoc, mul_one]
  have rank := card_le_of_sum_eq_identity a (fun j z => (∑ y, b j y * bitSign (z ⬝ᵥ y)) / 2 ^ m) fun x z => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, lowRank, Communication.hadamard_orthogonal]
    split_ifs <;> simp
  rw [sub_le_iff_le_add]
  exact_mod_cast (by simpa using rank : 2 ^ m ≤ N + 1)

end SumsOfProducts

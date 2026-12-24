import RigidMatrices.SparseProgram.Circuits
import RigidMatrices.SparseProgram.UnionBound
import Shared.Algebra.Hamming

/-!
# From a good code to a nearly optimal one

Take a code whose nonzero words are nonzero in a constant fraction of the places. Form `d` blocks of `a` symbols. Each
block reads a constant number of random places and holds random combinations of what it reads. A block then vanishes
hardly more often than a uniform one would, so the new code almost meets the Singleton bound.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset Matrix

variable {K n : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype n] {a f : ℕ}

/-- Random combinations of a nonzero vector are uniform. -/
theorem card_annihilating_le {v : Fin f → K} (nonzero : v ≠ 0) :
    Fintype.card K ^ a * #{w : Fin a → Fin f → K | ∀ c, w c ⬝ᵥ v = 0} ≤ Fintype.card (Fin a → Fin f → K) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 nonzero
  have := card_le_card_of_injOn
    (s := (univ : Finset (Fin a → K)) ×ˢ ({w | ∀ c, w c ⬝ᵥ v = 0} : Finset (Fin a → Fin f → K)))
    (t := univ) (fun p c => p.2 c + Pi.single k (p.1 c)) (fun _ _ => by simp) <| by
    rintro ⟨g, w⟩ hw ⟨g', w'⟩ hw' same
    have hw : ∀ c, w c ⬝ᵥ v = 0 := by simpa using hw
    have hw' : ∀ c, w' c ⬝ᵥ v = 0 := by simpa using hw'
    obtain rfl : g = g' := funext fun c => mul_right_cancel₀ hk <| by
      simpa only [add_dotProduct, hw, hw', zero_add, single_dotProduct] using congrArg (· c ⬝ᵥ v) same
    exact Prod.ext rfl (funext fun c => add_right_cancel (congrFun same c))
  rwa [card_product, card_univ, Fintype.card_fun, Fintype.card_fin] at this

/-- A block vanishes if it reads only zeros, and otherwise with probability `|K|⁻ᵃ`. -/
theorem card_vanishing_le (y : n → K) (dense : Fintype.card K ^ a * #{i | y i = 0} ^ f ≤ Fintype.card n ^ f) :
    Fintype.card K ^ a * #{ω : (Fin f → n) × (Fin a → Fin f → K) | ∀ c, ω.2 c ⬝ᵥ y ∘ ω.1 = 0} ≤
      2 * Fintype.card ((Fin f → n) × (Fin a → Fin f → K)) := by
  classical
  let zeros : Finset (Fin f → n) := Fintype.piFinset fun _ => {i | y i = 0}
  have each (place : Fin f → n) : Fintype.card K ^ a * #{w : Fin a → Fin f → K | ∀ c, w c ⬝ᵥ y ∘ place = 0} ≤
      ((if place ∈ zeros then Fintype.card K ^ a else 0) + 1) * Fintype.card (Fin a → Fin f → K) := by
    split_ifs with mem
    · exact Nat.mul_le_mul (Nat.le_succ _) (card_le_univ _)
    · rw [zero_add, one_mul]
      exact card_annihilating_le fun zero => mem (by simpa [zeros] using fun k => congrFun zero k)
  calc _ = ∑ place : Fin f → n, Fintype.card K ^ a * #{w : Fin a → Fin f → K | ∀ c, w c ⬝ᵥ y ∘ place = 0} := by
        simp only [card_filter, Fintype.sum_prod_type, ← mul_sum]
    _ ≤ _ := sum_le_sum fun place _ => each place
    _ ≤ _ := by
        rw [← sum_mul, Fintype.card_prod, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [sum_add_distrib, Fintype.sum_ite_mem, sum_const, Fintype.card_piFinset_const, smul_eq_mul, mul_comm]
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
        omega

/-- If a block reads enough places, it is unlikely to read only zeros. -/
theorem exists_mul_pow_le_succ_pow (Q ρ : ℕ) : ∃ f, Q * ρ ^ f ≤ (ρ + 1) ^ f := by
  have lt_one : (ρ / (ρ + 1) : ℚ) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
  refine (exists_pow_lt_of_lt_one (Nat.one_div_pos_of_nat (n := Q)) lt_one).imp fun f small => ?_
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at small
  have : ρ ^ f * (Q + 1) < 1 * (ρ + 1) ^ f := mod_cast small
  linarith [(ρ ^ f).zero_le]

variable (K) in
/-- **Amplification.** At the price of `O(d)` instructions, a code of relative distance `1 / (ρ + 1)` becomes one whose
nonzero words vanish on fewer than `j` blocks, as soon as `j` blocks are slightly longer than the message. -/
theorem exists_amplifier (ρ a : ℕ) : ∃ c : ℕ, ∀ {m n : Type} [Fintype m] [Fintype n] [Nonempty n] (P : Matrix m n K),
    (∀ x, x ≠ 0 → Fintype.card n ≤ (ρ + 1) * hammingNorm (x ᵥ* P)) →
    ∀ d j t : ℕ, Fintype.card m + 4 * d < a * j → d ≤ 2 ^ t →
      ∃ A : Matrix n (Fin d × Fin a) K, HasCircuit A (2 * 2 ^ (t + c)) (t + c + 1) ∧
        ∀ x, x ≠ 0 → #{i | ∀ s, (x ᵥ* (P * A)) (i, s) = 0} < j := by
  obtain ⟨f, hf⟩ := exists_mul_pow_le_succ_pow (Fintype.card K ^ a) ρ
  refine ⟨a * f, fun {m n} _ _ _ P good d j t room le => ?_⟩
  classical
  have two : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have dense (x) (nonzero : x ≠ 0) : Fintype.card K ^ a * #{i | (x ᵥ* P) i = 0} ^ f ≤ Fintype.card n ^ f := by
    have split : #{i | (x ᵥ* P) i = 0} + hammingNorm (x ᵥ* P) = Fintype.card n := card_filter_add_card_filter_not _
    have zeros : #{i | (x ᵥ* P) i = 0} * (ρ + 1) ≤ Fintype.card n * ρ := by nlinarith [good x nonzero]
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos ρ.succ_pos f)
    calc _ = Fintype.card K ^ a * (#{i | (x ᵥ* P) i = 0} * (ρ + 1)) ^ f := by rw [mul_pow, mul_assoc]
      _ ≤ Fintype.card K ^ a * (Fintype.card n * ρ) ^ f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zeros f)
      _ ≤ _ := by rw [mul_pow, mul_left_comm]; exact Nat.mul_le_mul_left _ hf
  obtain ⟨ω, few⟩ := exists_few_bad (ι := Fin d) {x : m → K | x ≠ 0}
    (fun x _ => {ω : (Fin f → n) × (Fin a → Fin f → K) | ∀ c, ω.2 c ⬝ᵥ (x ᵥ* P) ∘ ω.1 = 0})
    (Fintype.card K ^ a) (2 * d) j (Nat.one_le_pow _ _ (by omega))
    (fun x hx => by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left d (card_vanishing_le _ (dense x (mem_filter.1 hx).2)))
    (calc _ ≤ Fintype.card (m → K) * (Fintype.card K ^ 2) ^ (2 * d) :=
          Nat.mul_le_mul (card_le_univ _) (Nat.pow_le_pow_left (Nat.pow_le_pow_left two 2) _)
      _ < _ := by
          rw [Fintype.card_fun, ← pow_mul, ← pow_mul, ← pow_add]
          exact Nat.pow_lt_pow_right two (by omega))
  refine ⟨ofEdges (fun e : (Fin d × Fin a) × Fin f => (ω e.1.1).1 e.2) Prod.fst fun e => (ω e.1.1).2 e.1.2 e.2,
    hasCircuit_ofEdges _ _ _ ?_, fun x nonzero => lt_of_le_of_lt (card_le_card fun i hi => ?_) (few x (by simpa))⟩
  · simpa [pow_add, mul_assoc] using Nat.mul_le_mul le (Nat.lt_two_pow_self (n := a * f)).le
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro s
    have := hi s
    rw [← vecMul_vecMul, vecMul_ofEdges, Fintype.sum_prod_type, sum_comm] at this
    simpa [dotProduct] using this

end RigidMatrices.SparseProgram

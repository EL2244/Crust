import ShannonKEM.ClassicalSecurity.LocatingErrors.DeletingColumns
/-!
# The final linear system

At the end the solver sets the columns on its stack to zero, and writes the syndrome as a sum of the
others. This gives the errors if none of them is on the stack and the other columns are independent.
-/
noncomputable section
namespace ShannonKEM.Search
open Classical Sum
variable {κ μ ρ : Type} {t : ℕ} [Fintype κ] [Fintype μ] [Fintype ρ]

/-- The syndrome, and the columns that are not `stacked`, each with its index below it. -/
def finalSystem (x : Instance ρ μ t) (σ : κ ↪ μ) (stacked : κ → Prop) : Table (Option κ) (ρ ⊕ μ) :=
  fun o i => o.elim (Sum.elim (fun i => x.1 i ⬝ᵥ x.2.1) (fun _ => 0) i)
    fun j => (1 + bit (stacked j)) * cols x σ (j, i)

/-- The solver's output: the indices that are left below the syndrome after elimination. -/
def readErrors (x : Instance ρ μ t) (σ : κ ↪ μ) (stacked : κ → Prop) (l : μ) : Bit :=
  slv.G (finalSystem x σ stacked ∘ some) (elements κ) (finalSystem x σ stacked none) (inr l)

/-- The gates that set up and solve this system, for `n` of the `m` columns and `r` rows. -/
def readoutCost (n r m : ℕ) : ℕ :=
  (n + 1) * (r + m) + n * (r * (r * 2) + (n + 1) * (r * 2 + (r + m) * 2))

/-- The columns that are not `stacked` are linearly independent. -/
def RestIndependent (H : Table ρ μ) (σ : κ ↪ μ) (stacked : κ → Prop) : Prop :=
  ∀ z : κ → Bit, (∀ j, z j = 1 → ¬ stacked j) → (∀ i, (H i ∘ σ.1) ⬝ᵥ z = 0) → ∀ j, z j = 0

/-- A few columns of a uniform matrix are rarely dependent, by a union bound over their sums. -/
theorem pr_not_restIndependent_le (σ : κ ↪ μ) (stacked : κ → Prop) {n : ℕ}
    (few : Nat.card {j // ¬ stacked j} ≤ n) :
    (Pr fun H : Table ρ μ => ¬ RestIndependent H σ stacked) ≤ (1 / 2) ^ Nat.card ρ * 2 ^ n := by
  let rest : {j // ¬ stacked j} ↪ κ := .subtype _
  refine (union (c := (1 / 2) ^ Nat.card ρ) (fun (w : {j // ¬ stacked j} → Bit) (H : Table ρ μ) =>
    (∃ j, w j ≠ 0) ∧ ∀ i, (fun j => H i ((rest.trans σ).1 j)) ⬝ᵥ w = 0)
    (fun H dependent => ?_) fun w => ?_).trans ?_
  · simp only [RestIndependent, Classical.not_forall] at dependent
    obtain ⟨z, support, vanishes, j, used⟩ := dependent
    exact ⟨z ∘ rest.1, ⟨⟨j, support j (ne0 used)⟩, used⟩, fun i =>
      (dot_comp rest (fun l one => ⟨⟨l, support l one⟩, rfl⟩) _).symm.trans (vanishes i)⟩
  · by_cases nonzero : ∃ j, w j ≠ 0
    · obtain ⟨j, used⟩ := nonzero
      rw [← pr_ker used, Pr, Pr, ← (unif_restrict (rest.trans σ).injective).pi
        fun M : Table ρ {j // ¬ stacked j} => ind (∀ c, M c ⬝ᵥ w = 0)]
      exact avg_le fun _ => ind_le And.right
    · exact avg_le_const fun _ => (ind_neg fun h => nonzero h.1).trans_le (by positivity)
  · rw [cast_card_fun, card_F]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two few) (by positivity)

/-- The system gives the errors if none of them is on the stack and the rest is independent. -/
theorem readErrors_eq {x : Instance ρ μ t} {σ : κ ↪ μ} {stacked : κ → Prop}
    (covers : Covers x.2.1 σ.1) (independent : RestIndependent x.1 σ stacked)
    (free : ∀ j, x.2.1 (σ.1 j) = 1 → ¬ stacked j) : readErrors x σ stacked = x.2.1 := by
  have combination (z : κ → Bit) (i) : comb z (finalSystem x σ stacked ∘ some) i =
      (fun j => cols x σ (j, i)) ⬝ᵥ fun j => (1 + bit (stacked j)) * z j :=
    Fintype.sum_congr _ _ fun j => by simp only [Function.comp, finalSystem, Option.elim]; ring
  have errorsStay : (fun j => (1 + bit (stacked j)) * (x.2.1 ∘ σ.1) j) = x.2.1 ∘ σ.1 := by
    funext j
    rcases F01 ((x.2.1 ∘ σ.1) j) with zero | one
    · rw [zero, mul_zero]
    · rw [bit, ite_eq_right (free j one), add_zero, one_mul]
  -- The errors solve the system, and every solution gives the same indices.
  have solves : finalSystem x σ stacked none ∘ inl =
      comb (x.2.1 ∘ σ.1) (finalSystem x σ stacked ∘ some) ∘ inl := funext fun i => by
    rw [Function.comp, Function.comp, combination, errorsStay]
    exact dot_comp σ covers _
  funext l
  rw [readErrors, slv_spec _ _ _ solves fun z vanishes l => ?_, combination, errorsStay,
    ← dot_unit l x.2.1, dot_comp σ covers]
  · exact (zero_add _).trans (congrArg (· ⬝ᵥ _) (funext fun j => by simp [cols, unit, eq_comm]))
  · rw [combination]
    refine dot_zero (independent _ (fun j one on => ?_) fun i =>
      (combination z (inl i)).symm.trans (vanishes i))
    rw [bit_one.2 on, CharTwo.add_self_eq_zero, zero_mul] at one
    exact zero_ne_one one

end ShannonKEM.Search

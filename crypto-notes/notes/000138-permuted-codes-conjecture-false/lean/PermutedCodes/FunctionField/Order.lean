import PermutedCodes.AGCodes

/-!
# Orders and values at one place

Degrees are computed in `ℤ`, so we pass from the valuation to its logarithm, the order `P.ord`. This file has the
everyday rules for orders, for the spaces `P.atLeast n`, and for the value of a function at `P`.
-/

noncomputable section

namespace PermutedCodes.Place

open WithZero (exp log)
open IsLocalRing (ResidueField)

variable {K F ι : Type} [Field K] [Field F] [Algebra K F] (P : Place K F) {f g : F} {m n : ℤ} {a b : K}

/-- The order of vanishing of `f` at `P`, which is negative at a pole. By convention `ord 0 = 0`. -/
def ord (f : F) : ℤ := -log (P.valuation f)

theorem valuation_eq (hf : f ≠ 0) : P.valuation f = exp (-P.ord f) := by simp [ord, hf]

@[simp] theorem ord_zero : P.ord 0 = 0 := by simp [ord]

@[simp] theorem ord_one : P.ord 1 = 0 := by simp [ord]

theorem ord_const (a : K) : P.ord (algebraMap K F a) = 0 := by
  by_cases a0 : a = 0 <;> simp [ord, Valuation.IsTrivialOn.eq_one, a0]

theorem ord_mul (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f * g) = P.ord f + P.ord g := by
  simp [ord, WithZero.log_mul, hf, hg, add_comm]

theorem ne_zero_of_ord_ne_zero (h : P.ord f ≠ 0) : f ≠ 0 := by rintro rfl; exact h P.ord_zero

theorem ord_smul (ha : a ≠ 0) (f : F) : P.ord (a • f) = P.ord f := by
  simp [ord, Algebra.smul_def, Valuation.IsTrivialOn.eq_one, ha]

@[simp] theorem ord_neg (f : F) : P.ord (-f) = P.ord f := by simp [ord]

@[simp] theorem ord_inv (f : F) : P.ord f⁻¹ = -P.ord f := by simp [ord, WithZero.log_inv]

@[simp] theorem ord_pow (f : F) (k : ℕ) : P.ord (f ^ k) = k * P.ord f := by simp [ord, WithZero.log_pow]

@[simp] theorem ord_zpow (f : F) (k : ℤ) : P.ord (f ^ k) = k * P.ord f := by simp [ord, WithZero.log_zpow]

theorem ord_div (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f / g) = P.ord f - P.ord g := by
  rw [div_eq_mul_inv, P.ord_mul hf (inv_ne_zero hg), ord_inv, sub_eq_add_neg]

/-- A function with a zero or a pole is transcendental. -/
theorem transcendental (h : P.ord f ≠ 0) : Transcendental K f :=
  P.valuation.transcendental_of_ne_one K f (P.ne_zero_of_ord_ne_zero h) fun one => h (by simp [ord, one])

theorem exists_ord_eq (n : ℤ) : ∃ t : F, t ≠ 0 ∧ P.ord t = n :=
  let ⟨t, ht⟩ := P.surjective (exp (-n))
  ⟨t, P.valuation.ne_zero_iff.1 (ht ▸ WithZero.exp_ne_zero), by simp [ord, ht]⟩

/-! ## Functions of order at least `n` -/

theorem mem_atLeast : f ∈ P.atLeast n ↔ (f ≠ 0 → n ≤ P.ord f) := by
  show P.valuation f ≤ exp (-n) ↔ _
  by_cases f0 : f = 0
  · simp [f0]
  · rw [P.valuation_eq f0, WithZero.exp_le_exp, neg_le_neg_iff, imp_iff_right f0]

theorem mem_of_le_ord (h : n ≤ P.ord f) : f ∈ P.atLeast n := P.mem_atLeast.2 fun _ => h

theorem mem_atLeast_of_nonpos (hn : n ≤ 0) : f ∈ P.atLeast n ↔ n ≤ P.ord f := by
  by_cases f0 : f = 0 <;> simp [mem_atLeast, f0, hn]

theorem mem_ring : f ∈ P.ring ↔ 0 ≤ P.ord f := P.mem_atLeast_of_nonpos le_rfl

theorem const_mem (a : K) : algebraMap K F a ∈ P.atLeast 0 := P.mem_of_le_ord (P.ord_const a).ge

theorem one_mem : (1 : F) ∈ P.atLeast 0 := P.ring.one_mem

theorem const_mem_one_iff : algebraMap K F a ∈ P.atLeast 1 ↔ a = 0 := by
  simp [mem_atLeast, P.ord_const]

/-- Reduction to the residue field, as a linear map. -/
def residue : P.atLeast 0 →ₗ[K] ResidueField P.ring where
  toFun f := IsLocalRing.residue P.ring ⟨f, f.2⟩
  map_add' _ _ := rfl
  map_smul' a f :=
    congrArg (IsLocalRing.residue P.ring) (a₂ := a • (⟨f, f.2⟩ : P.ring)) (Subtype.ext (Algebra.smul_def a f.1))

theorem residue_surjective : Function.Surjective P.residue := fun y =>
  let ⟨f, hf⟩ := IsLocalRing.residue_surjective y
  ⟨⟨f, f.2⟩, hf⟩

theorem residue_eq_zero {f : P.atLeast 0} : P.residue f = 0 ↔ f.1 ∈ P.atLeast 1 := by
  refine (IsLocalRing.residue_eq_zero_iff _).trans ((Valuation.mem_maximalIdeal_iff F P.valuation).trans ?_)
  exact WithZero.lt_mul_exp_iff_le (y := exp (-1)) WithZero.exp_ne_zero

variable {P}

theorem le_ord (hf : f ∈ P.atLeast n) (f0 : f ≠ 0) : n ≤ P.ord f := P.mem_atLeast.1 hf f0

theorem mem_of_le (hf : f ∈ P.atLeast n) (h : m ≤ n) : f ∈ P.atLeast m := P.mem_atLeast.2 fun f0 => h.trans (le_ord hf f0)

theorem mul_mem (hf : f ∈ P.atLeast m) (hg : g ∈ P.atLeast n) : f * g ∈ P.atLeast (m + n) := by
  show P.valuation (f * g) ≤ exp (-(m + n))
  rw [map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hf hg

theorem mul_mem_iff (hf : f ≠ 0) : f * g ∈ P.atLeast n ↔ g ∈ P.atLeast (n - P.ord f) := by
  by_cases g0 : g = 0
  · simp [g0]
  · simp [mem_atLeast, hf, g0, P.ord_mul hf g0, add_comm]

theorem pow_mem (hf : f ∈ P.atLeast n) (k : ℕ) : f ^ k ∈ P.atLeast (k * n) := by
  induction k with
  | zero => simpa using P.one_mem
  | succ k ih => rw [pow_succ]; exact mem_of_le (mul_mem ih hf) (by push_cast; linarith)

theorem prod_mem {s : Finset ι} {f : ι → F} {n : ι → ℤ} (h : ∀ i ∈ s, f i ∈ P.atLeast (n i)) :
    ∏ i ∈ s, f i ∈ P.atLeast (∑ i ∈ s, n i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using P.one_mem
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact mul_mem (h i (Finset.mem_cons_self ..)) (ih fun j hj => h j (Finset.mem_cons.2 (.inr hj)))

/-- Adding a function of higher order does not change the order. -/
theorem ord_add_of_mem (hf : f ≠ 0) (hg : g ∈ P.atLeast (P.ord f + 1)) : f + g ≠ 0 ∧ P.ord (f + g) = P.ord f := by
  have same := P.valuation.map_add_eq_of_lt_left (x := f) (y := g) <|
    lt_of_le_of_lt hg (by rw [P.valuation_eq hf, WithZero.exp_lt_exp]; omega)
  exact ⟨by rwa [← P.valuation.ne_zero_iff, same, P.valuation.ne_zero_iff], by rw [ord, same, ord]⟩

/-! ## Values -/

theorem hasValue_const (P : Place K F) (a : K) : P.HasValue (algebraMap K F a) a := by simp [HasValue]

theorem hasValue_zero_iff : P.HasValue f 0 ↔ f ∈ P.atLeast 1 := by simp [HasValue]

/-- At a rational place, every function without a pole takes a value in `K`. -/
theorem exists_hasValue (rational : P.degree = 1) (hf : f ∈ P.atLeast 0) : ∃ a, P.HasValue f a := by
  obtain ⟨a, ha⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 rational).2 (P.residue ⟨f, hf⟩)
  have zero := (map_sub P.residue ⟨f, hf⟩ ⟨_, P.const_mem a⟩).trans (sub_eq_zero.2 ha.symm)
  exact ⟨a, P.residue_eq_zero.1 zero⟩

namespace HasValue

theorem regular (hf : P.HasValue f a) : f ∈ P.atLeast 0 := by
  simpa using Submodule.add_mem _ (mem_of_le hf zero_le_one) (P.const_mem a)

theorem add (hf : P.HasValue f a) (hg : P.HasValue g b) : P.HasValue (f + g) (a + b) := by
  rw [HasValue, map_add, add_sub_add_comm]
  exact Submodule.add_mem _ hf hg

theorem sub (hf : P.HasValue f a) (hg : P.HasValue g b) : P.HasValue (f - g) (a - b) := by
  rw [HasValue, map_sub, sub_sub_sub_comm]
  exact Submodule.sub_mem _ hf hg

theorem mul (hf : P.HasValue f a) (hg : P.HasValue g b) : P.HasValue (f * g) (a * b) := by
  rw [HasValue, show f * g - algebraMap K F (a * b) =
    f * (g - algebraMap K F b) + algebraMap K F b * (f - algebraMap K F a) by rw [map_mul]; ring]
  exact Submodule.add_mem _ (mul_mem hf.regular hg) (mul_mem (P.const_mem b) hf)

theorem smul (hf : P.HasValue f a) (b : K) : P.HasValue (b • f) (b * a) :=
  Algebra.smul_def b f ▸ (P.hasValue_const b).mul hf

theorem pow (hf : P.HasValue f a) (k : ℕ) : P.HasValue (f ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using P.hasValue_const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {s : Finset ι} {f : ι → F} {a : ι → K} (h : ∀ i ∈ s, P.HasValue (f i) (a i)) :
    P.HasValue (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  rw [HasValue, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ h

theorem unique (ha : P.HasValue f a) (hb : P.HasValue f b) : a = b :=
  sub_eq_zero.1 <| P.const_mem_one_iff.1 <| by simpa using Submodule.sub_mem _ hb ha

end HasValue

end PermutedCodes.Place

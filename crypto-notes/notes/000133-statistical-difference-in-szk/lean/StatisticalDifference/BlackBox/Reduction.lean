import StatisticalDifference.Statements
import StatisticalDifference.UpperBound.Fast
import Shared.Cryptography.Ideal.Basic

/-!
# A black-box reduction

This is Lemma 3.3 again, with queries counted in place of time. Each copy of `Z_λ` takes one query and writes `m + 1` bits.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Finset

variable {m n n' : ℕ} {v v' : FunctionPair m → ℝ}

/-- Two algorithms can be run side by side. -/
theorem BlackBox.exists_entropy_add {q q' ℓ ℓ' : ℕ} (X : BlackBox m q ℓ) (X' : BlackBox m q' ℓ') :
    ∃ Z : BlackBox m (q + q') (ℓ + ℓ'), ∀ C, (Z.output C).entropy = (X.output C).entropy + (X'.output C).entropy := by
  refine ⟨⟨(X.algorithm.prod X'.algorithm).map fun A => A.1.bind fun y => A.2.map (Fin.append y), fun _ mem C => ?_⟩, fun C => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Law.mem_support_map.1 mem
    rw [Law.mem_support_prod] at hA
    simpa using Nat.add_le_add (X.few_queries _ hA.1 C) (X'.few_queries _ hA.2 C)
  · rw [← Law.entropy_prod, ← Law.entropy_map_of_injective ((X.output C).prod _) (f := fun y => Fin.append y.1 y.2)
      (Fin.appendEquiv ℓ ℓ').injective]
    simp [BlackBox.output, Law.prod]

/-- `v C` is the entropy gap of two black-box algorithms that use `n` samples. -/
def GapWithSamples (n : ℕ) (v : FunctionPair m → ℝ) : Prop :=
  ∃ X Y : BlackBox m n (n * (m + 1)), ∀ C, v C = (X.output C).entropy - (Y.output C).entropy

namespace GapWithSamples

theorem congr (h : GapWithSamples n v) (eq : ∀ C, v' C = v C) : GapWithSamples n v' := (funext eq : v' = v) ▸ h

theorem zero (n : ℕ) : GapWithSamples n fun _ : FunctionPair m => 0 :=
  let X : BlackBox m n (n * (m + 1)) := ⟨.pure (.ret fun _ => 0), by simp⟩
  ⟨X, X, fun _ => (sub_self _).symm⟩

theorem neg (h : GapWithSamples n v) : GapWithSamples n fun C => -v C :=
  let ⟨X, Y, eq⟩ := h
  ⟨Y, X, fun C => by simp [eq]⟩

theorem add (h : GapWithSamples n v) (h' : GapWithSamples n' v') : GapWithSamples (n + n') fun C => v C + v' C := by
  obtain ⟨X, Y, eq⟩ := h
  obtain ⟨X', Y', eq'⟩ := h'
  obtain ⟨XX, first⟩ := X.exists_entropy_add X'
  obtain ⟨YY, second⟩ := Y.exists_entropy_add Y'
  rw [GapWithSamples, add_mul]
  exact ⟨XX, YY, fun C => by rw [eq, eq', first, second, add_sub_add_comm]⟩

theorem mono (h : GapWithSamples n v) (le : n ≤ n') : GapWithSamples n' v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  exact (h.add (zero d)).congr fun _ => (add_zero _).symm

theorem sum {κ : Type} {n : κ → ℕ} {v : κ → FunctionPair m → ℝ} (s : Finset κ) (h : ∀ j, GapWithSamples (n j) (v j)) :
    GapWithSamples (∑ j ∈ s, n j) fun C => ∑ j ∈ s, v j C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero _).congr fun _ => sum_empty
  | insert j s new ih => simpa only [sum_insert new] using (h j).add ih

theorem int_mul (h : GapWithSamples 1 v) (N : ℤ) : GapWithSamples N.natAbs fun C => N * v C := by
  have copies (n : ℕ) : GapWithSamples n fun C => n * v C := by simpa using sum (range n) fun _ => h
  obtain ⟨n, rfl | rfl⟩ := N.eq_nat_or_neg
  · simpa using copies n
  · simpa using (copies n).neg

/-- The entropy of an experiment that makes one query, and outputs a bit and a string. -/
theorem entropy {Ω : Type} (μ : Law Ω) (query : Ω → F2 × Str m) (out : Ω → Str m → F2 × Str m) :
    GapWithSamples 1 fun C : FunctionPair m => (μ.map fun ω => out ω (C (query ω))).entropy := by
  obtain ⟨write⟩ : Nonempty (F2 × Str m ≃ Str (1 * (m + 1))) := ⟨Fintype.equivOfCardEq (by simp [pow_succ'])⟩
  refine ⟨⟨μ.map fun ω => .ask (query ω) fun y => .ret (write (out ω y)), fun _ mem C => ?_⟩, ⟨.pure (.ret fun _ => 0), by simp⟩,
    fun C => ?_⟩
  · obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 mem
    exact le_rfl
  · simpa [BlackBox.output] using (Law.entropy_map_of_injective (μ.map fun ω => out ω (C (query ω))) write.injective).symm

theorem one : GapWithSamples 1 fun _ : FunctionPair m => 1 :=
  (entropy (unif F2) (fun _ => (0, fun _ => 0)) fun b _ => (b, fun _ => 0)).congr fun _ =>
    ((Law.entropy_map_of_injective _ fun _ _ h => congrArg Prod.fst h).trans entropy_unif_F2).symm

theorem noisySample (ρ : ℝ) : GapWithSamples 1 fun C : FunctionPair m => (noisySample C.output ρ).entropy :=
  entropy (((unif F2).prod (unif (Str m))).prod (biasedBit ρ)) Prod.fst fun ω y => (ω.1.1 + ω.2, y)

end GapWithSamples

/-- A bound on the number of samples that a combination uses. -/
def Combination.samples (c : Combination) : ℕ := c.constant.natAbs + ∑ j, ((c.weight j).natAbs + (c.weight j).natAbs)

theorem Combination.gapWithSamples (c : Combination) (m : ℕ) :
    GapWithSamples c.samples fun C : FunctionPair m => c.value C.output :=
  ((GapWithSamples.one.int_mul c.constant).add (.sum univ fun j => ((GapWithSamples.noisySample 0).int_mul (c.weight j)).add
    ((GapWithSamples.noisySample (c.level j).val).int_mul (c.weight j)).neg)).congr fun C => by
      simp only [value, information_eq_sub _ (NoiseLevel.abs_val_le _), mul_one, mul_sub, ← sub_eq_add_neg]

theorem black_box_reduction : BlackBoxReduction := by
  obtain ⟨c, -, ⟨k, short⟩, separates⟩ := exists_fast_combination
  obtain ⟨d, few⟩ : PBound enc Combination.samples := PTime.pbound (by polytime)
  refine ⟨(k + 1) * d, fun t m => ?_⟩
  have cost : 0 < t.cost := Nat.ceil_pos.2 (div_pos (by positivity) (sub_pos.2 (Rat.cast_lt.2 t.gap)))
  have bound : (c t).samples ≤ (t.cost + 1) ^ ((k + 1) * d) := by
    rw [pow_mul]
    refine (few (c t)).trans (Nat.pow_le_pow_left ?_ d)
    exact ((codeLength_eq _).ge.trans (short t)).trans_lt (Nat.pow_lt_pow_right (by omega) k.lt_succ_self)
  obtain ⟨X, Y, value⟩ := ((c t).gapWithSamples m).mono bound
  exact ⟨X, Y, fun C => value C ▸ separates t _ C.output⟩

end StatisticalDifference

import KRW.Towers.Basic
import KRW.Towers.Programs

/-!
# The algorithm of Cook and Mertz (Lemma 8.5 and Appendix A)

All the layers of a tower share `k + 1` registers over a field of characteristic two. A layer works on top of whatever is in
them. It adds its value to one register and leaves the others as it found them.
-/

noncomputable section

namespace KRW

open Complexity Finset

namespace CookMertz

variable {ι K : Type} [Field K] {k c : ℕ}

/-- A bit as an element of the field. -/
def val (b : Bool) : K := if b then 1 else 0

/-- The multilinear polynomial that agrees with `f` on bits. -/
def extension (f : BoolFn (Fin k)) (z : Fin k → K) : K := ∑ a, val (f a) * ∏ l, (z l + val (!a l))

/-- The register that takes the result, and `k` others. -/
abbrev Registers (K : Type) (k : ℕ) : Type := K × (Fin k → K)

variable (K k) in
/-- A program with `c` layers adds `g(x)` to the first register and restores the others, whatever they hold. -/
def Adds (c : ℕ) (g : BoolFn ι) : Prop := Runs c fun x (R : Registers K k) => (R.1 + val (g x), R.2)

/-- Any other register can take the result instead. -/
theorem Adds.to_register {g : BoolFn ι} (h : Adds K k c g) (l : Fin k) :
    Runs c fun x (R : Registers K k) => (R.1, R.2 + Pi.single l (val (g x))) := by
  refine (Runs.conj h (σ := fun R => (R.2 l, Function.update R.2 l R.1)) fun _ => by simp).congr fun x R => ?_
  refine Prod.ext (by simp) (funext fun j => ?_)
  by_cases e : j = l <;> simp [e]

variable [CharP K 2]

theorem extension_val (f : BoolFn (Fin k)) (b : Fin k → Bool) : extension f (fun l => val (b l)) = (val (f b) : K) := by
  have factor (s t : Bool) : val s + val (!t) = if s = t then (1 : K) else 0 := by
    cases s <;> cases t <;> simp [val, CharTwo.add_self_eq_zero]
  simp [extension, factor, Fintype.prod_boole, ← funext_iff]

variable [Fintype K]

omit [CharP K 2] in
/-- A polynomial of low degree sums to zero over every line. -/
theorem sum_line (large : k + 1 < Fintype.card K) (f : BoolFn (Fin k)) (ρ ξ : Fin k → K) :
    ∑ ω : K, extension f (ω • ρ + ξ) = 0 := by
  have product (c : Fin k → K) : ∑ ω : K, ∏ l, (ω * ρ l + c l) = 0 := by
    simp only [prod_add, prod_mul_distrib, prod_const]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have : #t ≤ k := by simpa using card_le_univ t
    rw [← sum_mul, ← sum_mul, FiniteField.sum_pow_lt_card_sub_one (K := K) #t (by omega), zero_mul, zero_mul]
  simp only [extension, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun a _ => by rw [← mul_sum, product, mul_zero]

variable [Nonempty ι]

/-- One node of the tree. For each `ω ≠ 0`, scale the other registers by `ω`, add the values of the children to them, evaluate the
polynomial there, and undo both changes. The results add up to the value at `ω = 0`, where the old contents play no part. -/
theorem Adds.node (large : k + 1 < Fintype.card K) (hc : 1 ≤ c) (f : BoolFn (Fin k)) {g : Fin k → BoolFn ι}
    (h : ∀ l, Adds K k c (g l)) : Adds K k (Fintype.card K * (2 * k + 3) * c) fun x => f fun l => g l x := by
  classical
  have children : Runs (k * c) fun x (R : Registers K k) => (R.1, R.2 + fun l => val (g l x)) :=
    ((Runs.sum (fun (v : Fin k → K) (R : Registers K k) => (R.1, R.2 + v)) (by simp) (by simp [add_assoc]) (t := univ)
      fun l _ => (h l).to_register l).mono (by simp)).congr fun x R => by rw [univ_sum_single]
  have round (ω : K) (hω : ω ∈ univ.erase 0) :
      Runs ((2 * k + 3) * c) fun x (R : Registers K k) => (R.1 + extension f (ω • R.2 + fun l => val (g l x)), R.2) := by
    have scale (ω : K) := Runs.fixed (ι := ι) fun R : Registers K k => (R.1, ω • R.2)
    have evaluate := Runs.fixed (ι := ι) fun R : Registers K k => (R.1 + extension f R.2, R.2)
    refine ((((((scale ω).andThen children).andThen evaluate).andThen children).andThen (scale ω⁻¹)).mono (by nlinarith)).congr
      fun x R => Prod.ext rfl (funext fun l => ?_)
    simp [add_assoc, CharTwo.add_self_eq_zero, ne_of_mem_erase hω]
  refine ((Runs.sum (fun (δ : (Fin k → K) → K) (R : Registers K k) => (R.1 + δ R.2, R.2)) (by simp) (by simp [add_assoc])
    (δ := fun (ω : K) x ρ => extension f (ω • ρ + fun l => val (g l x))) round).mono ?_).congr fun x R => ?_
  · rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  · rw [Finset.sum_apply, sum_erase_eq_sub (mem_univ 0), sum_line large, zero_smul, zero_add, extension_val, zero_sub,
      CharTwo.neg_eq]

theorem Adds.tower (large : k + 1 < Fintype.card K) {h n : ℕ} {f : BoolFn (Fin n)} (tower : IsTower k h f) (hc : 1 ≤ c)
    {g : Fin n → BoolFn ι} (hg : ∀ l, Adds K k c (g l)) :
    Adds K k ((Fintype.card K * (2 * k + 3)) ^ h * c) fun x => f fun l => g l x := by
  induction tower generalizing c with
  | id => simpa using hg 0
  | layer f => simpa only [pow_one] using Adds.node large hc f hg
  | stack _ _ outer inner =>
    rw [pow_add, mul_assoc]
    exact outer (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))) hc)
      fun i => inner hc fun j => hg (finProdFinEquiv (i, j))

theorem size_le {k q h : ℕ} (hk : 2 ≤ k) (pos : 0 < q) (hq : q ≤ 3 * k) (hh : h ≤ k) :
    ((q * (2 * k + 3)) ^ h + 1) * (q * q ^ k) ≤ k ^ (10 * k) := by
  have base : 0 < q * (2 * k + 3) := by positivity
  have layers : (q * (2 * k + 3)) ^ h + 1 ≤ 2 * (q * (2 * k + 3)) ^ k := by
    have := Nat.pow_le_pow_right base hh
    have := Nat.pow_pos (n := k) base
    omega
  have each : q * (2 * k + 3) * q ≤ k ^ 5 * k ^ 3 :=
    calc q * (2 * k + 3) * q ≤ 3 * k * (2 * k + 3) * (3 * k) := by gcongr
      _ ≤ 2 ^ 5 * k ^ 3 := by nlinarith [Nat.mul_le_mul_right (k * k) hk]
      _ ≤ k ^ 5 * k ^ 3 := by gcongr
  have once : 2 * q ≤ k ^ (2 * k) :=
    calc 2 * q ≤ 2 ^ 3 * k := by omega
      _ ≤ k ^ 3 * k := by gcongr
      _ ≤ k ^ (2 * k) := Nat.pow_le_pow_right (n := k) (i := 4) (by omega) (by omega)
  calc _ ≤ 2 * (q * (2 * k + 3)) ^ k * (q * q ^ k) := Nat.mul_le_mul_right _ layers
    _ = 2 * q * (q * (2 * k + 3) * q) ^ k := by rw [mul_pow _ q]; ring
    _ ≤ k ^ (2 * k) * (k ^ 5 * k ^ 3) ^ k := Nat.mul_le_mul once (Nat.pow_le_pow_left each k)
    _ = k ^ (10 * k) := by rw [← pow_add, ← pow_mul, ← pow_add, ← add_mul]

end CookMertz

/-- **Lemma 8.5.** A tower of at most `k` layers has a branching program with at most `k^(10k)` nodes. -/
theorem IsTower.exists_program {k h n : ℕ} {f : BoolFn (Fin n)} (tower : IsTower k h f) (hk : 2 ≤ k) (hh : h ≤ k) :
    ∃ (S : Type) (_ : Fintype S) (B : ObliviousProgram (Fin n) S) (start : S) (accept : S → Bool),
      (B.length + 1) * Fintype.card S ≤ k ^ (10 * k) ∧ ∀ x, accept (B.run x start) = f x := by
  have : Nonempty (Fin n) := ⟨⟨0, tower.arity ▸ Nat.pow_pos (by omega)⟩⟩
  obtain ⟨K, _, _, _, large, small⟩ :
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2), k + 1 < Fintype.card K ∧ Fintype.card K ≤ 3 * k := by
    refine ⟨GaloisField 2 (Nat.log 2 (k + 1) + 1), inferInstance, .ofFinite _, inferInstance, ?_⟩
    rw [Fintype.card_eq_nat_card, GaloisField.card _ _ (Nat.succ_ne_zero _)]
    exact ⟨Nat.lt_pow_succ_log_self one_lt_two _, by have := Nat.pow_log_le_self 2 (x := k + 1) (by omega); omega⟩
  classical
  obtain ⟨B, short, hB⟩ := CookMertz.Adds.tower large tower le_rfl (g := fun i (x : Fin n → Bool) => x i)
    fun i => Runs.read i fun b (R : CookMertz.Registers K k) => (R.1 + CookMertz.val b, R.2)
  refine ⟨_, inferInstance, B, 0, fun R => R.1 = 1, le_trans ?_ (CookMertz.size_le hk (by omega) small hh), fun x => ?_⟩
  · exact Nat.mul_le_mul (by omega) (by simp)
  · simp [hB, CookMertz.val]

end KRW

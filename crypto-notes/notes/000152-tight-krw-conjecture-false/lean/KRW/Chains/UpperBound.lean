import KRW.Chains.Basic
import KRW.Chains.Polynomial
import KRW.Encryption.Nesting

/-!
# Any outer function on top of chains (Proposition 10.5)

The outer function is evaluated on the last ciphertexts of the chains, monomial by monomial, while the keys are being added up.
The monomials that involve an inconsistent chain are dropped.
-/

noncomputable section

namespace KRW.Chain

open Complexity Finset Measure

/-- Every Boolean function is a multilinear polynomial modulo 2. -/
theorem exists_coefficients {m : ℕ} (f : BoolFn (Fin m)) :
    ∃ c : Finset (Fin m) → F2, ∀ y, toF2 (f y) = ∑ A, c A * ∏ i ∈ A, toF2 (y i) := by
  refine ⟨fun A => ∑ a : Fin m → F2, toF2 (f fun i => a i = 1) * ∏ i ∈ Aᶜ, (a i + 1), fun y => ?_⟩
  calc toF2 (f y) = ∑ a : Fin m → F2, toF2 (f fun i => a i = 1) * ∏ i, (toF2 (y i) + (a i + 1)) := by
        simp only [← add_assoc, F2.prod_add_add_one fun i => toF2 (y i)]
        simp
    _ = _ := by
        simp only [Fintype.prod_add fun i => toF2 (y i), mul_sum, sum_mul]
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

variable {m N l t : ℕ}

/-- The ciphertexts for the monomial `A`. Those outside `A` are replaced by `(0, I)`, which encrypts `1` under every key. -/
def monomial (A : Finset (Fin m)) (x : Fin m → ChainBit N l t → Bool) (i : Fin m) : Ciphertext (Fin l) (Fin t) :=
  if i ∈ A then lastCiphertext (x i) else (0, 1)

open Classical in
/-- The chains that pass the check. -/
def passing (x : Fin m → ChainBit N l t → Bool) : Finset (Fin m) := {i | Consistent (x i)}

@[simp] theorem mem_passing {x : Fin m → ChainBit N l t → Bool} {i : Fin m} : i ∈ passing x ↔ Consistent (x i) := by
  simp [passing]

/-- A polynomial in the values of `m` chains is a row that depends on the keys, times a column that does not. -/
theorem row_dotProduct_sum (nest : Nesting m (Fin l) (Fin t)) (c : Finset (Fin m) → F2) (x : Fin m → ChainBit N l t → Bool) :
    nest.row (fun i => key (x i)) ⬝ᵥ ∑ A ∈ (passing x).powerset, c A • nest.column (monomial A x) =
      ∑ A, c A * ∏ i ∈ A, toF2 (chain N l t (x i)) := by
  have kept (A : Finset (Fin m)) (hA : A ⊆ passing x) :
      nest.row (fun i => key (x i)) ⬝ᵥ nest.column (monomial A x) = ∏ i ∈ A, toF2 (chain N l t (x i)) := by
    refine (nest.row_dotProduct_column (μ := fun i => if i ∈ A then toF2 (chain N l t (x i)) else 1) fun i => ?_).trans (by simp)
    by_cases hi : i ∈ A
    · simpa only [monomial, ite_eq_left hi] using (mem_passing.1 (hA hi)).encrypts
    · simp [monomial, hi, Encrypts]
  have dropped (A : Finset (Fin m)) (hA : ¬ A ⊆ passing x) : ∏ i ∈ A, toF2 (chain N l t (x i)) = 0 := by
    obtain ⟨i, hi, fails⟩ := not_subset.1 hA
    exact prod_eq_zero hi (by rw [chain_eq_false (mem_passing.not.1 fails), toF2_false])
  rw [dotProduct_sum, ← sum_subset (subset_univ (passing x).powerset) fun A _ hA => by
    rw [dropped A (mem_powerset.not.1 hA), mul_zero]]
  exact sum_congr rfl fun A hA => by rw [dotProduct_smul, kept A (mem_powerset.1 hA), smul_eq_mul]

/-- **Proposition 10.5.** The keys arrive at depth `2 log N`, and the encrypted value of `f` at depth `m + max {m, log N}`. -/
theorem _root_.KRW.maximum_on_chains : MaximumOnChains := by
  obtain ⟨C, polynomial⟩ := computes_polynomial
  refine ⟨C + 23, fun m N l f hm hl => ?_⟩
  have : NeZero l := ⟨by omega⟩
  obtain ⟨nest⟩ := nonempty_nesting (m := m) (Λ := Fin l) (T := Fin (m * l)) (by omega) (by simp)
  obtain ⟨c, hc⟩ := exists_coefficients f
  have ht : 2 ≤ m * l := Nat.mul_le_mul hm hl
  have hlt : l ≤ m * l := Nat.le_mul_of_pos_left l (by omega)
  have length : lg (Fintype.card (Coord m (Fin l))) ≤ 2 * lg (m * l) := by
    simpa using lg_le_of_le_pow (by linarith [Nat.mul_le_mul_right (m * l) ht] : m * l + 1 ≤ (m * l) ^ 2)
  generalize m * l = t at *
  -- Every lower-order term is at most a multiple of `log m · log t`.
  have m_one := one_le_lg hm
  have t_one := one_le_lg ht
  have m_le : lg m ≤ lg m * lg t := le_mul_of_one_le_right (lg_nonneg m) t_one
  have t_le : lg t ≤ lg m * lg t := le_mul_of_one_le_left (lg_nonneg t) m_one
  have C_le := mul_le_mul_of_nonneg_left m_le C.cast_nonneg
  have := mul_nonneg C.cast_nonneg (lg_nonneg m)
  have := le_max_left (m : ℝ) (lg N)
  have := le_max_right (m : ℝ) (lg N)
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * max (m : ℝ) (lg N) + (C + 16) * (lg m * lg t) := ⟨_, rfl⟩
  have keys : depth.Computes d fun x : Fin m → ChainBit N l t → Bool => nest.row fun i => key (x i) :=
    ((nest.computes_row le_rfl length).comp (.pi (d := 2 * lg N + 2) (by positivity)
      fun i => computes_key.comp_proj _ (IsProj.apply i))).mono (by linarith)
  have checks (i : Fin m) : depth.Decides (lg N + 15 * lg t) fun x : Fin m → ChainBit N l t → Bool => i ∈ passing x :=
    ((decides_consistent ht hlt).comp_proj _ (IsProj.apply i)).congr fun _ => mem_passing.symm
  have coefficients (A : Finset (Fin m)) : depth.Computes (14 * (lg m * lg t) + 1)
      fun x : Fin m → ChainBit N l t → Bool => c A • nest.column (monomial A x) :=
    .smul (.const (by positivity) (c A)) (((nest.computes_column le_rfl length).comp_proj (monomial A)
      (.pi fun i => .ite _ (isProj_lastCiphertext.comp (.apply i)) (.const _))).mono (by linarith))
  have value : depth.Computes d fun x : Fin m → ChainBit N l t → Bool =>
      ∑ A ∈ (passing x).powerset, c A • nest.column (monomial A x) :=
    .pi keys.nonneg fun r => ((polynomial _ _ m passing _ _ _ hm checks fun A => (coefficients A).apply r).mono
      (le_sub_iff_add_le.1 (max_le (by linarith) (by linarith)))).congr fun _ => (Finset.sum_apply ..).symm
  refine (of_le_iff (M := .depth)).2 ((((keys.dotProduct length value).eq_one.comp_proj
    fun (x : Fin m × ChainBit N l t → Bool) i v => x (i, v)).mono (by push_cast; linarith)).congr fun x => ?_)
  rw [row_dotProduct_sum nest c fun i v => x (i, v), ← hc, toF2_eq_one]
  rfl

end KRW.Chain

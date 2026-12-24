import ConstantDepthEncryption.Background.Parity
import ConstantDepthEncryption.SparseKeys.Assumption

/-!
# The candidate is secure (Proposition 13.5 (iii))

We use the sparse-key assumption three times. For the columns, it says that the public key looks like a uniform matrix. For the
rows of a uniform matrix, it says that each repetition of an encryption of 0 looks like one of 1. Then we change the key back.
The reductions can encrypt by themselves, because a sum of `log² λ` fixed rows takes only four layers.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Finset Matrix

variable {n ℓ κ R s d ν : ℕ} {B : GateSet} {ε : ℝ}

/-- One repetition of an encryption of `b`, as a random function of the public key. -/
def repetition (n κ : ℕ) : Bool → Law (Matrix (Fin n) (Fin n) F2 → Str n)
  | false => (sparseVector n κ).map fun z key => z ᵥ* key
  | true => law fun (y : Str n) _ => y

/-- The matrix `A` with the further column `y`. -/
def appendColumn (z : Matrix (Fin n) (Fin ℓ) F2 × Str n) : Matrix (Fin n) (Fin (ℓ + 1)) F2 :=
  Matrix.of fun i => Fin.snoc (z.1 i) (z.2 i)

/-- We may draw Bob's coins before the key. -/
theorem candidate_view_eq (b : Bool) : (candidate ℓ κ R).view (fun _ => b) =
    withValues R ((sparseProduct (ℓ + 1) ℓ κ).map appendColumn) (repetition (ℓ + 1) κ b) := by
  have enc (key) : (candidate ℓ κ R).enc key b = ((repetition (ℓ + 1) κ b).iid (Fin R)).map fun f i => f i key := by
    rw [← Law.pi_map _ fun _ (f : _ → Str (ℓ + 1)) => f key]
    cases b <;> rfl
  simp only [Encryption.view, enc]
  exact Law.bind_comm ((sparseProduct (ℓ + 1) ℓ κ).map appendColumn) _ fun key (f : Fin R → _ → _) =>
    .pure (key, fun i => f i key)

/-- For fixed coins, a repetition is a circuit of depth 4. -/
theorem repetition_hasCircuit (pos : 0 < ν) (sparse : κ ≤ ν ^ 2) (b : Bool) :
    ∀ f ∈ (repetition n κ b).support, HasCircuit .andOr f (n * (2 ^ ν + 1) ^ 5) 4 := by
  intro f mem
  cases b with
  | true =>
    obtain ⟨y, rfl⟩ := mem_support_law.1 mem
    exact .wiring
  | false =>
    obtain ⟨z, sampled, rfl⟩ := Law.mem_support_map.1 mem
    -- Each bit is the parity of at most `ν²` entries of the key.
    have parity (column : Fin n) :
        ShallowMap (2 ^ ν) 4 fun key : Matrix (Fin n) (Fin n) F2 => ∑ row with z row ≠ 0, key row column :=
      ShallowMap.sum (d := 0) le_rfl ((hammingNorm_le_of_mem_sparseVector sampled).trans sparse) fun row _ _ =>
        Shallow.input (show Idx (Matrix (Fin n) (Fin n) F2) from ⟨row, column, ()⟩)
    have selects : ∀ a b : F2, a * b = if a ≠ 0 then b else 0 := by decide
    have shallow : ShallowMap (2 ^ ν) 4 fun key : Matrix (Fin n) (Fin n) F2 => z ᵥ* key :=
      .pi fun column => (parity column).congr fun key => by simp only [vecMul, dotProduct, selects, sum_filter]
    simpa using (shallow.inAC0 (Nat.one_lt_two_pow pos.ne') four_pos).hasCircuit

/-- **Replacing the key by a uniform matrix.** -/
theorem candidate_key_looks_uniform (assumption : LookAlike B s d ε (sparseProduct n ℓ κ) (unif _)) :
    LookAlike B s d ε ((sparseProduct n ℓ κ).map appendColumn) (unif _) := by
  have bijective : Function.Bijective (appendColumn (n := n) (ℓ := ℓ)) := Function.bijective_iff_has_inverse.2
    ⟨fun key => (Matrix.of fun i j => key i j.castSucc, fun i => key i (Fin.last ℓ)), fun z => by ext <;> simp [appendColumn],
      fun key => Matrix.ext fun i j => by cases j using Fin.lastCases <;> simp [appendColumn]⟩
  rw [← law_bijective bijective]
  exact assumption.map_wiring _
    (show IsProj fun (z : (Fin n → Str ℓ) × Str n) i => (Fin.snoc (z.1 i) (z.2 i) : Str (ℓ + 1)) by fun_prop)

/-- **Security for a uniform matrix.** A sum of its rows is a sum of the columns of its transpose. -/
theorem repetitions_look_alike (assumption : LookAlike B s d ε (sparseProduct n n κ) (unif _)) :
    LookAlike B s d ε (withValue (unif _) (repetition n κ false)) (withValue (unif _) (repetition n κ true)) := by
  have transposed : unif (Matrix (Fin n) (Fin n) F2) = law transpose :=
    (law_bijective (Function.Involutive.bijective transpose_transpose)).symm
  have zero : withValue (unif _) (repetition n κ false) = (sparseProduct n n κ).map fun z => (z.1ᵀ, z.2) := by
    rw [transposed]
    simp only [withValue, repetition, Law.map_bind, law_map, vecMul_transpose]
    exact Law.bind_comm ..
  have one : withValue (unif _) (repetition n κ true) = (unif (Matrix _ _ F2 × Str n)).map fun z => (z.1ᵀ, z.2) := by
    rw [unif_map, law_prod', withValue]
    exact Law.bind_congr (unif (Str n)) fun y => congrArg (Law.map · (·, y)) transposed
  rw [zero, one]
  exact assumption.map_wiring _ (show IsProj fun z : (Fin n → Str n) × Str n => (fun i j => z.1 j i, z.2) by fun_prop)

/-- **The hybrid argument.** It has `R + 2` steps. -/
theorem candidate_secure_of_assumption {S : ℕ} (pos : 0 < ν) (sparse : κ ≤ ν ^ 2) (size : R * ((ℓ + 1) * (2 ^ ν + 1) ^ 5) + s ≤ S)
    (columns : LookAlike .andOr S (4 + d) ε (sparseProduct (ℓ + 1) ℓ κ) (unif _))
    (rows : LookAlike .andOr S (4 + d) ε (sparseProduct (ℓ + 1) (ℓ + 1) κ) (unif _)) :
    Secure (candidate ℓ κ R) .andOr s d ((R + 2) * ε) := by
  have small := repetition_hasCircuit (n := ℓ + 1) pos sparse
  let view (keys : Law (Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F2)) (b : Bool) := withValues R keys (repetition (ℓ + 1) κ b)
  -- One step makes the key uniform.
  have key (b : Bool) : LookAlike .andOr s d ε (view ((sparseProduct (ℓ + 1) ℓ κ).map appendColumn) b) (view (unif _) b) :=
    (candidate_key_looks_uniform (columns.mono size le_rfl le_rfl)).replace_argument (small b)
  -- Under a uniform key, `R` steps change the bit, one repetition at a time.
  have message : LookAlike .andOr s d (R * ε) (view (unif _) false) (view (unif _) true) :=
    (repetitions_look_alike (rows.mono size le_rfl le_rfl)).replace_functions (small false) (small true)
  rw [Secure, candidate_view_eq, candidate_view_eq]
  exact (((key true).trans message.symm).trans (key false).symm).weaken (by linarith)

/-- **Proposition 13.5 (iii).** -/
theorem candidate_secure : Statements.CandidateSecure := by
  intro c₀ d c
  have size : ∀ᶠ n : ℕ in atTop, n ^ c₀ * (n * (2 * n + 1) ^ 5) + n ^ c ≤ n ^ (c + c₀ + 7) := by growth
  have error : ∀ᶠ n : ℕ in atTop, ((n ^ c₀ + 2) * (1 / n ^ (c + c₀ + 7)) : ℝ) ≤ 1 / n ^ c := by growth
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ((sparse_product_looks_uniform (4 + d) (c + c₀ + 7)).and (size.and error))]
    with ℓ ⟨assumption, size, error⟩ κ R logSquared few
  have table : 2 ^ (Nat.log 2 (ℓ + 1) + 1) ≤ 2 * (ℓ + 1) := by have := Nat.pow_log_le_self 2 ℓ.add_one_ne_zero; omega
  refine (candidate_secure_of_assumption (Nat.succ_pos _) logSquared.bounds.2 (le_trans (by gcongr) size)
    (assumption ℓ κ le_rfl ℓ.le_succ logSquared) (assumption (ℓ + 1) κ ℓ.le_succ le_rfl logSquared)).weaken ?_
  rw [← Nat.cast_succ]
  exact le_trans (by gcongr; exact_mod_cast few) error

end ConstantDepthEncryption

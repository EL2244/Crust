import ConstantDepthEncryption.SparseKeys.CandidateCircuits.InnerProduct
import ConstantDepthEncryption.SparseKeys.CandidateCircuits.Sampler
import ConstantDepthEncryption.SparseKeys.Correctness
import ConstantDepthEncryption.SparseKeys.Formulas
import Shared.LinearAlgebra.Logb

/-!
# The candidate is in AC⁰ (Proposition 13.5 (i))

The sampler of sparse vectors is in AC⁰, and so is the inner product with a sparse vector. The paper cites both facts, and we
prove them in the folder `CandidateCircuits`. The remaining operations are a selection by Bob's bit and one OR.

The number `ν` is about `log λ`. It is large enough that vectors have at most `2 ^ ν` positions, and keys at most `ν²` ones.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Matrix

variable {ℓ κ R ν : ℕ}

/-- The step that Alice and Bob have in common: draw a sparse vector, and multiply a given matrix by it. -/
theorem shallow_sparse_product (two : 2 ≤ ν) (short : ℓ ≤ 2 ^ ν) (few : κ ≤ ν ^ 2) (n : ℕ) :
    ShallowRandom ((2 ^ ν) ^ 6) 25 fun A : Fin n → Str ℓ => (sparseVector ℓ κ).map fun k => (k, fun i => k ⬝ᵥ A i) := by
  obtain ⟨sample, shallow, samples⟩ := exists_shallow_sampler short few
  have sparse (coins) : hammingNorm (sample coins) ≤ ν ^ 2 :=
    (hammingNorm_le_of_mem_sparseVector (samples ▸ mem_support_law.2 ⟨coins, rfl⟩)).trans few
  have key := shallow.comp_wiring (Prod.snd (α := Fin n → Str ℓ))
  have product (i : Fin n) := key.sparse_dotProduct (y := fun z => z.1 i) .wiring two (by simpa using short) fun _ => sparse _
  exact ⟨fun z => (sample z.2, fun i => sample z.2 ⬝ᵥ z.1 i), .prodMk key.deeper (.pi product), fun A => by rw [samples, law_map]⟩

/-- Alice does this to a uniform matrix, and appends the product as a last column. -/
theorem candidate_gen_shallow (two : 2 ≤ ν) (short : ℓ < 2 ^ ν) (few : κ < ν ^ 2) :
    ShallowLaw ((2 ^ ν) ^ 6) 25 (candidate ℓ κ R).gen := by
  let keys (A : Fin (ℓ + 1) → Str ℓ) (z : Str ℓ × Str (ℓ + 1)) : (Fin (ℓ + 1) → Str (ℓ + 1)) × Str (ℓ + 1) :=
    (fun i => Fin.snoc (A i) (z.2 i), Fin.snoc z.1 1)
  let given (A : Fin (ℓ + 1) → Str ℓ) := (sparseVector ℓ κ).map fun k => keys A (k, fun i => k ⬝ᵥ A i)
  have from_matrix : ShallowRandom ((2 ^ ν) ^ 6) 25 given :=
    (shallow_sparse_product two short.le few.le (ℓ + 1)).map (g := keys) (e := 0) (.wiring (by fun_prop))
  refine (ShallowRandom.bind (d := 0) (g := fun _ => given) .unif
    (from_matrix.comp_wiring fun z : Unit × _ => z.2)).congr fun _ => ?_
  exact Law.bind_congr _ fun A => Law.map_congr (sparseVector ℓ κ) fun k => by simp only [keys, dotProduct_comm k]; rfl

/-- Bob does it to the transpose of the public key, and his bit selects either the product or a uniform vector. -/
theorem candidate_enc_shallow (two : 2 ≤ ν) (short : ℓ < 2 ^ ν) (few : κ < ν ^ 2) :
    ShallowRandom ((2 ^ ν) ^ 6) 27 (Function.uncurry (candidate ℓ κ R).enc) := by
  have sum_of_rows : ShallowRandom ((2 ^ ν) ^ 6) 25 fun B : Fin (ℓ + 1) → Str (ℓ + 1) =>
      (sparseVector (ℓ + 1) κ).map (· ᵥ* Matrix.of B) :=
    ((shallow_sparse_product two short few.le (ℓ + 1)).map (g := fun _ z => z.2) (e := 0) .wiring).comp_wiring
      fun (B : Fin (ℓ + 1) → Str (ℓ + 1)) column row => B row column
  exact .pi fun _ => ShallowRandom.unif.select sum_of_rows

/-- Decryption is one OR of inner products with the secret key, which is promised to be sparse. -/
theorem candidate_dec_shallow {w : ℕ} (two : 2 ≤ ν) (short : ℓ < 2 ^ ν) (few : κ < ν ^ 2) (wide : (2 ^ ν) ^ 6 ≤ w)
    (repetitions : R ≤ w) :
    ShallowMap w 18 (Function.uncurry fun sk : {sk : Str (ℓ + 1) // hammingNorm sk ≤ κ + 1} => (candidate ℓ κ R).dec sk) := by
  have key : ShallowMap ((2 ^ ν) ^ 6) 0 fun z : {sk : Str (ℓ + 1) // hammingNorm sk ≤ κ + 1} × (Fin R → Str (ℓ + 1)) => z.1.1 :=
    .wiring fun j => .inl ⟨.inl j, rfl⟩
  have product (i : Fin R) :=
    key.sparse_dotProduct (y := fun z => z.2 i) .wiring two (by simpa using short) fun z => z.1.2.trans few
  exact (Shallow.any (by simpa using repetitions) fun i => shallowMap_F2.1 ((product i).mono wide le_rfl)).decide.some

/-- Take `ν = ⌊log λ⌋ + 2`. -/
private theorem exists_exponent (rounded : IsLogSquared κ (ℓ + 1)) :
    ∃ ν, 2 ≤ ν ∧ ℓ < 2 ^ ν ∧ κ < ν ^ 2 ∧ 2 ^ ν ≤ (ℓ + 2) ^ 2 := by
  have lower : 2 ^ Nat.log 2 (ℓ + 1) ≤ ℓ + 1 := Nat.pow_log_le_self 2 ℓ.succ_ne_zero
  have upper : ℓ + 1 < 2 ^ Nat.log 2 (ℓ + 1) * 2 := Nat.lt_pow_succ_log_self one_lt_two (ℓ + 1)
  refine ⟨Nat.log 2 (ℓ + 1) + 2, by omega, by rw [pow_add]; omega, ?_, by rw [pow_add, add_sq]; omega⟩
  have nonneg : (0 : ℝ) ≤ Nat.log 2 (ℓ + 1) := Nat.cast_nonneg _
  have := pow_le_pow_left₀ (nonneg.trans (Real.natLog_two_le_logb _)) (Real.logb_lt_natLog_two_add_one (ℓ + 1)).le 2
  have : (κ : ℝ) < (Nat.log 2 (ℓ + 1) + 2) ^ 2 := by linarith [(abs_lt.1 rounded).2]
  exact_mod_cast this

/-- **Proposition 13.5 (i).** The depth is 27. The fan-in and the lengths are powers of `2 ^ ν`, and so the size is one too. -/
theorem candidate_in_AC0 : Statements.CandidateInAC0 := by
  refine ⟨27, fun c₀ => ?_⟩
  obtain ⟨c, large⟩ : ∃ c, 20 * c₀ + 200 ≤ c := ⟨_, le_rfl⟩
  refine ⟨2 * c, fun ℓ κ R rounded repetitions => ?_⟩
  obtain ⟨ν, two, short, few, polynomial⟩ := exists_exponent rounded
  have base : 2 ≤ 2 ^ ν := Nat.le_self_pow (by omega) 2
  have larger {a b : ℕ} (le : a ≤ b) : (2 ^ ν) ^ a ≤ (2 ^ ν) ^ b := Nat.pow_le_pow_right (by omega) le
  have size {a : ℕ} (le : a ≤ c) : (2 ^ ν) ^ a ≤ (ℓ + 2) ^ (2 * c) :=
    pow_mul (ℓ + 2) 2 c ▸ (larger le).trans (Nat.pow_le_pow_left polynomial c)
  replace repetitions : R ≤ (2 ^ ν) ^ c₀ := repetitions.trans (Nat.pow_le_pow_left short _)
  have keys : len (Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F2 × Str (ℓ + 1)) ≤ (2 ^ ν) ^ 3 :=
    calc _ = (ℓ + 1) * (ℓ + 1) + (ℓ + 1) := by simp
      _ ≤ (ℓ + 1) * (ℓ + 1) * 2 := by have := Nat.le_mul_self (ℓ + 1); omega
      _ ≤ 2 ^ ν * 2 ^ ν * 2 ^ ν := Nat.mul_le_mul (Nat.mul_le_mul short short) base
      _ = _ := by ring
  have ciphertext : len (Fin R → Str (ℓ + 1)) ≤ (2 ^ ν) ^ (c₀ + 1) := by simpa [pow_succ] using Nat.mul_le_mul repetitions short
  have plaintext : len (Option Bool) ≤ (2 ^ ν) ^ 1 := by rwa [len_option_bool, pow_one]
  have gen := (candidate_gen_shallow (R := R) two short few).inAC0_pow base keys
  have enc := (candidate_enc_shallow two short few).inAC0_pow base ciphertext
  have dec := (candidate_dec_shallow two short few (larger (Nat.le_add_left 6 c₀))
    (repetitions.trans (larger (c₀.le_add_right 6)))).inAC0_pow base plaintext
  exact ⟨gen.mono (size (by omega)) (by omega), enc.mono (size (by omega)) le_rfl, dec.mono (size (by omega)) (by omega),
    fun _ mem => (candidate_keys mem).2.2⟩

end ConstantDepthEncryption

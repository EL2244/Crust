import Standards.Rfc5869
import Standards.Sp80056c
import Standards.Sp80090a
import Standards.Sp800133.Lemmas
import Mathlib.Probability.Distributions.Uniform
import Theorems.Fips198
import Theorems.Sp800133.Entropy

/-! The min-entropy of `B` and of combined keys, and agreement with other documents. -/
namespace Standards.Sp800133
open Function
variable {k n : ℕ}

private theorem xor_injective (V : Vector Bool k) : Injective fun U : Vector Bool k => U ^^^ V := fun U U' e => by
  ext i hi
  have := congrArg (·[i]) e
  simp only [getElem_xor] at this
  cases h : V[i] <;> simpa [h] using this

/-- `B` has at least the min-entropy of `U`, however the independent `V` is selected. -/
theorem B_minEntropy (U V : PMF (Vector Bool k)) : minEntropy U ≤ minEntropy (U.bind fun U => V.map (B (some U))) :=
  minEntropy_pair U V fun V => (Option.some_injective _).comp (xor_injective V)

private def functions (k : ℕ) : Vector Bool k ≃ (Fin k → Bool) :=
  ⟨fun X i => X[i], .ofFn, fun _ => by ext; simp, fun _ => by ext; simp⟩

/-- The uniform distribution on strings of `k` bits. -/
noncomputable def uniform (k : ℕ) : PMF (Vector Bool k) := (PMF.uniformOfFintype (Fin k → Bool)).map .ofFn

theorem uniform_apply (x : Vector Bool k) : uniform k x = (2 ^ k)⁻¹ := by
  rw [← (functions k).symm_apply_apply x]
  exact (map_injective _ (functions k).symm.injective _).trans (by simp)

/-- If `U` is uniform, so is `B`. -/
theorem B_uniform (V : PMF (Vector Bool k)) :
    ((uniform k).bind fun U => V.map (B (some U))) = (uniform k).map some := by
  have (v : Vector Bool k) : (uniform k).map (· ^^^ v) = uniform k := PMF.ext fun x => by
    rw [uniform_apply, ← uniform_apply (x ^^^ v), ← map_injective (uniform k) (xor_injective v) (x ^^^ v)]
    congr 1; ext; simp
  erw [PMF.bind_comm _ V fun u v => .pure (B (some u) v), ← PMF.bind_const V ((uniform k).map some)]
  exact congrArg _ (funext fun v => by rw [← this v, PMF.map_comp, this]; rfl)

/-- The min-entropy of a string cannot exceed its length, and a uniform string attains it. -/
theorem minEntropy_le_length (U : PMF (Vector Bool k)) : minEntropy U ≤ k ∧ minEntropy (uniform k) = k := by
  have : minEntropy (uniform k) = k := by simp [minEntropy, uniform_apply, Real.logb_pow]
  refine ⟨this ▸ minEntropy_le _ fun y => ?_, this⟩
  have := Fintype.ofEquiv _ (functions k).symm
  rw [uniform_apply, ENNReal.inv_le_iff_le_mul (by simp) (by simp), ← U.tsum_coe, tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => le_iSup U x).trans_eq ?_
  simp [Fintype.card_congr (functions k)]

theorem maxStrength_eq (s n : ℕ) :
    (Password.fromRBG s n).maxStrength = Sp80090a.Security_strength_of_output n s := min_comm ..

/-- The min-entropies of independent keys of `ℓ₁, …, ℓₙ` bits add up. -/
theorem concatenation_minEntropy {ℓ : Fin n → ℕ} (K : (i : Fin n) → PMF (Vector Bool (ℓ i))) (h : n ≥ 2) :
    minEntropy ((independent K).map fun K => concatenation (List.ofFn fun i => K i) (∑ i, ℓ i)
      (by simpa [List.sum_ofFn, comp_def])) = ∑ i, minEntropy (K i) := by
  rw [minEntropy_map, minEntropy_independent]
  intro K K' e
  have := List.eq_iff_flatten_eq.2 ⟨congrArg Vector.toList e, by simp [comp_def]⟩
  exact funext fun i => Vector.toList_inj.1 (congrFun (List.ofFn_injective this) i)

/-- The result has at least the min-entropy of each of the independent keys. -/
theorem exclusiveOr_minEntropy (K : Fin n → PMF (Vector Bool k)) (D : List (Vector Bool k))
    (h : n ≥ 1 ∧ n + D.length ≥ 2 ∧ (n = 1 → xorAll D ≠ zeros k)) (i) :
    minEntropy (K i) ≤ minEntropy ((independent K).map fun K => exclusiveOr (List.ofFn K) D (by simpa using h)) := by
  refine minEntropy_le_independent K i fun K => (xor_injective _).comp ?_
  clear h
  have cons x (X : List (Vector Bool k)) : xorAll (x :: X) = x ^^^ xorAll X := by
    rw [← List.singleton_append, xorAll_append, xorAll_singleton]
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simpa [cons] using xor_injective _
    | succ i =>
      intro x y e
      refine ih (fun _ => .pure x) i (Fin.tail K) ?_
      ext j hj
      replace e := congrArg (·[j]) e
      simp only [List.ofFn_succ, cons, update_of_ne (Fin.succ_ne_zero i).symm, getElem_xor, Bool.xor_right_inj] at e
      simp only [← Fin.tail_update_succ]
      exact e

/-- The conditions of notes 1c and 2b give the key the min-entropy that it requires. -/
theorem concatenation_suffices {ℓ : Fin n → ℕ} (K : (i : Fin n) → PMF (Vector Bool (ℓ i))) (h : n ≥ 2) (required : ℝ) :
    SumSuffices (List.ofFn fun i => minEntropy (K i)) required ↔
      required ≤ minEntropy ((independent K).map fun K => concatenation (List.ofFn fun i => K i) (∑ i, ℓ i)
        (by simpa [List.sum_ofFn, comp_def])) := by
  rw [concatenation_minEntropy K h, SumSuffices, List.sum_ofFn]

theorem exclusiveOr_suffices (K : Fin n → PMF (Vector Bool k)) (D : List (Vector Bool k))
    (h : n ≥ 1 ∧ n + D.length ≥ 2 ∧ (n = 1 → xorAll D ≠ zeros k)) {required : ℝ}
    (one : OneSuffices (List.ofFn fun i => minEntropy (K i)) required) :
    required ≤ minEntropy ((independent K).map fun K => exclusiveOr (List.ofFn K) D (by simpa using h)) := by
  obtain ⟨_, hi, le⟩ := one
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hi
  exact le.trans (exclusiveOr_minEntropy K D h i)

section
open Fips198
variable {b L max : ℕ} (hash : HashFunction b L) (hm : 8 * max ≤ 2 ^ b) (sizes : 0 < L ∧ L ≤ b ∧ b + L < max)

/-- On bytes and without truncation, method 3 is HKDF-Extract. -/
theorem extraction_eq_HKDF (salt : Bytes) (K D : List Bytes) (h h' h'') :
    (extraction bitsMsb (@hash) salt (K.map bitsOfBytesMsb) (D.map bitsOfBytesMsb) (8 * L) h h').toList =
      bitsOfBytesMsb (Rfc5869.HKDF_Extract (.ofBitsMsb b L max (fun M _ => hash M) sizes) salt (K.flatten ++ D.flatten) h'') := by
  have (X : List Bytes) : (X.map bitsOfBytesMsb).flatten = bitsOfBytesMsb X.flatten := by induction X <;> simp_all
  rw [extraction, T, toList_first, List.take_of_length_le (by simp),
    HMAC_hash_congr (e := by rw [this, this, ← bitsOfBytesMsb_append])]
  exact HMAC_Msb _ hm ..

end

/-- With the shared secret as the key, method 3 is the extraction step of SP 800-56C, also for `Z || T`. -/
theorem extraction_eq_Sp80056c (hash : Sp80056c.ApprovedHash) (salt) (Z T : Bytes) (h h') :
    Subtype.val <$> (Sp80056c.Extraction.HMAC hash).MAC salt (Sp80056c.hybrid Z T) =
      some (extraction (b := hash.B) bitsMsb (fun x _ => hash.hash x fun m hm => by have := hash.sizes.2.2.2 m hm; omega) salt
        [bitsOfBytesMsb Z] [bitsOfBytesMsb T] (8 * hash.L) h h').toList := by
  rw [(extraction_one ..).2, Sp800133.T, toList_first, List.take_of_length_le (by simp),
    HMAC_hash_congr (e := (bitsOfBytesMsb_append ..).symm)]
  exact congrArg _ (dif_yes (by simp [Sp80056c.hybrid, Takes] at h' ⊢; omega) ..)

end Standards.Sp800133

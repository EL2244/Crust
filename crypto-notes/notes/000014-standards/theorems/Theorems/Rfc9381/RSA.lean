import Standards.Rfc9381.Kernel
import Theorems.Rfc8017.Encryption
import Theorems.Rfc8017.Keys

/-! Section 4. -/
namespace Standards.Rfc9381
open Rfc8017
variable {S : RSAFDHVRF} {P : PublicKey} {K : PrivateKey} {alpha salt : Bytes}

/-- The equation that the verifier checks, under any key. -/
theorem RSAFDHVRF_verify_eq_some {pi beta h} : RSAFDHVRF_verify S P alpha pi salt h = some beta ↔
    ∃ s ∈ S.MGF_salt P.n salt, ∃ EM ∈ MGF1 S.Hash (S.suite_string ++ [0x01] ++ s ++ alpha) (k P.n - 1),
      OS2IP pi < P.n ∧ OS2IP pi ^ P.e.val % P.n = OS2IP EM ∧
      ∃ h', S.Hash (S.suite_string ++ [0x02] ++ pi.toList) h' = beta := by
  simp only [RSAFDHVRF_verify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, RSAVP1_eq, RSAEP_eq, Option.mem_def]
  exact ⟨fun ⟨s, hs, _, ⟨lt, e⟩, EM, hEM, e', b⟩ => ⟨s, hs, EM, hEM, lt, e.trans e', _, b⟩,
    fun ⟨s, hs, EM, hEM, lt, e, _, b⟩ => ⟨s, hs, _, ⟨lt, rfl⟩, EM, hEM, e, b⟩⟩

/-- Under a valid key pair the verifier accepts the proof of the prover, and no other. -/
theorem RSAFDHVRF_verify_iff (hK : KeyPair P K) {pi beta} {h : k P.n < 2 ^ 32} {h' : k K.n < 2 ^ 32} :
    RSAFDHVRF_verify S P alpha pi salt h = some beta ↔
    (RSAFDHVRF_prove S K alpha salt h').map (·.toList) = some pi.toList ∧ RSAFDHVRF_proof_to_hash S pi h = beta := by
  obtain ⟨⟨n, hn⟩, e⟩ := P
  obtain rfl : K.n = n := hK.n_eq
  simp only [RSAFDHVRF_verify, RSAFDHVRF_prove, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Vector.toList_inj, exists_eq_right,
    I2OSP_eq_some, RSASP1_eq, RSAVP1_eq, ← RSADP_eq_some hK]
  simp only [RSADP_eq_some hK, exists_eq_right']
  exact ⟨fun ⟨s, hs, _, hm, EM, hEM, e, e'⟩ => ⟨⟨s, hs, EM, hEM, e ▸ hm⟩, e'⟩,
    fun ⟨⟨s, hs, EM, hEM, hm⟩, e⟩ => ⟨s, hs, _, hm, EM, hEM, rfl, e⟩⟩

/-- What the verifier accepts is the value of VRF_hash. -/
theorem RSAFDHVRF_hash_of_verify (hK : KeyPair P K) {pi beta h} {h' : k K.n < 2 ^ 32}
    (e : RSAFDHVRF_verify S P alpha pi salt h = some beta) : RSAFDHVRF_hash S K alpha salt h' = some beta := by
  obtain ⟨e₁, rfl⟩ := (RSAFDHVRF_verify_iff hK (h' := h')).1 e
  obtain ⟨pi', e₁, e'⟩ := Option.map_eq_some_iff.1 e₁
  simp only [RSAFDHVRF_hash, e₁, Option.map_some, RSAFDHVRF_proof_to_hash, e']

/-- Trusted uniqueness: under a valid key it holds without a computational assumption. -/
theorem RSAFDHVRF_unique {r} (hP : P.Valid r) {pi₁ pi₂ beta₁ beta₂ h}
    (e₁ : RSAFDHVRF_verify S P alpha pi₁ salt h = some beta₁)
    (e₂ : RSAFDHVRF_verify S P alpha pi₂ salt h = some beta₂) :
    pi₁ = pi₂ ∧ beta₁ = beta₂ := by
  obtain ⟨K, rfl, hK, -⟩ := hP.exists_key
  rw [RSAFDHVRF_verify_iff hK.keyPair.1 (h' := h)] at e₁ e₂
  obtain rfl := Vector.toList_inj.1 (Option.some.inj (e₁.1.symm.trans e₂.1))
  exact ⟨rfl, e₁.2.symm.trans e₂.2⟩

/-- A public key that is not valid can have two outputs for every input. -/
theorem RSAFDHVRF_not_unique : ∀ S ∈ [RSA_FDH_VRF_SHA256, RSA_FDH_VRF_SHA384, RSA_FDH_VRF_SHA512],
    alpha.length + 11 < S.Hash.max → let P : PublicKey := ⟨⟨9, by decide⟩, ⟨3, by decide⟩⟩
    ∃ pi₁ pi₂ beta₁ beta₂, RSAFDHVRF_verify S P alpha pi₁ salt (by decide) = some beta₁ ∧
      RSAFDHVRF_verify S P alpha pi₂ salt (by decide) = some beta₂ ∧ beta₁ ≠ beta₂ := by
  intro S hS h P
  obtain ⟨hs, l⟩ : S.MGF_salt 9 salt = some [0, 0, 0, 1, 9] ∧ S.suite_string.length = 1 := by
    have : MGF_salt 9 [] = some [0, 0, 0, 1, 9] := by decide +kernel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    obtain rfl | rfl | rfl := hS <;> exact ⟨this, rfl⟩
  obtain ⟨EM, e⟩ := Option.isSome_iff_exists.1 ((MGF1_isSome (Hash := S.Hash) (maskLen := k P.n - 1)
    (mgfSeed := S.suite_string ++ [0x01] ++ [0, 0, 0, 1, 9] ++ alpha)).2
      ⟨le_trans (by decide +kernel) (Nat.zero_le _), by simp; omega⟩)
  have z : OS2IP EM.toList = 0 :=
    congrArg OS2IP (List.eq_nil_of_length_eq_zero (EM.length_toList.trans (by decide +kernel)))
  refine ⟨octets _ [0] (by decide +kernel), octets _ [3] (by decide +kernel), _, _, ?_, ?_, Kernel.outputs_ne S hS⟩ <;>
    exact RSAFDHVRF_verify_eq_some.2 ⟨_, hs, _, e, by decide +kernel, .trans (by decide +kernel) z.symm, _, rfl⟩

/-- Proving fails only if the input of MGF1 is too long. -/
theorem RSAFDHVRF_prove_isSome (hn : 0 < K.n) {h s} (hs : S.MGF_salt K.n salt = some s) :
    (RSAFDHVRF_prove S K alpha salt h).isSome ↔ (S.suite_string ++ [0x01] ++ s ++ alpha).length + 4 < S.Hash.max := by
  have := S.Hash.sizes; have := k_spec hn
  have : k K.n - 1 ≤ 2 ^ 32 * S.Hash.L := by nlinarith [Nat.sub_le (k K.n) 1]
  refine .trans ?_ (MGF1_isSome.trans (and_iff_right this))
  simp only [RSAFDHVRF_prove, hs, Option.bind_eq_bind, Option.bind_some]
  cases MGF1 ..
  · rfl
  · rename_i EM
    have := OS2IP_lt EM.toList
    simpa [RSASP1_eq] using RSADP_I2OSP K (c := OS2IP EM) (by simp at this; omega)

/-- The salt of the ciphersuites is defined exactly if `k < 2^32`, and it determines `n`. -/
theorem MGF_salt_eq_some {n : ℕ} {s} : MGF_salt n salt = some s ↔
    s.length = 4 + k n ∧ OS2IP (s.take 4) = k n ∧ OS2IP (s.drop 4) = n := by
  simp only [MGF_salt, Option.bind_eq_bind, Option.bind_eq_some_iff, I2OSP_eq_some, Option.pure_def, Option.some.injEq]
  refine ⟨?_, fun ⟨a, b, c⟩ => ⟨octets 4 (s.take 4), b, octets _ (s.drop 4), c, by simp⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  simp [ha, hb, List.take_left', List.drop_left']

theorem MGF_salt_isSome {n : ℕ} (hn : 0 < n) : (MGF_salt n salt).isSome ↔ k n < 2 ^ 32 := by
  have := (k_spec hn).2.2
  simp only [MGF_salt, I2OSP]
  split_ifs <;> simp <;> omega

theorem RSA_FDH_VRF_hLen :
    RSA_FDH_VRF_SHA256.Hash.L = 32 ∧ RSA_FDH_VRF_SHA384.Hash.L = 48 ∧ RSA_FDH_VRF_SHA512.Hash.L = 64 := ⟨rfl, rfl, rfl⟩

end Standards.Rfc9381

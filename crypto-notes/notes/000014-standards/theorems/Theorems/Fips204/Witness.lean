import Standards.Fips204.Kernel
import Theorems.Fips204.Correctness

/-! The hypotheses of the theorems on correctness can be met. -/
namespace Standards.Fips204

theorem Verify_Sign_witness : ∀ P ∈ [ML_DSA_44, ML_DSA_65, ML_DSA_87], let _ : ParameterSet := P; ∃ ξ pk sk M ctx σ,
    ML_DSA.KeyGen (some ξ) = some (some (pk, sk)) ∧ ML_DSA.Sign sk M ctx deterministic = some (some σ) ∧
      ML_DSA.Verify pk M σ ctx = some true := by
  have of [ParameterSet] {ξ M ctx a b c} (h : Kernel.Known ξ M ctx a b c) : ∃ ξ pk sk M ctx σ,
      ML_DSA.KeyGen (some ξ) = some (some (pk, sk)) ∧ ML_DSA.Sign sk M ctx deterministic = some (some σ) ∧
        ML_DSA.Verify pk M σ ctx = some true := by
    obtain ⟨pk, sk, σ, hk, hs, -⟩ := h
    have hk : ML_DSA.KeyGen (some ξ) = some (some (pk, sk)) := by simp [KeyGen_eq, hk]
    exact ⟨_, _, _, _, _, _, hk, hs, Verify_Sign hk hs⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨@of ML_DSA_44 _ _ _ _ _ _ Kernel.mldsa44, @of ML_DSA_65 _ _ _ _ _ _ Kernel.mldsa65,
    @of ML_DSA_87 _ _ _ _ _ _ Kernel.mldsa87⟩

theorem HashVerify_HashSign_witness : let _ := ML_DSA_44; ∃ ξ pk sk M ctx PH h σ,
    ML_DSA.KeyGen (some ξ) = some (some (pk, sk)) ∧ HashML_DSA.Sign sk M ctx PH deterministic h = some (some σ) ∧
      HashML_DSA.Verify pk M σ ctx PH h = some true := by
  intro _
  obtain ⟨ξ, _, _, _, _, _, pk, sk, σ, hk, hs, -⟩ : ∃ ξ M ctx a b c, Kernel.KnownHash ξ M ctx a b c :=
    ⟨_, _, _, _, _, _, Kernel.hash44⟩
  have hk : ML_DSA.KeyGen (some ξ) = some (some (pk, sk)) := by simp [KeyGen_eq, hk]
  exact ⟨_, _, _, _, _, _, _, _, hk, hs, HashVerify_HashSign hk hs⟩

end Standards.Fips204

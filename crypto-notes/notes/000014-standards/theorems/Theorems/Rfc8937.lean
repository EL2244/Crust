import Standards.Rfc8937.Lemmas
import Theorems.Basic

/-! A counter as `tag2`, and outputs of any length. -/
namespace Standards.Rfc8937
variable {SK Message : Type}

/-- A counter of `L'` bytes gives nonces for `256^L'` uses. -/
theorem Nonces_counter {L L' k : ℕ} (h : k ≤ 256 ^ L') (G : ℕ → RBG L) (tag1 : ℕ → Message) (sk : ℕ → SK) :
    Nonces ((List.range k).filterMap fun i => (G i).map (⟨·, tag1 i, sk i, bytesBE (n := L') (.ofNat _ i)⟩)) := by
  refine List.pairwise_filterMap.2 (List.Pairwise.imp_of_mem (fun hi hj hij u hu v hv _ e => ?_) List.pairwise_lt_range)
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hu
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hv
  have := congrArg natOfBytesBE e
  rw [List.mem_range] at hi hj
  simp only [natOfBytesBE_bytesBE, BitVec.toNat_ofNat, pow_mul, Nat.reducePow] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- With HKDF and such a counter, `⌈n / L⌉` invocations give `n` bytes, for any outputs of `G`. -/
theorem exists_invocations (Sig : SK → Message → Bytes) (H Hash : Hash) [NeZero Hash.L] (h) (sk : SK) (tag1 : Message)
    (G : ℕ → RBG Hash.L) {L' n : ℕ} (hL : Hash.B + Hash.L + L' + 1 < Hash.max) (hn : n ≤ 256 ^ L' * Hash.L) :
    ∃ calls : List (Invocation (Wrapper.HKDF Sig H Hash h)), calls.length = ceilDiv n Hash.L ∧
      (calls.map (·.n)).sum = n ∧ calls.map (·.G) = (List.range calls.length).map G ∧
      calls.map (·.tag2) = (List.range calls.length).map (fun i => (bytesBE (n := L') (.ofNat _ i)).toList) ∧
      Nonces (Invocation.uses sk tag1 calls) := by
  let call i : Invocation (Wrapper.HKDF Sig H Hash h) :=
    ⟨G i, bytesBE (n := L') (.ofNat _ i), min Hash.L (n - i * Hash.L), ⟨by omega, by simpa⟩, by simp [Bounded]⟩
  have sum k : (((List.range k).map call).map (·.n)).sum = min n (k * Hash.L) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]; simp [call, add_mul]; omega
  refine ⟨(List.range (ceilDiv n Hash.L)).map call, by simp, ?_, by simp [call], by simp [call], ?_⟩
  · rw [sum, min_eq_left (le_ceilDiv_mul ..)]
  · rw [Invocation.uses, List.filterMap_map]; exact Nonces_counter (ceilDiv_le hn) G _ _

end Standards.Rfc8937

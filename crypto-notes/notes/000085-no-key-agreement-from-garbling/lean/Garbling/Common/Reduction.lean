import Garbling.Common.NormalForm
import Garbling.Common.RandomTable

/-! # It is enough to break long conversations -/

noncomputable section
namespace Garbling
open Cryptography Classical

open NormalForm in
/-- An attack on the normal form is an attack on the protocol. Eve pads the transcript, and tosses her coins at the
start. -/
theorem breaks_of_broken {A B M K : Type} [Inhabited K] {P : OracleProtocol Query Answer A B M K} {mode : Mode}
    {F : Format} {n c : ℕ} {δ : ℝ} (cost : ProtocolCost P Query.length n) (enough : P.messages + 2 ≤ n)
    (h : (conversation P n).Broken mode F c δ) : ∃ E : Eavesdropper M K, EveCost E c ∧ BreaksWithLoss mode F P E δ := by
  obtain ⟨L, hn, hc, E, cheap, close⟩ := h
  choose μ cheap same using fun tr =>
    (cheap (pad n tr)).exists_law ((tableOn mode (queriesUpTo L)).support.image (eveOracle F))
  refine ⟨μ, cheap, (breaksWithLoss_iff cost cheap hn hc).2 ?_⟩
  let unpad (o : List (Option M) × K × K) := (o.1.filterMap id, o.2)
  have unpad_pad {O : Table} {o} (ho : o ∈ (execution P O).support) : (pad n o.1).filterMap id = o.1 := by
    obtain ⟨a, -, ho⟩ := Law.mem_support_bind.1 ho
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 ho
    exact (filterMap_pad _ _).trans
      (List.take_of_length_le ((Protocol.length_history' _ _ _ _).trans_le (show P.messages ≤ n by omega)))
  have real (O : Table) : ((conversation P n).outcome O).map unpad = execution P O := by
    rw [outcome_conversation cost enough, Law.map_map]
    exact (Law.map_congr_support _ (g := fun o => o) fun o ho => by simp only [unpad, unpad_pad ho]).trans
      (Law.map_id _)
  have := close.map unpad
  simp only [Law.bind_map, real] at this
  convert this using 1
  refine Law.bind_congr_support _ fun H hH => ?_
  rw [outcome_conversation cost enough, Law.map_bind]
  refine Law.bind_congr_support _ fun o ho => ?_
  simp only [← same _ _ (Finset.mem_image_of_mem _ hH), Law.map_map, unpad, unpad_pad ho]

/-- It suffices to break conversations, for large `n` and with loss `O(1 / n)` (end of Section 5.2). -/
theorem allProtocolsBroken_of_conversations {mode : Mode} {formats : Format → Prop} {k : ℕ}
    (h : ∃ c n₀ : ℕ, ∀ F, formats F → ∀ n ≥ n₀, ∀ C : Conversation n, C.Broken mode F (c * n ^ k) (c / n)) :
    ∃ c : ℕ, ∀ F, formats F → AllProtocolsBroken mode F fun n => c * n ^ k := by
  obtain ⟨c, n₀, h⟩ := h
  refine ⟨c * (c + n₀ + 3) ^ k, fun F hF A B M K P n pos cost messages => ?_⟩
  obtain ⟨a⟩ := P.secretA.nonempty
  let _ : Inhabited K := ⟨(P.keyA a []).run fun _ => .error⟩
  have : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right _ pos
  have size : (c + n₀ + 3) * n = c * n + n₀ * n + 3 * n := by ring
  obtain ⟨E, cheap, breaks⟩ := breaks_of_broken (P := P) (n := (c + n₀ + 3) * n)
    (fun O a ha b hb => (cost O a ha b hb).trans (by omega)) (by omega) (h F hF _ (by omega) _)
  refine ⟨E, by simpa only [Nat.mul_pow, Nat.mul_assoc] using cheap, fun event => (breaks event).trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (by omega : c * n ≤ (c + n₀ + 3) * n)

end Garbling

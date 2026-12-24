import WhiteBox.Background.Spelling
import WhiteBox.Protocols.Batch
import WhiteBox.Protocols.Messages

/-!
# Key agreement (Theorem 5.1(a))

The parties run a real batch. Bob speaks first, so he is the party `A` of a `Protocol`.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Generator

variable {p : ℕ → Params} {G : ∀ t, Generator (p t)} {m : ℕ → ℕ} (B : Spelling fun t => Fin (m t) → (G t).BobCoins)
  (A : Spelling fun t => Fin (m t) → Block (p t)) (M : Spelling fun t => Fin (m t) → (G t).Transcript)

/-- The protocol, for given ways of writing Bob's coins, Alice's inputs and the messages as strings. -/
def keyAgreement (t : ℕ) : Protocol (Str (B.length t)) (Str (A.length t)) (Str (M.length t)) F2 where
  secretA := unif _
  secretB := unif _
  messages := 2 * (p t).L + 1
  sayA b sent := M.write t fun j => (G t).bobSays (B.read t b j) sent.length (M.last t sent j)
  sayB v sent := M.write t fun j =>
    (G t).aliceSays ((G t).walk (A.read t v j) (M.last t sent j)) sent.length (M.last t sent j)
  keyA b sent := (G t).bobXor fun j => (G t).heard (B.read t b j) (M.last t sent j)
  keyB v sent := (G t).aliceXor (A.read t v) (M.last t sent)

/-- Its messages and outputs are those of a real batch. -/
theorem outcome_keyAgreement (t : ℕ) : (keyAgreement B A M t).outcome = law fun u : Fin (m t) → _ =>
    let x := (G t).executeAll u
    (fun n => M.write t fun j => (G t).upTo n.val ((G t).transcripts x j), (G t).bobXor x,
      (G t).aliceXor (fun j => (u j).2) ((G t).transcripts x)) := by
  rw [law_unzip, Protocol.outcome, show (keyAgreement B A M t).secretA = _ from (B.law_write t).symm,
    show (keyAgreement B A M t).secretB = _ from (A.law_write t).symm]
  simp only [law_bind, law_map]
  refine Law.bind_congr _ fun b => law_congr fun v => ?_
  obtain ⟨view, last⟩ := M.view_eq (keyAgreement B A M t) (a := B.write t b) (b := A.write t v)
    (f := fun n τ j => (G t).bobSays (b j) n (τ j)) (g := fun n τ j => (G t).aliceSays ((G t).walk (v j) (τ j)) n (τ j))
    (fun n j => (G t).upTo n ((G t).transcript ((G t).execute (b j, v j)))) (by simp [keyAgreement]) (by simp [keyAgreement])
    (fun τ => funext fun j => (G t).bobSays_zero ((G t).execute (b j, v j)) _)
    (fun i => funext fun j => (G t).aliceSays_walk (b j, v j) i)
    (fun i => funext fun j => (G t).bobSays_upTo ((G t).execute (b j, v j)) i) rfl
  refine Prod.ext view (Prod.ext ?_ ?_)
  · change (G t).bobXor _ = _
    rw [last, B.read_write]
    exact Finset.sum_congr rfl fun j _ => (G t).bobOutput_heard ((G t).execute (b j, v j)) (Nat.le_succ _)
  · change (G t).aliceXor _ _ = _
    simp only [last, A.read_write, upTo_last]
    rfl

theorem error_keyAgreement (t : ℕ) : (keyAgreement B A M t).error ≤ m t * (G t).error := by
  rw [Protocol.error_eq_outcome, outcome_keyAgreement]
  exact (G t).pr_xors_differ (m t)

variable {s : Setting}

theorem keyAgreement_isEfficient (hG : PGenerator enc G s.honest) (hm : PTime enc m) :
    IsEfficientProtocol s (keyAgreement B A M) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, PTime.polyTime (by simp only [keyAgreement]; ptime), ?_, ?_, ?_, ?_⟩ <;>
    simp only [Setting.deterministic_iff, keyAgreement, Function.uncurry] <;> relative

theorem keyAgreement_isKeyAgreement (efficient : IsEfficient s G) (correct : IsCorrect G)
    (batch : SecureBatch s.hostile G m) : IsKeyAgreement s (keyAgreement B A M) := by
  have hm := batch.size
  have hG := efficient.hostile
  have count : PTime enc fun t => (keyAgreement B A M t).messages := by simp only [keyAgreement]; ptime
  refine ⟨keyAgreement_isEfficient B A M (isEfficient_iff.1 efficient) hm,
    negligible_of_le_mul m correct (fun _ => protocol_error_nonneg _) (error_keyAgreement B A M),
    LooksLike.indistinguishable ?_⟩
  -- The messages are computed from the transcript.
  exact (batch.real.map fun t τ (n : Fin (keyAgreement B A M t).messages) => M.write t fun j => (G t).upTo n.val (τ j)).congr
    fun t => by rw [Protocol.session_eq_outcome, outcome_keyAgreement]; rfl

end WhiteBox

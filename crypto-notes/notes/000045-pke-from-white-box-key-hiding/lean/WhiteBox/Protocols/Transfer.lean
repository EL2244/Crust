import WhiteBox.Background.Spelling
import WhiteBox.Protocols.Batch
import WhiteBox.Protocols.Messages

/-!
# Oblivious transfer (Theorem 5.1(b))

Bob sends and Alice receives. They run two batches, and Bob masks his two bits with his two outputs. Alice makes batch `σ`
real and simulates the other. Bob cannot tell which is which, and in the simulated batch Alice knows no more than an
eavesdropper.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Generator

/-! ## Two batches side by side -/

namespace Generator
variable {p : Params} (G : Generator p) {m : ℕ} (μ : F2 → F2) (σ : F2)

/-- The transcripts of two batches, each with a masked bit. -/
abbrev Exchange (m : ℕ) : Type := F2 → (Fin m → G.Transcript) × F2

/-- All that is said, given Bob's bits and his view of the two batches. -/
def exchange (x : F2 → Fin m → G.Execution) : G.Exchange m := fun β => (G.transcripts (x β), G.bobXor (x β) + μ β)

/-- The part of it that is known after message `n`. The masked bits come in the last message. -/
def exchangeUpTo (n : ℕ) (τ : G.Exchange m) : G.Exchange m :=
  fun β => (fun j => G.upTo n ((τ β).1 j), if n = 2 * p.L then (τ β).2 else 0)

/-- Bob answers in both batches. -/
def senderSays (b : F2 → Fin m → G.BobCoins) (n : ℕ) (τ : G.Exchange m) : G.Exchange m :=
  G.exchangeUpTo n (G.exchange μ fun β j => G.heard (b β j) ((τ β).1 j))

/-- Alice encrypts the inputs `v` in batch `σ`, and reads out the addresses `c` in the other. -/
def receiverSays (v : Fin m → Block p) (c : Fin m → Addresses p) (n : ℕ) (τ : G.Exchange m) : G.Exchange m :=
  fun β => (fun j => G.aliceSays (if β = σ then G.walk (v j) ((τ β).1 j) else c j) n ((τ β).1 j), 0)

theorem senderSays_zero (x : F2 → Fin m → G.Execution) (τ : G.Exchange m) :
    G.senderSays μ (fun β j => (x β j).1) 0 τ = G.exchangeUpTo 0 (G.exchange μ x) :=
  funext fun β => Prod.ext (funext fun j => G.bobSays_zero (x β j) _)
    (ite_congr rfl (fun _ => by have := p.positive.1; omega) fun _ => rfl)

theorem senderSays_upTo (x : F2 → Fin m → G.Execution) (i : ℕ) :
    G.senderSays μ (fun β j => (x β j).1) (2 * i + 2) (G.exchangeUpTo (2 * i + 1) (G.exchange μ x)) =
      G.exchangeUpTo (2 * i + 2) (G.exchange μ x) := by
  refine funext fun β => Prod.ext (funext fun j => G.bobSays_upTo (x β j) i) (ite_congr rfl (fun _ => ?_) fun _ => rfl)
  exact congrArg (· + μ β) (Finset.sum_congr rfl fun j _ => G.bobOutput_heard (x β j) (by omega))

theorem receiverSays_upTo (u : Fin m → G.BobCoins × Block p) (y : Fin m → G.Execution) (i : ℕ) :
    let τ := G.exchange μ (arrange σ (G.executeAll u) y)
    G.receiverSays σ (fun j => (u j).2) (fun j => (y j).2) (2 * i + 1) (G.exchangeUpTo (2 * i) τ) =
      G.exchangeUpTo (2 * i + 1) τ := by
  refine funext fun β => Prod.ext (funext fun j => ?_) (ite_eq_right (by omega)).symm
  simp only [receiverSays, exchangeUpTo, exchange, transcripts, arrange]
  split_ifs
  exacts [G.aliceSays_walk (u j) i, G.aliceSays_upTo i fun _ _ _ => rfl]

end Generator

namespace PGenerator
variable {α : Type} {e : α → Tree} {p : α → Params} {G : ∀ a, Generator (p a)} {π : Power} {m n : α → ℕ}
  (h : PGenerator e G π) (hm : PTime e m) {μ : α → F2 → F2} {τ : ∀ a, (G a).Exchange (m a)}
include h hm

@[ptime] theorem exchange {x : ∀ a, F2 → Fin (m a) → (G a).Execution} (hμ : PTime e μ) (hx : PTime e x) :
    Time e (fun a => (G a).exchange (μ a) (x a)) π := by unfold Generator.exchange; relative

@[ptime] theorem exchangeUpTo (hn : PTime e n) (hτ : PTime e τ) : PTime e fun a => (G a).exchangeUpTo (n a) (τ a) := by
  unfold Generator.exchangeUpTo; ptime

@[ptime] theorem senderSays {b : ∀ a, F2 → Fin (m a) → (G a).BobCoins} (hμ : PTime e μ) (hb : PTime e b) (hn : PTime e n)
    (hτ : PTime e τ) : Time e (fun a => (G a).senderSays (μ a) (b a) (n a) (τ a)) π := by
  unfold Generator.senderSays; relative

@[ptime] theorem receiverSays {σ : α → F2} {v : ∀ a, Fin (m a) → Block (p a)} {c : ∀ a, Fin (m a) → Addresses (p a)}
    (hσ : PTime e σ) (hv : PTime e v) (hc : PTime e c) (hn : PTime e n) (hτ : PTime e τ) :
    Time e (fun a => (G a).receiverSays (σ a) (v a) (c a) (n a) (τ a)) π := by unfold Generator.receiverSays; relative

end PGenerator

/-! ## The protocol -/

variable {p : ℕ → Params} {G : ∀ t, Generator (p t)} {m : ℕ → ℕ} (B : Spelling fun t => F2 → Fin (m t) → (G t).BobCoins)
  (A : Spelling fun t => (Fin (m t) → Block (p t)) × (Fin (m t) → Addresses (p t)))
  (M : Spelling fun t => (G t).Exchange (m t))

/-- The protocol, for given ways of writing Bob's coins, Alice's coins and the messages as strings. Her coins are the inputs
for the real batch and the addresses for the simulated one. -/
def transfer (t : ℕ) : Transfer (B.length t) (A.length t) (M.length t) where
  messages := 2 * (p t).L + 1
  sender μ b sent := M.write t ((G t).senderSays μ (B.read t b) sent.length (M.last t sent))
  receiver σ a sent := M.write t ((G t).receiverSays σ (A.read t a).1 (A.read t a).2 sent.length (M.last t sent))
  output σ a sent := (M.last t sent σ).2 - (G t).aliceXor (A.read t a).1 (M.last t sent σ).1

namespace Transfer

section
variable (t : ℕ) (μ : F2 → F2) (σ : F2)

/-- The messages that make up an exchange. -/
def spell (τ : (G t).Exchange (m t)) : Fin (transfer B A M t).messages → Str (M.length t) :=
  fun n => M.write t ((G t).exchangeUpTo n.val τ)

/-- The coins of the two parties, from the coins of the real batch and the simulated batch. -/
def coins (z : (Fin (m t) → (G t).BobCoins × Block (p t)) × (Fin (m t) → (G t).Execution)) :
    Str (B.length t) × Str (A.length t) :=
  (B.write t fun β j => (arrange σ ((G t).executeAll z.1) z.2 β j).1, A.write t (fun j => (z.1 j).2, fun j => (z.2 j).2))

theorem law_coins : law (coins B A t σ) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun z => (fun j => (B.read t z.1 σ j, (A.read t z.2).1 j), fun j => (B.read t z.1 (σ + 1) j, (A.read t z.2).2 j)),
      fun z => by simp [coins, arrange, executeAll, execute], fun z => ?_⟩)
  refine Prod.ext ((congrArg _ (funext₂ fun β j => ?_)).trans (B.write_read t z.1)) (A.write_read t z.2)
  unfold arrange
  split_ifs with same
  exacts [same ▸ rfl, congrArg (B.read t z.1 · j) (F2.add_one_eq_of_ne same)]

/-- With these coins, the parties do run one real and one simulated batch. -/
theorem messages_eq (z : (Fin (m t) → (G t).BobCoins × Block (p t)) × (Fin (m t) → (G t).Execution)) :
    let P := (transfer B A M t).run μ σ
    let τ := (G t).exchange μ (arrange σ ((G t).executeAll z.1) z.2)
    P.view (coins B A t σ z).1 (coins B A t σ z).2 = spell B A M t τ ∧
      M.last t (P.transcript (coins B A t σ z).1 (coins B A t σ z).2) = (G t).exchangeUpTo (2 * (p t).L) τ :=
  let x := arrange σ ((G t).executeAll z.1) z.2
  M.view_eq _ ((G t).exchangeUpTo · ((G t).exchange μ x)) (f := (G t).senderSays μ fun β j => (x β j).1)
    (g := (G t).receiverSays σ (fun j => (z.1 j).2) fun j => (z.2 j).2)
    (by simp [run, transfer, coins, x]) (by simp [run, transfer, coins])
    ((G t).senderSays_zero μ x) ((G t).receiverSays_upTo μ σ z.1 z.2) ((G t).senderSays_upTo μ x) rfl

theorem error_le : ((transfer B A M t).run μ σ).error ≤ m t * (G t).error := by
  refine le_trans ?_ ((G t).pr_xors_differ (m t))
  refine (pr_unif_prod fun z =>
    μ σ ≠ (transfer B A M t).output σ z.2 (((transfer B A M t).run μ σ).transcript z.1 z.2)).ge.trans ?_
  rw [← law_coins B A t σ, pr_law, ← pr_unif_fst (Ξ := Fin (m t) → (G t).Execution) (Ω := Fin (m t) → _)]
  refine Law.pr_mono _ fun z wrong same => wrong ?_
  change _ = (M.last t _ σ).2 - (G t).aliceXor _ (M.last t _ σ).1
  rw [(messages_eq B A M t μ σ z).2]
  simp [exchangeUpTo, exchange, arrange, upTo_last, coins, same]

/-! ## The sender's view -/

/-- The sender's view, from his view of the two batches. -/
def senderSees (x : F2 → Fin (m t) → (G t).Execution) :=
  (B.write t fun β j => (x β j).1, spell B A M t ((G t).exchange μ x))

/-- His view, when batch `σ` is `x` and the other is simulated. -/
def senderGiven (x : Fin (m t) → (G t).Execution) := law fun y => senderSees B A M t μ (arrange σ x y)

theorem senderView_eq : (transfer B A M t).senderView μ σ = (law (G t).executeAll).bind (senderGiven B A M t μ σ) := by
  rw [senderView, ← law_coins B A t σ, law_map, law_prod, law_bind]
  exact Law.bind_congr _ fun u => law_congr fun y => Prod.ext rfl (messages_eq B A M t μ σ (u, y)).1

/-- With two simulated batches, his view does not depend on `σ`. -/
theorem law_senderSees : law (senderSees B A M t μ) = (unif _).bind (senderGiven B A M t μ σ) := by
  rw [← law_comp (law_bijective (arrange_bijective σ)), law_prod]
  rfl

theorem close_senderView :
    Close (m t * statDist (G t).access (unif _)) ((transfer B A M t).senderView μ σ) (law (senderSees B A M t μ)) := by
  rw [senderView_eq, law_senderSees B A M t μ σ, unif_fun, law_executeAll]
  exact (((G t).close_execute.iid (Fin (m t))).bind_left _).mono (by rw [Fintype.card_fin])

/-! ## The receiver's view -/

/-- Her view when she learns `bit`, given the addresses, the transcript and the masked bit of the simulated batch. -/
def receiverGiven (bit : F2) (z : ((Fin (m t) → Addresses (p t)) × (Fin (m t) → (G t).Transcript)) × F2) :=
  law fun u : Fin (m t) → (G t).BobCoins × Block (p t) => (A.write t (fun j => (u j).2, z.1.1), spell B A M t
    (arrange σ ((G t).transcripts ((G t).executeAll u), (G t).bobXor ((G t).executeAll u) + bit) (z.1.2, z.2)))

theorem receiverView_eq : (transfer B A M t).receiverView μ σ = (unif (Fin (m t) → (G t).Execution)).bind fun y =>
    receiverGiven B A M t σ (μ σ) ((fun j => (y j).2, (G t).transcripts y), (G t).bobXor y + μ (σ + 1)) := by
  rw [receiverView, ← law_coins B A t σ, law_map, law_prod']
  refine Law.bind_congr _ fun y => law_congr fun u => Prod.ext rfl ((messages_eq B A M t μ σ (u, y)).1.trans ?_)
  rw [← comp_arrange fun β x => ((G t).transcripts x, (G t).bobXor x + μ β)]
  rfl

end

/-! ## Running times -/

section
variable {s : Setting} {π : Power} (hG : PGenerator enc G π) (hm : PTime enc m)
include hG

theorem ptime_messages : PTime enc fun t => (transfer B A M t).messages := by simp only [transfer]; ptime

include hm

theorem ptime_spell : PTime (ext enc fun t => (G t).Exchange (m t)) fun x => spell B A M x.1 x.2 := by
  have := ptime_messages B A M hG
  unfold spell
  ptime

theorem time_senderSees : Time (ext enc fun t => (F2 → F2) × (F2 → Fin (m t) → (G t).Execution))
    (fun x => senderSees B A M x.1 x.2.1 x.2.2) π := by
  have := ptime_spell B A M hG hm
  unfold senderSees
  relative

theorem sample_receiverGiven :
    Sample (ext enc fun t => (F2 × F2) × ((Fin (m t) → Addresses (p t)) × (Fin (m t) → (G t).Transcript)) × F2)
      (fun x => receiverGiven B A M x.1 x.2.1.1 x.2.1.2 x.2.2) π := by
  have := ptime_spell B A M hG hm
  unfold receiverGiven
  relative

omit hG in
theorem isEfficient (hG : PGenerator enc G s.honest) (μ : F2 → F2) (σ : F2) :
    IsEfficientProtocol s fun t => (transfer B A M t).run μ σ := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, PTime.polyTime (by simp only [run, transfer]; ptime), ?_, ?_, ?_, ?_⟩ <;>
    simp only [Setting.deterministic_iff, run, transfer, Function.uncurry] <;> relative

end

/-! ## Security -/

section
variable {π : Power} (hG : PGenerator enc G π) (batch : SecureBatch π G m) (μ : F2 → F2) (σ : F2)
include hG batch

/-- In the sender's view, the real batch can be replaced by a simulated one. -/
theorem sender_learns_nothing :
    LooksLike π (fun t => (transfer B A M t).senderView μ σ) fun t => law (senderSees B A M t μ) :=
  have hm := batch.size
  have := time_senderSees B A M hG hm
  (batch.alike.bind (senderGiven B A M · μ σ) (by unfold senderGiven; relative)).congr
    (senderView_eq B A M · μ σ) (law_senderSees B A M · μ σ)

/-- The receiver's simulator puts a uniform bit in place of the masked bit of the simulated batch. -/
def simulateReceiver (t : ℕ) (σ bit : F2) :=
  ((law fun y : Fin (m t) → (G t).Execution => (fun j => (y j).2, (G t).transcripts y)).prod (unif F2)).bind
    (receiverGiven B A M t σ bit)

theorem receiver_learns_one_bit :
    LooksLike π (fun t => (transfer B A M t).receiverView μ σ) fun t => simulateReceiver B A M t σ (μ σ) :=
  have := sample_receiverGiven B A M hG batch.size
  ((batch.simulated.pad (μ (σ + 1))).bind (receiverGiven B A M · σ (μ σ))).congr (receiverView_eq B A M · μ σ) fun _ => rfl

end

theorem isTransfer {s : Setting} (efficient : IsEfficient s G) (correct : IsCorrect G) (batch : SecureBatch s.hostile G m) :
    IsTransfer s (transfer B A M) :=
  have hm := batch.size
  have hG := isEfficient_iff.1 efficient
  have := ptime_messages B A M hG
  { efficient := isEfficient B A M hm hG
    correct μ σ := negligible_of_le_mul m correct (fun _ => protocol_error_nonneg _) fun t => error_le B A M t μ σ
    sender := ⟨fun t μ => law (senderSees B A M t μ), Sample.randomized (by relative [time_senderSees B A M hG hm]),
      fun μ σ => (sender_learns_nothing B A M efficient.hostile batch μ σ).indistinguishable⟩
    receiver := ⟨fun t x => simulateReceiver B A M t x.1 x.2,
      Sample.randomized (by unfold simulateReceiver; relative [sample_receiverGiven B A M hG hm]),
      fun μ σ => (receiver_learns_one_bit B A M efficient.hostile batch μ σ).indistinguishable⟩ }

theorem choice_is_hidden (uniform : HasUniformAccess G) (hm : PTime enc m) (μ : F2 → F2) :
    Negligible fun t => statDist ((transfer B A M t).senderView μ 0) ((transfer B A M t).senderView μ 1) :=
  negligible_of_le_mul (fun t => m t + m t) uniform (fun _ => statDist_nonneg ..) fun t =>
    ((close_senderView B A M t μ 0).trans (close_senderView B A M t μ 1).symm).statDist_le.trans_eq (by push_cast; ring)

end Transfer
end WhiteBox

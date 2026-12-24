import EkexMemory.Definitions.Parameters
import EkexMemory.Definitions.Values

/-! # Letting Bob guess again -/

noncomputable section
namespace EkexMemory
open EKEX Matrix

/-- **More than 73% of the runs are kept, and fewer than one kept bit in a thousand is wrong.** -/
def KeptRunsAgree : Prop :=
  ∀ i, 0.73 < eKEX402.protocol.batch.pr (·.kept i) ∧
    (eKEX402.protocol.batch.pr fun B => B.kept i ∧ B.alice i ≠ B.bob i) < eKEX402.protocol.batch.pr (·.kept i) / 1000

/-- **The dialogues hide the bit.** Here we leave out the codes, and let Alice decode correctly, in a run of any number of rounds. -/
def DialoguesWork : Prop := ∀ M : ℕ,
  let run := valuesOfRun (ZMod 53) strategy M
  -- Whichever bit Alice has, Bob keeps the run with that bit more than 73% of the time,
  (∀ a, 0.73 < (run a).pr (·.2 = some a)) ∧
  -- fewer than one kept bit in a thousand is wrong,
  (∀ a, (run a).pr (·.2 = some (!a)) < (run a).pr (·.2 ≠ none) / 1000) ∧
  -- and whatever is overheard, the parties are as likely to have agreed on 0 as on 1.
  ∀ overheard, (run false).mass (overheard, some false) = (run true).mass (overheard, some true)

/-- **The codes hold the values of `valuesOfRun`.** Each commitment and each answer has an opening with signs on its masked coordinates, at
which the forms take the values xₜ and yₜ, and both of Alice's cosets have a short member with the values x₀. The exceptions are a blank
first commitment and the answer to it. -/
def CommitmentsHoldValues : Prop :=
  ∀ (alice : Fin eKEX402.runs → AliceSecrets eKEX402.last) (bob : Fin eKEX402.runs → BobSecrets eKEX402.last) (decoded : Fin 4 → 𝔽),
    let M := eKEX402.last + 1
    let rounds := eKEX402.schedule.rounds eKEX402.degree (fun i => (alice i).script) fun i => (bob i).script
    let x (i k) := (form M k).value (alice i).bit ((alice i).knows decoded k).drew ((bob i).knows k)
    let y (i k t) := ((bob i).knows k).answer t (x i k t)
    -- In round `r`, form `k` is at the time `T - r`.
    let Holds (v : Fin 8 → 𝔽) (r : ℕ) (value : Fin 8 → ℕ → 𝔽) := ∀ k, r < (form M k).T → (forms 8 *ᵥ v) k = value k ((form M k).T - r)
    (∀ r < M, ∀ s ∈ (rounds r).support, ∀ i, ¬(r = 0 ∧ (alice i).script.relays 0) →
      (∃ v w, opening v w ∈ (s i).offer.2.coset ∧ Holds v r (x i)) ∧
      (r + 1 < M → ∀ m ∈ (eKEX402.schedule.reply r (bob i).script (s i).offer.2).support,
        ∃ z ∈ m.commitment.coset, Holds (fun l => z (.inr (.inl l))) r (y i) ∧
          ∀ j : Fin _, eKEX402.schedule.joined r ≤ j → ∃ b, z (.inr (.inr j)) = sign b)) ∧
    ∀ s ∈ (rounds eKEX402.last).support, ∀ i, ∀ answer ∈ (lastAnswer (bob i) (s i).offer.2).support,
      (∃ v w, opening v w ∈ answer.coset ∧ Holds v eKEX402.last (y i)) ∧
      ∀ c ∈ (aliceCosets (alice i) answer).support, ∀ j, ∃ v u w,
        c.1.member j = representative c.1.code (opening (threeBlocks j v 0 u) w) ∧ forms 4 *ᵥ v = block j fun k => x i k 0

end EkexMemory

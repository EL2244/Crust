import PerfectCorrectness.KeyAgreement.Faulty
import PerfectCorrectness.KeyAgreement.LastMessage
import PerfectCorrectness.KeyAgreement.LongKeys
import PerfectCorrectness.OneKey

/-!
# Key agreement that never fails (Proposition 8.6)

The parties run many copies of the faulty protocol side by side. Each party draws the coins of all its copies from one key,
so that the copies look independent, and yet fewer than half of them can fail. The last speaker sends a fresh bit under
every copy's key, within its last message, and the listener takes the majority.

The paper first turns each copy into an interactive encryption protocol and then ties the copies together. We tie them first,
which gives the same protocol and needs no further definition.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared Finset

variable {L : Level} [L.IsStandard] {μ : ℕ → ℕ}

namespace KeyAgreement

/-- If two experiments look alike and the key is hidden in one, then it is hidden in the other. -/
theorem pseudorandomGiven_of_indistinguishable {V K : ℕ → Type} [∀ n, Bits (V n)] [∀ n, Bits (K n)] [∀ n, Finite (K n)]
    [∀ n, Nonempty (K n)] {ν ν' : ∀ n, Law (V n × K n)} (alike : Indistinguishable ν ν')
    (hidden : Polynomially fun n => PseudorandomGiven (ν' n)) : Polynomially fun n => PseudorandomGiven (ν n) :=
  (alike.trans hidden).trans ((alike.symm.map (.of_isProj fun _ => IsProj.id.fst)).prod (.refl _))

variable {a b m κ : ℕ → ℕ} (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2)

/-- The keys differ when Alice has the coins `r` and Bob has the coins `r'`. The protocol has no input. -/
def Disagree (n : ℕ) (_ : Unit) (r : Str (a n)) (r' : Str (b n)) : Prop := speakerKey (P n) r r' ≠ listenerKey (P n) r r'

variable {P}

/-- Disagreement is rare and easy to recognize, so there are coins with which most copies agree. -/
theorem IsFaulty.exists_safeCoins (h : IsFaulty L P) :
    ∀ᶠ c in atTop, ∀ p : Parameters L c, Nonempty (SafeCoins p.keyLength (Disagree P)) :=
  PerfectCorrectness.exists_safeCoins h.oneWayFunctionExists (Disagree P) h.efficient.secretA.length
    h.efficient.secretB.length (by ptime)
    (test := by unfold Disagree; ptime [h.efficient_speakerKey.call₂, h.efficient_listenerKey.call₂])
    (rare := h.error.mono fun n error _ => by
      rw [error_eq_runs, runs, h.secretA, h.secretB] at error
      rwa [pr_unif_prod])

variable (C : SafeCoins κ (Disagree P))

/-- Copies of the protocol at the security parameter `κ n`, in which each party takes all its coins from one key. -/
abbrev tied (n : ℕ) : Protocol (Str (κ n)) (Str (κ n)) (Fin (C.copies n) → Str (m (κ n))) (Str (C.copies n)) :=
  seeded (parallel (P (κ n)) (Fin (C.copies n))) (C.sender.coins n) (C.receiver.coins n)

/-- **Running time.** -/
theorem isEfficient_tied (h : Protocol.IsEfficient P) (hκ : PTime enc κ) : Protocol.IsEfficient (tied C) :=
  isEfficient_seeded (isEfficient_parallel (isEfficient_comp h hκ) C.ptime_copies) hκ hκ C.sender.efficient
    C.receiver.efficient

/-- **Correctness.** No two keys make half of the copies disagree, so the majority is always right. -/
theorem error_vote_tied (n : ℕ) (pos : 0 < (P (κ n)).messages) : (vote (tied C n)).error ≤ 0 := by
  refine (error_vote (tied C n) pos).trans_eq ?_
  rw [runs_seeded, ← law_pair, Law.pr_map, pr_law]
  refine Law.pr_eq_zero _ fun ⟨k, k'⟩ => not_le.2 ?_
  simp only [speakerKey_copies, listenerKey_copies, Fintype.card_fin]
  convert! C.minority n () k k'

/-- **Security.** The tied copies look like independent ones, whose keys are hidden. -/
theorem keyHidden_tied (h : IsFaulty L P) (hκ : PTime enc κ) (hidden : Polynomially fun n => KeyHidden (P (κ n))) :
    Polynomially fun n => KeyHidden (tied C n) := by
  let session (n : ℕ) (r : (Fin (C.copies n) → Str (a (κ n))) × (Fin (C.copies n) → Str (b (κ n)))) :=
    (fun j i => (P (κ n)).view (r.1 i) (r.2 i) j, fun i => speakerKey (P (κ n)) (r.1 i) (r.2 i))
  have replay : PolySize session := by
    have := C.ptime_copies
    have := h.efficient.secretA.length.pull κ hκ
    have := h.efficient.secretB.length.pull κ hκ
    have := h.efficient.messages.ptime.pull κ hκ
    have := h.efficient.ptime_messageLength.pull κ hκ
    exact Efficient.polySize (by simp only [session]; efficient [h.efficient_view.call₂, h.efficient_speakerKey.call₂])
  have real (n) : lastSession (tied C n) = ((law (C.sender.coins n)).prod (law (C.receiver.coins n))).map (session n) := by
    simp only [lastSession_eq_runs, runs_seeded, view_copies, speakerKey_copies]
    rfl
  have ideal (n) : lastSession (parallel (P (κ n)) (Fin (C.copies n))) = ((unif _).prod (unif _)).map (session n) := by
    simp only [lastSession_eq_runs, runs, view_copies, speakerKey_copies]
    rw [h.secretA, h.secretB, ← unif_fun, ← unif_fun]
    rfl
  refine pseudorandomGiven_of_indistinguishable ?_ (keyHidden_parallel hidden C.ptime_copies)
  simpa only [real, ideal] using (C.sender.pseudorandom.prod C.receiver.pseudorandom).map replay

end KeyAgreement

open KeyAgreement

/-- Key agreement gives a one-way function, even if it fails a quarter of the time. -/
theorem FaultyKeyAgreementIn.oneWayFunctionExists (h : FaultyKeyAgreementIn μ L) : OneWayFunctionExists L :=
  let ⟨_, _, _, _, faulty, _⟩ := exists_isFaulty h
  faulty.oneWayFunctionExists

/-- **Given hard functions, key agreement can be made perfectly correct without adding a message.** -/
theorem FaultyKeyAgreementIn.perfect (h : FaultyKeyAgreementIn μ L) (hμ : Monotone μ)
    (hard : ∀ b, Nonempty (Parameters L b)) : PerfectKeyAgreementIn μ := by
  obtain ⟨_, _, m, P, faulty, few⟩ := exists_isFaulty h
  obtain ⟨n₀, large⟩ := eventually_atTop.1 (faulty.messages_pos.and few)
  obtain ⟨b, safe, hb⟩ := (faulty.exists_safeCoins.and (eventually_ge_atTop n₀)).exists
  obtain ⟨p⟩ := hard b
  obtain ⟨C⟩ := safe p
  choose pos few using fun n => large _ (hb.trans (p.le_keyLength n))
  have hN := C.ptime_copies
  have hm := faulty.efficient.ptime_messageLength.pull _ p.ptime_keyLength
  exact perfect_of_one_bit (P := fun n => vote (tied C n)) (hM := by ptime)
    (efficient := isEfficient_vote (isEfficient_tied C faulty.efficient p.ptime_keyLength) hN)
    (few := p.keyLength_le.mono fun n le => (few n).trans (hμ le))
    (correct := .of_forall fun n => error_vote_tied C n (pos n))
    (hidden := keyHidden_vote (keyHidden_tied C faulty p.ptime_keyLength (p.secure faulty.hidden (by monotonic)))
      (.of_forall pos))

end PerfectCorrectness

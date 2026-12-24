import RandomizedEncodings.Garbling.Circuits

/-! # A decomposable encoding is a round of oblivious transfers

There is one transfer for each bit of the encoding. That bit depends on at most one of the receiver's bits, so the
sender offers its value with all of the receiver's bits set to 0, and with all of them set to 1. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

theorem RandomizedEncoding.exists_transferProtocol {ℓ k M : ℕ} {f : Str ℓ → Str k} (E : RandomizedEncoding ℓ k)
    (perfect : E.IsPerfect f) (decomposable : E.IsDecomposable) (hM : 2 ≤ M) (encoder : HasSize E.encoder M)
    (decoder : HasSize E.decoder M) (simulator : HasSize E.simulator M) (owner : Fin ℓ → Role) :
    ∃ P : TransferProtocol ℓ k, P.SecurelyComputes owner f (M ^ 3) := by
  have reads (j) : ∃ w : Fin ℓ ⊕ Bool, ∀ z z' : Str ℓ, (∀ i, w = .inl i → z i = z' i) →
      ∀ r, E.encode z r j = E.encode z' r j := by
    obtain ⟨S, hS, h⟩ := decomposable j
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨.inr false, fun z z' _ => congrFun (h (by simp))⟩
    · exact ⟨.inl i, fun z z' e => congrFun (h fun i' hi' => e i' (congrArg _ (Finset.card_le_one.1 hS i hi i' hi')))⟩
  choose w hw using reads
  let fill (b : Bool) : Fin ℓ ⊕ Fin E.coins → (Fin ℓ ⊕ Fin E.coins) ⊕ Bool :=
    Sum.elim (fun i => if owner i = .sender then .inl (.inl i) else .inr b) fun c => .inl (.inr c)
  let P : TransferProtocol ℓ k :=
    { coins := E.coins
      transfers := E.length
      offer x j := E.encoder (fun i => (fill j.2 i).elim x id) j.1
      choose z j := (w j).elim z id
      output := E.decoder }
  have received (z) : P.received owner z = E.encode z := by
    funext r j
    refine Eq.trans ?_ (hw j (fun i => if owner i = .sender then z i else (w j).elim (inputsOf owner {.receiver} z) id)
      z (fun i hi => ?_) r)
    · refine congrArg (E.encoder · j) (funext ?_)
      rintro (i | c)
      · by_cases h : owner i = .sender <;> simp [fill, P, h, inputsOf]
      · rfl
    · cases h : owner i <;> simp [hi, h, inputsOf]
  have length : E.length ≤ M := by simpa using encoder.2.1
  have inputs : ℓ + E.coins ≤ M := by simpa using encoder.1
  have room : 2 * M ≤ M ^ 3 := (Nat.mul_le_mul_right M (hM.trans (Nat.le_self_pow two_ne_zero M)))
  have le : M ≤ M ^ 3 := by omega
  have offer : MapInSize .binary P.offer (Fintype.card Bool * M) :=
    (MapInSize.prod fun b => encoder.2.2.subst (fill b)).reindex fun j : Fin E.length × Bool => (j.2, j.1)
  refine ⟨P, ⟨⟨encoder.1.trans le, ?_, offer.mono room⟩,
    ⟨by simp; omega, encoder.2.1.trans le, MapInSize.wiring w⟩, decoder.relax le⟩,
    fun z r => ?_, E.simulator, simulator.relax le, fun z => ?_⟩
  · show Fintype.card (Fin E.length × Bool) ≤ _
    simp; omega
  · rw [received]; exact perfect.correct z r
  · rw [received]; exact perfect.hides z

end RandomizedEncodings

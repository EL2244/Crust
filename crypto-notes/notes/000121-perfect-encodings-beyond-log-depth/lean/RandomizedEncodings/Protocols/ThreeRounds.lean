import RandomizedEncodings.Protocols.Cost
import Shared.Algebra.Fields.Defs

/-! # Every perfect encoding of degree 3 gives a three-round protocol of polynomial cost -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset Protocols

variable {ℓ k parties M : ℕ} {E : RandomizedEncoding ℓ k} {f : Str ℓ → Str k}

/-- The protocol, written in bits, is secure, at a cost polynomial in the lengths of its coins and messages. -/
theorem Protocols.Cubic.securelyComputes {K : Type} [Field K] [Finite K] [Algebra F2 K] {coins length : ℕ}
    (S : Cubic K E parties) (tape : Code K S.Tape coins) (message : Code K (Slot E) length) (perfect : E.IsPerfect f)
    (small : 8 ≤ M ∧ ℓ ≤ M ∧ parties ≤ M ∧ coins ≤ M ∧ length ≤ M) (decoder : HasSize E.decoder M)
    (simulator : HasSize E.simulator M) (owner : Fin ℓ → Fin parties) :
    (S.protocol.inBits tape message).SecurelyComputes owner f (M ^ 21) := by
  obtain ⟨large, hℓ, hparties, hcoins, hlength⟩ := small
  -- Every string below has fewer than `B = M ^ 4` bits.
  obtain ⟨B, hB, views, room⟩ : ∃ B, 8 * (M * M) ≤ B ∧ M * (8 * (M * M)) ≤ B ∧ 8 * B ^ 5 ≤ M ^ 21 :=
    have h : M * (8 * (M * M)) ≤ M * (M * (M * M)) := by gcongr
    ⟨_, (Nat.le_mul_of_pos_left _ (by omega)).trans h, h, (Nat.mul_le_mul_right _ large).trans_eq (by ring)⟩
  have := Nat.mul_le_mul hparties hcoins
  have := Nat.mul_le_mul hparties hlength
  have := Nat.le_mul_self M
  have : B ≤ B ^ 5 := Nat.le_self_pow (by omega) B
  have : k + E.coins ≤ M := by simpa using simulator.1
  have : E.length ≤ M := by simpa using decoder.1
  have cubic {ι κ : Type} [Fintype ι] [Fintype κ] {F : (ι → Bool) → κ → Bool} (h : BitsOfDegree F 3)
      (hι : Fintype.card ι < B) (hκ : Fintype.card κ ≤ B) : MapInSize .binary F (B ^ 5) :=
    h.mapInSize hι hκ (by omega)
  let V := ViewBit ℓ coins 3 parties length
  have view : Fintype.card (ViewBit ℓ coins 3 parties length) < 8 * (M * M) := by simp; omega
  have got (round p slot) : HasCubeDegreeLE (fun v : V → Bool => inbox message v round p slot) 1 :=
    message.degree_read (fun i => Sum.inr (Sum.inr (round, p, i))) slot
  refine ⟨fun p => ⟨fun round => ⟨view.le.trans (by omega), by simp; omega, ?_⟩,
    view.le.trans (by omega), by simp; omega, ?_⟩, fun z r p => ?_, fun T minority => ?_⟩
  · exact (cubic (F := (S.protocol.inBits tape message).send round p) (fun b => message.degree_write
      (S.degree_send (ι := V) (bitsOfDegree_wiring Sum.inl) (tape.degree_read fun i => Sum.inr (Sum.inl i)) got
        round p b.1) b.2) (view.trans_le hB) (by simp; omega)).mono (by omega)
  · exact (decoder.2.2.comp (cubic ((S.degree_total got).mono (by omega)) (view.trans_le hB) (by simp; omega))).mono
      (by omega)
  · rw [FieldProtocol.view_inBits]
    show E.decoder (S.total (inbox message _)) = _
    rw [inbox_viewOf, total_eq, perfect.correct]
  -- The simulator adds up the coins, simulates the encoding, and forges the views.
  obtain ⟨honest, -, hT⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := univ) (by simp; omega)
  let I := Fin ℓ ⊕ Fin k ⊕ Fin parties × Fin coins
  let prepare (x : I → Bool) : Fin k ⊕ Fin E.coins → Bool :=
    Sum.elim (fun i => x (.inr (.inl i))) (S.jointCoins (S.sorted (tapes tape fun i => x (.inr (.inr i)))).1)
  let forge (x : I ⊕ Fin E.length → Bool) (b : T × V) : Bool :=
    let z i := x (.inl (.inl i))
    let r i := x (.inl (.inr (.inr i)))
    viewOf message (inputsOf owner {b.1.1} z) (fun i => r (b.1, i)) (S.messages owner z (S.sorted (tapes tape r))
      (S.forgedTerms owner honest z (S.sorted (tapes tape r)) fun j => x (.inr j)) b.1) b.2
  have prepare_degree : BitsOfDegree prepare 1
    | .inl i => hasCubeDegreeLE_bit (Sum.inr (Sum.inl i))
    | .inr c => S.degree_jointCoins (ι := I)
        (fun p c => tape.degree_read (fun i => Sum.inr (Sum.inr (p, i))) (.inl c)) c
  have input := bitsOfDegree_wiring (ι := I ⊕ Fin E.length) fun i => .inl (.inl i)
  have forge_degree : BitsOfDegree forge 3
    | (q, .inl i) => (input.inputsOf owner {q.1}).mono (by omega) i
    | (q, .inr (.inl i)) => (hasCubeDegreeLE_bit (Sum.inl (Sum.inr (Sum.inr (q.1, i))))).mono (by omega)
    | (q, .inr (.inr (round, p, i))) => message.degree_write (S.degree_forged input
        (fun p => tape.degree_read fun i => Sum.inl (Sum.inr (Sum.inr (p, i)))) (bitsOfDegree_wiring Sum.inr)
        owner honest q round p) i
  have outputs : Fintype.card (T × V) ≤ B :=
    (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (by simp; omega) view.le).trans views)
  refine ⟨fun x => forge (Sum.elim x (E.simulator (prepare x))), ⟨by simp; omega, outputs.trans (by omega), ?_⟩,
    fun z => Matched.law_eq ?_⟩
  · exact ((cubic forge_degree (by simp [I]; omega) outputs).comp ((MapInSize.wiring (s := 0) Sum.inl).sumElim
      (simulator.2.2.comp (cubic (prepare_degree.mono (by omega)) (by simp [I]; omega) (by simp; omega))))).mono
        (by omega)
  · refine .of_equiv (tapes tape).symm ((S.hides owner perfect minority hT z).mono
      ((tapes tape).surjective.forall₂.2 fun r r' same => funext fun ⟨q, b⟩ => ?_))
    obtain ⟨same_coins, same_messages⟩ := same q q.2
    simp only [Equiv.symm_apply_apply]
    rw [FieldProtocol.view_inBits, same_messages, ← inputsOf_inputsOf owner q.2 z,
      show (fun i => r (q, i)) = fun i => r' (q, i) from tape.write.symm.injective same_coins]
    rfl

/-- Vectors over a field of degree `κ` take `κ` bits for each entry. -/
theorem Protocols.exists_code (κ : ℕ) (hκ : κ ≠ 0) (τ : Type) [Fintype τ] :
    Nonempty (Code (GaloisField 2 κ) τ (Fintype.card τ * κ)) := by
  have dimension : Module.finrank F2 (τ → GaloisField 2 κ) = Fintype.card τ * κ := by
    simp [Module.finrank_pi_fintype, GaloisField.finrank 2 hκ]
  exact ⟨(Module.finBasisOfFinrankEq F2 _ dimension).equivFun.toAddEquiv⟩

theorem Protocols.exists_cubic (degree : E.HasDegree 3) (pos : 1 ≤ parties) :
    Nonempty (Cubic (GaloisField 2 parties) E parties) := by
  obtain ⟨sharing⟩ := exists_sharing (K := GaloisField 2 parties) pos
    (by rw [GaloisField.fintype_card 2 parties (by omega)]; exact Nat.lt_two_pow_self)
  obtain ⟨χ, hχ⟩ := (Algebra.linearMap F2 (GaloisField 2 parties)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F2 (GaloisField 2 parties)).injective)
  choose coef h using fun j => exists_monomials ((degree j).map (algebraMap F2 (GaloisField 2 parties)))
  exact ⟨sharing, χ.toAddMonoidHom, LinearMap.congr_fun hχ, ⟨0, pos⟩, coef,
    fun j x => (Cubic.algebraMap_ofBool _).symm.trans (h j x)⟩

theorem RandomizedEncoding.exists_protocol (perfect : E.IsPerfect f) (degree : E.HasDegree 3) (pos : 1 ≤ parties)
    (hparties : parties ≤ M) (hM : 2 ≤ M) (encoder : HasSize E.encoder M) (decoder : HasSize E.decoder M)
    (simulator : HasSize E.simulator M) (owner : Fin ℓ → Fin parties) :
    ∃ P : Protocol ℓ k parties 3, P.SecurelyComputes owner f ((M ^ 8) ^ 21) := by
  obtain ⟨S⟩ := exists_cubic degree pos
  obtain ⟨tape⟩ := exists_code parties (by omega) S.Tape
  obtain ⟨message⟩ := exists_code parties (by omega) (Slot E)
  have inputs : ℓ + E.coins ≤ M := by simpa using encoder.1
  have length : E.length ≤ M := by simpa using decoder.1
  have coins := S.sharing.coins_le.trans hparties
  have power (i j : ℕ) (h : i ≤ j) : M ^ i ≤ M ^ j := Nat.pow_le_pow_right (by omega) h
  have vars : Fintype.card (Var E) ≤ M ^ 2 := by simp; nlinarith
  have bits {n : ℕ} (h : n ≤ 4 * M ^ 5) : n * parties ≤ M ^ 8 :=
    calc _ ≤ 2 * 2 * M ^ 5 * M := Nat.mul_le_mul h hparties
      _ ≤ M * M * M ^ 5 * M := by gcongr
      _ = _ := by ring
  have := power 1 5 (by omega)
  have := power 2 5 (by omega)
  have := power 3 5 (by omega)
  have := power 4 5 (by omega)
  have le : M ≤ M ^ 8 := Nat.le_self_pow (by omega) M
  refine ⟨_, S.securelyComputes tape message perfect
    ⟨le_trans (by decide) (Nat.pow_le_pow_left hM 8), by omega, by omega, bits ?_, bits ?_⟩
    (decoder.relax le) (simulator.relax le) owner⟩
  all_goals simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  · calc _ ≤ M + (M ^ 2 * M + (M ^ 2 * M ^ 2 * M + M * M)) := by gcongr; omega
      _ = M ^ 1 + M ^ 3 + M ^ 5 + M ^ 2 := by ring
      _ ≤ _ := by omega
  · calc _ ≤ M ^ 2 + (M ^ 2 * M ^ 2 + M) := by gcongr
      _ = M ^ 2 + M ^ 4 + M ^ 1 := by ring
      _ ≤ _ := by omega

end RandomizedEncodings

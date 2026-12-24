import SmallMemory.Protocol

/-!
# The way in which the transcript is written does not matter

Eve may do anything with the transcript for free, and in particular she may rearrange it.
-/

noncomputable section
namespace SmallMemory
variable {X Y T T' View View' Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Eve applied to a function of her view. -/
@[reducible] def Eavesdropper.reading (E : Eavesdropper X Y View Out) (read : View' → View) : Eavesdropper X Y View' Out :=
  { E with channel := fun view => E.channel (read view), isChannel := fun view => E.isChannel (read view) }

theorem Eavesdropper.prob_reading (E : Eavesdropper X Y View Out) (read : View' → View) (H : X → Y) (view : View') (out : Out) :
    (E.reading read).prob H view out = E.prob H (read view) out := by
  have same (c : E.Coins) (q : ℕ) : (E.reading read).state H view c q = E.state H (read view) c q := by
    induction q with
    | zero => rfl
    | succ q ih => simp only [state, ih]
  simp only [prob, same]

/-- The protocol `K`, with its transcript written out by `write`. -/
def KeyAgreement.written (K : KeyAgreement X Y T) (write : T → T') : KeyAgreement X Y T' := fun H =>
  (K H).map fun o => ⟨write o.transcript, o.aliceKey, o.bobKey⟩

theorem Secure.written {K : KeyAgreement X Y T} {q S δ : ℝ} (h : Secure K q S δ) (write : T → T') :
    Secure (K.written write) q S δ := fun E queries memory => by
  simpa only [Eavesdropper.advantage, Eavesdropper.prob_reading, KeyAgreement.written, Law.ex_map]
    using h (E.reading fun view => (write view.1, view.2)) queries memory

theorem secure_written_iff {K : KeyAgreement X Y T} {q S δ : ℝ} {write : T → T'} (injective : Function.Injective write) :
    Secure (K.written write) q S δ ↔ Secure K q S δ := by
  have : Nonempty T := (K 0).nonempty.map (·.transcript)
  obtain ⟨read, inverse⟩ := injective.hasLeftInverse
  have back : (K.written write).written read = K := funext fun H => by simp [KeyAgreement.written, inverse _]
  exact ⟨fun h => back ▸ h.written read, (·.written write)⟩

theorem sameSecurity : SameSecurity := by
  rintro n h P ⟨write, injective, run⟩
  rw [show P.run = (construction n h).written write from funext run]
  refine ⟨fun H o ho => ?_, fun _ _ _ => secure_written_iff injective⟩
  obtain ⟨o, possible, rfl⟩ := Law.mem_support_map.1 ho
  exact agreement n h H o possible

/-! ## The attacks work on the words on the wire -/

variable {P : StreamingProtocol X Y} {K : KeyAgreement X Y T}

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem StreamingProtocol.CarriesOut.exists_read (h : P.CarriesOut K) :
    ∃ read : _ → T, ∀ H, ∀ o ∈ (P.run H).support, ⟨read o.transcript, o.aliceKey, o.bobKey⟩ ∈ (K H).support := by
  obtain ⟨write, injective, run⟩ := h
  have : Nonempty T := (K 0).nonempty.map (·.transcript)
  obtain ⟨read, inverse⟩ := injective.hasLeftInverse
  refine ⟨read, fun H o ho => ?_⟩
  obtain ⟨o, possible, rfl⟩ := Law.mem_support_map.1 (run H ▸ ho)
  rwa [inverse _]

/-- A quantum attack on the construction finds the key of any parties who carry it out, at the same cost. -/
theorem StreamingProtocol.CarriesOut.quantum_attack (h : P.CarriesOut K) (E : Eavesdropper X Y T Y) {p : ℝ}
    (finds : ∀ H, ∀ o ∈ (K H).support, p ≤ E.prob H o.transcript o.aliceKey) :
    ∃ E' : Eavesdropper X Y _ Y, E'.queries = E.queries ∧ E'.memory = E.memory ∧
      ∀ H, ∀ o ∈ (P.run H).support, p ≤ E'.prob H o.transcript o.aliceKey := by
  obtain ⟨read, possible⟩ := h.exists_read
  refine ⟨E.reading read, rfl, rfl, fun H o ho => ?_⟩
  rw [E.prob_reading]
  simpa only using finds H ⟨read o.transcript, o.aliceKey, o.bobKey⟩ (possible H o ho)

omit [DecidableEq X] [DecidableEq Y] in
/-- So does a classical one. -/
theorem StreamingProtocol.CarriesOut.classical_attack (h : P.CarriesOut K) (E : ClassicalEavesdropper X Y T Y)
    (finds : ∀ H, ∀ o ∈ (K H).support, E.run H o.transcript = o.aliceKey) :
    ∃ E' : ClassicalEavesdropper X Y _ Y, E'.queries = E.queries ∧ E'.memory = E.memory ∧
      ∀ H, ∀ o ∈ (P.run H).support, E'.run H o.transcript = o.aliceKey := by
  obtain ⟨read, possible⟩ := h.exists_read
  let E' : ClassicalEavesdropper X Y _ Y := { E with ask := fun said => E.ask (read said), update := fun said => E.update (read said) }
  have same (H : X → Y) (said) (q : ℕ) : E'.state H said q = E.state H (read said) q := by
    induction q with
    | zero => rfl
    | succ q ih => rw [ClassicalEavesdropper.state, ih]; rfl
  exact ⟨E', rfl, rfl, fun H o ho => (congrArg E.output (same ..)).trans (finds H _ (possible H o ho))⟩

end SmallMemory

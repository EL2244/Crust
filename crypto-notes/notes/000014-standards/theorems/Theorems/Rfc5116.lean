import Mathlib.Data.Set.Card
import Mathlib.Order.Monotone.Basic
import Standards.Rfc5116.Lemmas

/-! What RFC 5116 asserts of nonces. -/
namespace Standards.Rfc5116
variable {F C : ℕ}

/-- Nonces that are permitted here, and not empty, are non-repeating in the sense of SP 800-38C. -/
theorem PermittedNonces.nonRepeating (inputs : List (Bytes × Bytes × Bytes)) (h : PermittedNonces (inputs.map (·.1)))
    (pos : ∀ x ∈ inputs, x.1 ≠ []) : Sp80038c.NonRepeating
      (inputs.map fun (N, P, A) => (bitsOfBytesMsb N, bitsOfBytesMsb P, bitsOfBytesMsb A)) := by
  simp only [Sp80038c.NonRepeating, List.forall_mem_map]
  intro x hx y hy ne e
  rcases (PermittedNonces_iff _).1 h with ⟨distinct, -⟩ | empty
  · exact ne (by rw [List.inj_on_of_nodup_map distinct hx hy (bitsOfBytesMsb_inj e)])
  · exact pos x hx (empty _ (List.mem_map_of_mem hx))

/-- That document also admits a second invocation on the same inputs. -/
theorem repeated (x : Bits × Bits × Bits) (N : Bytes) (h : N ≠ []) :
    Sp80038c.NonRepeating [x, x] ∧ ¬PermittedNonces [N, N] := by
  simp [Sp80038c.NonRepeating, PermittedNonces, h]

/-- Devices with distinct Fixed fields and increasing counters never repeat a nonce. -/
theorem nonces_distinct {Device : Type} (Fixed : Device → Vector Byte F) (hF : Function.Injective Fixed)
    {n : Device → ℕ} (Counter : ∀ d, Fin (n d) → BitVec (8 * C)) (hC : ∀ d, StrictMono fun i => (Counter d i).toNat) :
    Function.Injective fun x : (d : Device) × Fin (n d) => nonce (Fixed x.1) (Counter x.1 x.2) := by
  rintro ⟨d, i⟩ ⟨e, j⟩ h
  obtain ⟨fixed, counter⟩ := nonce_inj h
  obtain rfl := hF fixed
  exact congrArg _ ((hC d).injective (congrArg BitVec.toNat counter))

/-- All Fixed fields, each with a counter that starts from zero and is incremented by one. -/
theorem nonces_distinct_example : Function.Injective fun x : (_ : Vector Byte F) × Fin (2 ^ (8 * C)) =>
    nonce x.1 (C := C) (.ofNatLT x.2 x.2.isLt) :=
  nonces_distinct id Function.injective_id (fun _ i => .ofNatLT i i.isLt) fun _ _ _ h => h

/-- One Fixed field gives `2^(8C)` nonces. -/
theorem card_nonces (Fixed : Vector Byte F) : (Set.range (nonce (C := C) Fixed)).ncard = 2 ^ (8 * C) := by
  rw [Set.ncard_range_of_injective fun _ _ h => (nonce_inj h).2]
  exact (Nat.card_congr ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩).trans (by simp)

/-- At most `2^(8F)` devices have distinct Fixed fields. -/
theorem card_devices {Device : Type} (Fixed : Device → Vector Byte F) (hF : Function.Injective Fixed) :
    Nat.card Device ≤ 2 ^ (8 * F) := by
  have byte : Byte ≃ Fin (2 ^ 8) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  have : Function.Injective fun d (i : Fin F) => byte (Fixed d)[i] := fun d e h =>
    hF (Vector.ext fun i hi => byte.injective (congrFun h ⟨i, hi⟩))
  simpa [pow_mul] using Nat.card_le_card_of_injective _ this

end Standards.Rfc5116

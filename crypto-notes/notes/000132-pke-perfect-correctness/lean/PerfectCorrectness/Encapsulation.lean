import PerfectCorrectness.Encryption
import Shared.Cryptography.PublicKey.Notions

/-!
# Key encapsulation that never fails

The faulty key is used as a one-time pad, the errors of the resulting encryption scheme are removed, and the new scheme
encrypts a uniform key (Remark 7.5(b) and (c)).
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

variable {L : Level} [L.IsStandard]

/-- Use the key as a one-time pad. -/
theorem FaultyKEMExists.faultyEncryptionExists (h : FaultyKEMExists L) : FaultyEncryptionExists L := by
  obtain ⟨p, s, c, k, E, efficient, rare, secure⟩ := h
  obtain ⟨hp, hs, hc, hk⟩ := ptime_lengths_of_kem efficient
  replace hk : PTime enc k := hk.pred
  obtain ⟨_, _, _, E', hE', correct, hides, -⟩ := exists_encryption_on_strings (isEfficient_toEncryption efficient)
  refine ⟨_, _, k, _, E', hk.polyTime, hE', rare.mono fun n rare => correct n _ ((E n).correct_toEncryption.mono rare), ?_⟩
  refine Level.of_reduces secure (.linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) ?_)
  exact .of_forall fun n S ε _ h => (hides n _ _ h.toEncryption).mono (by omega) (by push_cast; linarith)

/-- Encrypt a uniform key. -/
theorem PerfectEncryptionExists.perfectKEMExists (h : PerfectEncryptionExists) : PerfectKEMExists := by
  intro k hk
  obtain ⟨p, s, c, E, hE, perfect, secure⟩ := h k hk
  exact ⟨p, s, c, fun n => (E n).toKEM, isEfficient_toKEM hE hk.ptime, fun n => error_toKEM_eq_zero (perfect n),
    secure.imp (.of_forall fun n S ε h => h.hides.toKEM)⟩

theorem FaultyKEMExists.oneWayFunctionExists (h : FaultyKEMExists L) : OneWayFunctionExists L :=
  h.faultyEncryptionExists.oneWayFunctionExists

/-- **A hard function removes the errors of a key encapsulation mechanism.** -/
theorem FaultyKEMExists.perfect (h : FaultyKEMExists L) (hard : ∀ b, Nonempty (Parameters L b)) : PerfectKEMExists :=
  (h.faultyEncryptionExists.perfect hard).perfectKEMExists

end PerfectCorrectness

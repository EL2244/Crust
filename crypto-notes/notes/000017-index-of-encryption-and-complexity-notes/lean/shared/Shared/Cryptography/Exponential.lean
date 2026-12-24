import Shared.Cryptography.Levels
import Shared.Cryptography.Monotonic

/-! # Security at the size `2 ^ n` implies security at the standard levels -/

namespace Cryptography

variable {L : Level} [L.IsStandard]

theorem EncryptionExists.of_exponential (h : EncryptionExists (AtSize (2 ^ ·))) : EncryptionExists L :=
  let ⟨p, s, c, E, efficient, secure⟩ := h
  ⟨p, s, c, E, efficient, Level.of_exponential secure fun _ _ _ _ _ h hS hε => ⟨h.1.mono hε, h.2.mono hS hε⟩⟩

theorem CCAEncryptionExists.of_exponential (h : CCAEncryptionExists (AtSize (2 ^ ·))) : CCAEncryptionExists L :=
  let ⟨p, s, c, E, efficient, secure⟩ := h
  ⟨p, s, c, E, efficient, Level.of_exponential secure fun _ _ _ _ _ h hS hε => ⟨h.1.mono hε, h.2.mono hS hε⟩⟩

theorem ObfuscationExists.of_exponential (h : ObfuscationExists (AtSize (2 ^ ·))) : ObfuscationExists L :=
  let ⟨p, O, efficient, secure⟩ := h
  ⟨p, O, efficient, Level.of_exponential secure fun _ _ _ _ _ h hS hε => ⟨h.1.mono hε, h.2.mono hS hε⟩⟩

end Cryptography

import EitherKEM.Specified.Decoder
import EitherKEM.Specified.Gates
import EitherKEM.Specified.Hashes
import ShannonKEM.DecryptionFailures.Certificates.Level1.Ranges
import ShannonKEM.DecryptionFailures.Certificates.Level3.Ranges
import ShannonKEM.DecryptionFailures.Certificates.Level5.Ranges
import ShannonKEM.MainTheorems.Hashes
/-!
# The specified scheme is an implementation

Its decoder and its five hashes are circuits within the limits. ShannonKEM has shown this for its own two hashes. It has
also shown that the decoder returns every decodable message, and that its symbols form fields.
-/
noncomputable section
namespace EitherKEM
open Sum ShannonKEM.KEM
open ShannonKEM (Bits)

namespace Specified

/-- The masks, the decoding table and the received bits. -/
abbrev DecoderInput : Type := Bits (ℕ × ℕ ⊕ ℕ × ℕ ⊕ ℕ)

/-- The gates of the decoder. The bound on the number of patterns is about 0.4, 3.1 and 2.4 million. -/
def decoderGates (C : ShannonKEM.Slots.MessageCode) : ℕ :=
  2 ^ 47 + (patternCount C.first C.n + patternCount C.second C.n) * 2 ^ 27 + 1

theorem exists_decoder {C : ShannonKEM.Slots.MessageCode} {m : ℕ} (fields : C.Fit) (modest : ModestCode C)
    (length : m = C.first.h * C.first.k + C.second.h * C.second.k) :
    ∃ decoder : Circuit (ℕ × ℕ ⊕ ℕ × ℕ ⊕ ℕ) (Fin m), decoder.cost ≤ decoderGates C ∧
      ∀ W T y, C.DecodesTo W T y (decoder.eval (W.uncurry ⧺ T.uncurry ⧺ y)) := by
  -- Only finitely many of the input positions need wires.
  let entry (q : Fin (2 ^ 15) × Fin (2 ^ 7)) : ℕ × ℕ := (q.1, q.2)
  let position := Sum.map entry (Sum.map entry (Fin.val (n := 2 ^ 14)))
  let _ : Wired DecoderInput := .comap (· ∘ position)
  have wire (i) : Complexity.IsProj fun x : DecoderInput => x (position i) :=
    isProj_at (v := fun x : DecoderInput => x ∘ position) (Complexity.IsProj.id (α := DecoderInput)) i
  obtain ⟨decode, circuit, decodes⟩ := finds_message (α := DecoderInput) (W := fun x s p => x (inl (s, p)))
    (T := fun x s p => x (inr (inl (s, p)))) (y := fun x p => x (inr (inr p))) fields modest length
    ⟨fun s hs p hp => wire (inl (⟨s, hs⟩, ⟨p, hp⟩)), fun s hs p hp => wire (inr (inl (⟨s, hs⟩, ⟨p, hp⟩))),
      fun p hp => wire (inr (inr ⟨p, hp⟩))⟩
  obtain ⟨decoder, small, same⟩ :=
    exists_circuit_reading id (by exact fun j => ⟨position j.1, fun _ => rfl⟩) circuit
  exact ⟨decoder, small, fun W T y => same _ ▸ decodes (W.uncurry ⧺ T.uncurry ⧺ y)⟩

/-- The gates stay within the limits of an `Implementation`. -/
abbrev WithinLimits (L : Level) : Prop :=
  decoderGates L.code.code ≤ 2 ^ 9 * L.d ∧
  treeGates 0 (keySize L) + treeGates 512 (ciphertextSize L) + auxGates L + 3 ≤ 2 ^ 32

theorem exists_specified (L : Level) {id pid : ℕ} (shannonKEM : L.code.HasSpecifiedImplementation id)
    (fields : L.code.code.Fit)
    (length : L.code.m = L.code.code.first.h * L.code.code.first.k + L.code.code.second.h * L.code.code.second.k)
    (modest : ModestCode L.code.code) (limits : WithinLimits L) : ∃ X : L.Implementation, X.IsSpecified id pid := by
  obtain ⟨decoder, small, decodes⟩ := exists_decoder fields modest length
  obtain ⟨shannon, decode, same₁, same₂⟩ := shannonKEM _ decodes
  obtain ⟨pkh, _, same₃⟩ := exists_circuit (hasCirc_pkh L pid)
  obtain ⟨digest, _, same₄⟩ := exists_circuit (hasCirc_digest L pid)
  obtain ⟨aux, _, same₅⟩ := exists_circuit (hasCirc_aux L id pid)
  exact ⟨{ shannon, decoder, decodes := fun _ _ _ => by rw [decode], pkh, digest, aux, small := by omega },
    by simpa only [decode] using decodes, same₁, same₂, same₃, same₄, same₅⟩

end Specified

open ShannonKEM.Slots in
theorem specified_scheme : SpecifiedScheme :=
  have ⟨first, third, fifth⟩ := specified_hashes
  ⟨Specified.exists_specified level1 first Level1.code_fits (by decide) (by decide) (by decide +kernel),
    Specified.exists_specified level3 third Level3.code_fits (by decide) (by decide) (by decide +kernel),
    Specified.exists_specified level5 fifth Level5.code_fits (by decide) (by decide) (by decide +kernel)⟩

end EitherKEM

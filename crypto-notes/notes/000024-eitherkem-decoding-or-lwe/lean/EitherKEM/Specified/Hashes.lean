import EitherKEM.Specified.Keccak
import EitherKEM.Statements.Specified
/-!
# The specified key hash, digest and `aux` are small circuits

Their inputs only rearrange the bits of a key and a ciphertext.
-/
noncomputable section
namespace EitherKEM.Specified
open Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (HasCirc IsProj)
variable {α : Type} [Wired α] (L : Level) (id pid : ℕ)

theorem isProj_joined {a b : ℕ} {v : α → Fin a → Bits (Fin b)} (h : ∀ i, IsProj (v · i)) :
    IsProj fun x => joined (v x) := .pi (f := fun x => joined (v x)) fun _ => isProj_at (h _) _

abbrev keySize : ℕ := 320 + L.ℓA * (L.n * 13)

abbrev ciphertextSize : ℕ := 320 + 1856 + 16 * (L.n * 13) + 16 * (L.ℓA * 13)

theorem isProj_keyString : IsProj L.keyString :=
  (isProj_comp .id inl).append (isProj_joined fun _ => isProj_joined fun _ => .pi fun _ => isProj_at .id _)

theorem isProj_ciphertextString : IsProj L.ciphertextString :=
  (((isProj_comp .id inl).append (isProj_comp .id (inr ∘ inl))).append
    (isProj_joined fun _ => isProj_joined fun _ => .pi fun _ => isProj_at .id _)).append
    (isProj_joined fun _ => isProj_joined fun _ => .pi fun _ => isProj_at .id _)

theorem hasCirc_treeHash {a b k : ℕ} (domain : ℕ) {p : α → Bits (Fin a)} {s : α → Bits (Fin b)} (hp : IsProj p)
    (hs : IsProj s) : HasCirc (fun x => treeHash (k := k) domain id (p x) (s x)) (treeGates a b) :=
  (hasCirc_tree domain id a b (isProj_bitAt hp) (isProj_bitAt hs)).congr fun _ => funext fun _ => by
    rw [treeHash, slice, Nat.zero_add]

theorem hasCirc_pkh : HasCirc (L.specifiedPkh pid) (treeGates 0 (keySize L)) :=
  hasCirc_treeHash pid 51 (.const _) (isProj_keyString L)

theorem hasCirc_digest : HasCirc (L.specifiedDigest pid) (treeGates 512 (ciphertextSize L)) :=
  hasCirc_treeHash pid 56 (isProj_comp .id inl) ((isProj_ciphertextString L).comp (isProj_comp .id inr))

def auxGates : ℕ := shakeGates (8 + 16 + keySize L) + ((8 + 16 + 512 + ciphertextSize L + 3) / 832 + 1) * blockGates

attribute [local irreducible] shake sha3_384

theorem hasCirc_aux : HasCirc (L.specifiedAux id pid) (auxGates L) := by
  have input := IsProj.id (α := Bits (L.KeyPosition ⊕ L.CiphertextPosition))
  have name := hasCirc_shake.comp_proj <| (IsProj.const (byte 28 ∥ (byte id ∥ byte pid))).append
    ((isProj_keyString L).comp (isProj_comp input (inl ∘ inr)))
  have hash := name.share <| hasCirc_sha3_384.comp_proj <|
    ((IsProj.const (byte 29 ∥ (byte id ∥ byte pid))).append IsProj.id.snd).append
      ((isProj_ciphertextString L).comp (isProj_comp (input.comp IsProj.id.fst) (inr ∘ inr)))
  have both := IsProj.id (α := Bits (L.KeyPosition ⊕ L.CiphertextPosition) × Bits (Fin 384))
  have salt : IsProj fun x : Bits (L.KeyPosition ⊕ L.CiphertextPosition) => Params.saltOf (x ∘ inr ∘ inl) :=
    .pi fun _ => isProj_at input _
  have output := isProj_slice (k := 1024 - 2 * L.κ)
    (isProj_concat (384 - L.κ) (isProj_bitAt (salt.comp both.fst)) (isProj_bitAt both.snd)) 0
  refine ((hash.share (output.hasCirc (s := 0))).mono ?_).congr fun _ => by simp only [Level.specifiedAux]
  simp only [auxGates, shakeGates, blockGates, keySize, ciphertextSize, OneInstance.ℓB]
  omega

end EitherKEM.Specified

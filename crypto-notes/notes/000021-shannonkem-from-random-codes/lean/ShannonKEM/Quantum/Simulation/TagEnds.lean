import ShannonKEM.Quantum.Simulation.SameChanges
/-!
# Hash functions that differ only in the ends of the tags

The second block of a stream is copied into the ciphertext, and nothing else depends on it.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {P : Params} {u : ℕ} {seed : Seed} {H H' : P.Hash}

theorem isSecond {link} (short : IsShort link) (x : P.Point) :
    IsSecond seed (hashInput 5 1 seed link x) := ⟨rfl, short⟩

theorem isSecond_coinsInput (H : P.Hash) (x) : IsSecond seed (coinsInput seed H x 1) :=
  isSecond (isShort_chainSum H seed x) x

theorem IsSecond.fields {q : Bits P.HashInput} (h : IsSecond seed q) : useOf q = 5 ∧ blockOf q = 1 := by
  rw [← h.1]
  exact ⟨useOf_hashInput, blockOf_hashInput (by decide) (by decide)⟩

theorem tagEnd_encrypt (H : P.Hash) (y x) :
    tagEnd (encrypt H (seed ⧺ y) x) = H (coinsInput seed H x 1) := by
  have tag (c : ℕ → Bit) (i) : tagOf (encryptWith H (seed ⧺ y) x c) i = c (320 + i) := rfl
  funext o
  rw [← coins_block H, tagEnd, encrypt, tag, Sum.elim_comp_inl, ← Nat.add_assoc]

def SameOffTags (seed : Seed) (H H' : P.Hash) : Prop := ∀ q, ¬ IsSecond seed q → H q = H' q

theorem sameOffTags_changeTags (split : Fin u ⊕ Fin P.m ≃ Fin 1088) (seed) (H : P.Hash) (G) :
    SameOffTags seed (changeTags split seed H G) H := fun _ h => ite_eq_right h

namespace SameOffTags
variable (h : SameOffTags seed H H')
include h

theorem agree (use : ℕ) (other : use ≠ 5 := by decide) : Agree use H H' :=
  fun q hq => h q fun second => other (hq.symm.trans second.fields.1)

theorem coinsInput_eq : coinsInput seed H = coinsInput seed H' := by
  unfold coinsInput
  rw [chainSum_congr (h.agree 6)]

theorem stream_eq (x) {block : ℕ} (small : block < 2 ^ 56) (other : block ≠ 1) :
    H (coinsInput seed H x block) = H' (coinsInput seed H' x block) := by
  rw [h.coinsInput_eq]
  refine h _ fun second => other ?_
  rw [← second.fields.2, coinsInput, blockOf_hashInput (by decide) small]

theorem preKey_eq (y x) : preKey H (seed ⧺ y) x = preKey H' (seed ⧺ y) x :=
  funext fun i => by rw [preKey_apply, preKey_apply, h.stream_eq x (by decide) (by decide)]

theorem alike (x) : Alike seed x H H' :=
  ⟨fun q hq => h.agree 1 (by decide) q hq.1.1, fun _ _ => h.stream_eq x (by omega), fun _ _ => by
    rw [tagStart, tagStart, h.stream_eq x (by decide) (by decide), masksInput,
      (h.agree 2).apply (by decide)]⟩

end SameOffTags
end ShannonKEM.KEM.Simulation

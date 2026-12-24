import PlantedXor.ChosenCiphertexts.Encapsulation
import PlantedXor.Masking.Pad
import Shared.Complexity.PolyTime.Search.Echelon

/-! # The encapsulation runs in polynomial time -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

-- Keys are deeply nested tuples, and so are the instances that say how they are coded.
set_option synthInstance.maxSize 2048

variable {α : Type} {e : α → Tree}

/-- A vector of weight `t` has a seed of `t * t` bits, the list of its positions. -/
theorem exists_seeds {M t : α → ℕ} (hM : PTime e M) (ht : PTime e t) :
    ∃ (seed : ∀ a, Law (Fin (t a) × Fin (t a) → F2)) (unpack : ∀ a, (Fin (t a) × Fin (t a) → F2) → Str (M a)),
      PSample e seed ∧ (PTime (ext e fun a => Fin (t a) × Fin (t a) → F2) fun p => unpack p.1 p.2) ∧
      ∀ a, t a ≤ M a → M a < 2 ^ t a → Close (1 / 2 ^ t a) ((seed a).map (unpack a)) (fixedWeight (M a) (t a)) := by
  obtain ⟨ρ, hρ, close⟩ := (PApprox.fixedWeight hM ht).exists_sample ht
  obtain ⟨name, hname, inj⟩ := Listed.exists_code_of_le (ι := fun a => Option (Fin (M a))) (e := e) (by ptime) ht
  refine ⟨fun a => (ρ a).map fun z p => name a (ones z)[p.1.val]? p.2,
    fun a x j => if ∃ i, ∀ k, x (i, k) = name a (some j) k then 1 else 0, by polytime, by ptime, fun a le lt => ?_⟩
  have inj := inj a (by simpa [Nat.card_eq_fintype_card] using lt)
  rw [Law.map_map]
  refine (((close a).map _).trans (.of_eq ((Law.map_congr_support _ fun z mem => funext fun j => ?_).trans
    (Law.map_id _)) le_rfl)).mono (add_zero _).le
  have length := (length_ones z).trans ((mem_support_fixedWeight le).1 mem)
  have found : (∃ i : Fin (t a), (ones z)[i.val]? = some j) ↔ z j ≠ 0 := by
    rw [show z j ≠ 0 ↔ j ∈ ones z by simp [ones], List.mem_iff_getElem?]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨⟨i, length ▸ (List.getElem?_eq_some_iff.1 h).1⟩, h⟩⟩
  simp only [← funext_iff, inj.eq_iff, found]
  exact (by decide : ∀ c : F2, (if c ≠ 0 then 1 else 0) = c) _

namespace Shape

instance : Coded Shape := .comap (fun S : Shape => (S.n, S.J, S.t, S.r)) <| by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl

variable {S : α → Shape} (hS : PTime e S)
include hS

@[ptime] theorem ptime_n : PTime e fun a => (S a).n := PTree.fst hS
@[ptime] theorem ptime_J : PTime e fun a => (S a).J := (PTree.snd hS).fst
@[ptime] theorem ptime_t : PTime e fun a => (S a).t := (PTree.snd hS).snd.fst
@[ptime] theorem ptime_r : PTime e fun a => (S a).r := (PTree.snd hS).snd.snd

variable {secret : ∀ a, Law (Str (S a).J)} {T : ∀ a, Fin (S a).J → (S a).Row} {pk : ∀ a, (S a).PublicRows}
  {Z : ∀ a, (S a).Trapdoors} {τ : ∀ a, (S a).Tag} {x : ∀ a, (S a).Seed} {C : ∀ a, (S a).Sealed} {z : ∀ a, Str (S a).J}

theorem psample_noise : PSample e fun a => noise (S a).n (S a).r := by polytime [PSpace.matrix]

@[ptime] theorem psample_keyRow (h : PSample e secret) (hT : PTime e T) :
    PSample e fun a => (S a).keyRow (secret a) (T a) := by
  have noise := psample_noise hS
  polytime

@[ptime] theorem psample_keys (h : PSample e secret) : PSample e fun a => (S a).keys (secret a) := by
  polytime [PSpace.matrix]

@[ptime] theorem ptime_stack {B : ∀ a, (S a).Extra → (S a).Row} {U : ∀ a, Fin (S a).t × Fin (S a).t → (S a).Row}
    (hT : PTime e T) (hB : PTime e B) (hU : PTime e U) : PTime e fun a => (S a).stack (T a) (B a) (U a) := by
  unfold stack
  ptime

@[ptime] theorem ptime_array (hpk : PTime e pk) (hτ : PTime e τ) : PTime e fun a => (S a).array (pk a) (τ a) :=
  ptime_stack hS hpk.fst (by ptime) hpk.snd.snd

@[ptime] theorem ptime_message (hx : PTime e x) : PTime e fun a => (S a).message (x a) := by
  unfold message
  ptime

@[ptime] theorem psample_columnSum {A : ∀ a, (S a).Rows → (S a).Row} (h : PSample e secret) (hA : PTime e A) :
    PSample e fun a => (S a).columnSum (secret a) (A a) := by
  have noise := psample_noise hS
  polytime

@[ptime] theorem psample_sealSeed (h : PSample e secret) (hpk : PTime e pk) (hτ : PTime e τ) (hx : PTime e x) :
    PSample e fun a => (S a).sealSeed (secret a) (pk a) (τ a) (x a) := by polytime

@[ptime] theorem pdec_valid (hpk : PTime e pk) (hτ : PTime e τ) (hC : PTime e C) (hz : PTime e z) (hx : PTime e x) :
    PDec e fun a => (S a).Valid (pk a) (τ a) (C a) (z a) (x a) := by
  have array := ptime_array hS hpk hτ
  have message := ptime_message hS hx
  unfold Valid
  polytime

@[ptime] theorem ptime_readBit {A : ∀ a, Square (S a).n} (hA : PTime e A) : PTime e fun a => (S a).readBit (A a) := by
  polytime

@[ptime] theorem ptime_readSeed (hpk : PTime e pk) (hC : PTime e C) (hz : PTime e z) :
    PTime e fun a => (S a).readSeed (pk a) (C a) (z a) := by polytime

@[ptime] theorem ptime_openSeed (hpk : PTime e pk) (hZ : PTime e Z) (hτ : PTime e τ) (hC : PTime e C) :
    PTime e fun a => (S a).openSeed (pk a) (Z a) (τ a) (C a) := by polytime

end Shape
end PlantedXor

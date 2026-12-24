import SymmetricActions.Protocol.Cards
import Shared.Complexity.PolyTime.Calculus.Coded

/-! # Reading a card

If a claim leaves only `d` points free, then the paint on a card reveals its shuffle up to `n ^ d` possibilities. By trying them
all, and comparing the results with the common input, one learns whether the card shows side 0. This is Bob's membership test. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n d : ℕ} {X : Type} [MulAction (Perm (Fin n)) X]

/-- The points about which a claim says nothing. -/
def freePoints (ρ : Claim n) : Finset (Fin n) := {p | ∀ q, (p, q) ∉ ρ}

/-- A map as a permutation, or the identity if it is not one. -/
def toPerm (f : Fin n → Fin n) : Perm (Fin n) :=
  if h : ∀ p q, f p = f q → p = q then .ofBijective f (Finite.injective_iff_bijective.1 fun p q => h p q) else 1

theorem toPerm_apply (f : Fin n → Fin n) (p : Fin n) : toPerm f p = if ∀ p q, f p = f q → p = q then f p else p := by
  unfold toPerm
  split_ifs <;> rfl

/-- The shuffle that takes side 0 of `ρ` to the painting `w`, and the free points to `images`. -/
def candidate (ρ : Claim n) (w : Painting n) (images : Fin d → Fin n) : Perm (Fin n) := toPerm fun p =>
  if p ∈ freePoints ρ then (List.ofFn images).getD ((sorted (freePoints ρ)).idxOf p) p
  else ((allOf (Fin n)).find? fun r => ∃ q, r ∈ w (p, q)).getD p

/-- The card after a candidate for its shuffle has been undone. -/
def unshuffle (ρ : Claim n) (card : Card n X) (images : Fin d → Fin n) : Card n X :=
  shuffle (candidate ρ card.2.1 images)⁻¹ card

theorem alike_face_zero_iff (pos : 0 < n) {ρ : Claim n} (few : (freePoints ρ).card ≤ d) (x : X) (card : Card n X) :
    Alike card (face x ρ 0) ↔ ∃ images : Fin d → Fin n, unshuffle ρ card images = face x ρ 0 := by
  refine ⟨fun alike => ?_, fun ⟨_, h⟩ => h ▸ (alike_shuffle ..).symm⟩
  obtain ⟨g, rfl⟩ := alike_iff.1 alike
  refine ⟨fun i => g ((sorted (freePoints ρ)).getD i ⟨0, pos⟩), ?_⟩
  have found (f : Fin n → Fin n) (h : ∀ p, f p = g p) : toPerm f = g := Equiv.ext fun p => by simp [toPerm_apply, h]
  rw [unshuffle, candidate, found, shuffle_shuffle, inv_mul_cancel, shuffle_one]
  intro p
  split_ifs with free
  · have lt := List.idxOf_lt_length_of_mem (mem_sorted.2 free)
    have lt' : (sorted (freePoints ρ)).idxOf p < d := lt.trans_le ((length_sorted _).trans_le few)
    simp [lt', List.getElem?_eq_getElem lt]
  · have painted (r) : (∃ q, r ∈ (shuffle g (face x ρ 0)).2.1 (p, q)) ↔ r = g p := by
      obtain ⟨q, mem⟩ : ∃ q, (p, q) ∈ ρ := by simpa [freePoints] using free
      refine ⟨fun ⟨q', h⟩ => ?_, fun h => ⟨q, by simp [shuffle_def, face, side, mem, h]⟩⟩
      by_cases mem' : (p, q') ∈ ρ <;> simp_all [shuffle_def, face, side]
    cases h : List.find? _ _ with
    | none => exact absurd (decide_eq_true ((painted _).2 rfl)) (List.find?_eq_none.1 h (g p) (mem_allOf _))
    | some r => exact (painted r).1 (of_decide_eq_true (List.find?_some h :))

end SymmetricActions.Cards

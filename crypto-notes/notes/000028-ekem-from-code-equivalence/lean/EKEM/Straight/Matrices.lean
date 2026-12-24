import EKEM.Straight.Tables
import EKEM.Background.Echelon
import Shared.Cryptography.Spaces

/-! # Matrices in a straight line

An update `u + c * v` of a matrix entry is one lookup with 18 bits of address and 6 of result, so it takes 24
instructions. -/

noncomputable section
namespace EKEM
open Complexity Finset

variable {α β ι : Type} [Bits α] [Bits β] {s t u a b k : ℕ}

@[simp high] theorem len_F : len F = 6 := Cryptography.len_zmod.trans (by decide)

@[simp] theorem bit_zero_F (j : Idx F) : bit j (0 : F) = 0 := by
  change (((0 : F).val / 2 ^ _ : ℕ) : F2) = 0
  simp

theorem len_fin_le {m : ℕ} (h : m ≤ 2 ^ k) : len (Fin m) ≤ k :=
  Cryptography.len_fin.trans_le ((Nat.clog_le_iff_le_pow one_lt_two).2 h)

namespace Straight

/-- Many selections from the same values. Each is turned into an address. -/
theorem selectMany {p : α → Fin k → Fin a → Prop} {v : α → Fin a → β} (hp : Straight p s) (hv : Straight v t)
    (ha : a < 2 ^ 16) {f : α → Fin k → β} (default : β) (unique : ∀ x j i i', p x j i → p x j i' → i = i')
    (some : ∀ x j i, p x j i → f x j = v x i) (none : ∀ x j, (∀ i, ¬ p x j i) → f x j = default) :
    Straight f (s + t + (16 * k * (a + 2) + (2 ^ 16 + k) * len β)) := by
  classical
  let Unique := {q : Fin k → Fin a → Prop // ∀ j i i', q j i → q j i' → i = i'}
  let _ : Bits Unique := .comap Subtype.val
  let address (q : Unique) (j : Fin k) : Fin (a + 1) := if h : ∃ i, q.1 j i then h.choose.succ else 0
  have val : Straight (fun q : Unique => q.1) 0 := free _ fun j => bit_mem_inputs (α := Unique) j
  have one (j : Fin k) : Straight (address · j) _ :=
    (val.then_free (· j)).select (const Fin.succ) (fun q => q.2 j)
      (fun q i hi => (dite_eq_left ⟨i, hi⟩).trans (congrArg _ (q.2 j _ _ (Exists.choose_spec ⟨i, hi⟩) hi)))
      fun q h l => by
        rw [show address q j = 0 from dite_eq_right (not_exists.2 h)]
        change ((0 / 2 ^ _ : ℕ) : F2) = 0
        simp
  have hq : Straight (fun x => (⟨p x, unique x⟩ : Unique)) s := hp
  have short : len (Fin (a + 1)) ≤ 16 := len_fin_le ha
  refine (((gather (short.trans (by omega))).comp ((hv.then_free fun v => (Fin.cons default v : Fin (a + 1) → β)).pair
    ((vector one).comp hq))).congr fun x => funext fun j => ?_).mono ?_
  · by_cases h : ∃ i, p x j i
    · simp only [address, dite_eq_left h, Fin.cons_succ]
      exact (some x j _ h.choose_spec).symm
    · simp only [address, dite_eq_right h, Fin.cons_zero]
      exact (none x j (not_exists.1 h)).symm
  · calc _ ≤ t + (s + k * (0 + 0 + 16 * (a + 1))) + (2 ^ 16 * len β + Fintype.card (Fin k) * (16 + len β)) := by
          gcongr
      _ = _ := by rw [Fintype.card_fin]; ring

/-- Add the outer product of `c` and `v` to a matrix. -/
theorem addOuter {M : α → Fin a → Fin b → F} {c : α → Fin a → F} {v : α → Fin b → F} (hM : Straight M s)
    (hc : Straight c t) (hv : Straight v u) :
    Straight (fun x i => M x i + c x i • v x) (s + t + u + (24 * a * b + 2 ^ 21)) :=
  (((((hM.pair hc).pair hv).then_free fun r (p : Fin a × Fin b) => (r.1.1 p.1 p.2, r.1.2 p.1, r.2 p.2)).map
    fun r => r.1 + r.2.1 * r.2.2).then_free fun r i j => r (i, j)).mono (by
      simp only [len_prod, len_F, Fintype.card_prod, Fintype.card_fin, Nat.reduceAdd]; linarith)

end Straight

/-- The cost of multiplying an `a × k` matrix by a `k × b` matrix. -/
def productCost (a k b : ℕ) : ℕ := k * (24 * a * b + 2 ^ 21)

theorem Straight.product {A : α → Fin a → Fin k → F} {B : α → Fin k → Fin b → F} (hA : Straight A s)
    (hB : Straight B t) : Straight (fun x i => ∑ l, A x i l • B x l) (s + t + productCost a k b) := by
  let term (r : (Fin a → Fin k → F) × (Fin k → Fin b → F)) (i : Fin a) (l : ℕ) : Fin b → F :=
    if h : l < k then r.1 i ⟨l, h⟩ • r.2 ⟨l, h⟩ else 0
  have sum := free fun r : ((Fin a → Fin k → F) × (Fin k → Fin b → F)) × (Fin a → Fin b → F) => r.2
  have := loop (t := 24 * a * b + 2 ^ 21) (fun m r i => ∑ l ∈ range m, term r i l)
    (fun m r i => r.2 i + term r.1 i m) k ((const 0).congr fun _ => rfl)
    (fun m h => ((sum.addOuter (free fun r i => r.1.1 i ⟨m, h⟩)
      (free fun r => r.1.2 ⟨m, h⟩)).congr (by simp [term, h])).mono (by omega))
    (by simp [sum_range_succ])
  exact ((this.comp (hA.pair hB)).congr fun x => by simp [sum_range, term]).mono (by simp [productCost])

end EKEM

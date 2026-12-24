import SpnFromLpn.Decoder.Layers
import SpnFromLpn.Decoder.Parities

/-!
# Shares and copies of one bit (Step 3)

Each bit of the syndrome is split into `T` additive shares, and each share is repeated on a `T × T` grid. With fewer than `T`
errors, a share is 1 exactly if some row of its grid is all ones. This rule takes the place of the paper's majority vote.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset

variable {X ι : Type} {T B : ℕ}

/-- A share, a row and a column. -/
abbrev Copy (T : ℕ) : Type := Fin T × Fin T × Fin T

/-- The noisy copies stand for the bit 1. -/
def ReadsOne (v : Copy T → F2) : Prop := ((#{k | ∃ r, ∀ c, v (k, r, c) = 1} : ℕ) : F2) = 1

theorem layers_readsOne (w : X → ι × Copy T → F2) (wide : T ≤ B) (p : ι) :
    Layers w B 3 fun x => ReadsOne fun c => w x (p, c) := by
  have small : Nat.card (Fin T) ≤ B := (Nat.card_fin T).le.trans wide
  refine Layers.count (d := 2) (fun n => (n : F2) = 1) small fun k => ?_
  exact (Layers.any small fun r => .all small fun c => .input (some (p, k, r, c)) (· = 1)).congr (by simp [wire])

theorem exists_full_row_iff {ν : Copy T → F2} (few : hammingNorm ν < T) (a : F2) (k : Fin T) :
    (∃ r, ∀ c, a + ν (k, r, c) = 1) ↔ a = 1 := by
  have spared (f : Fin T → Copy T) (hf : Function.Injective f) : ¬∀ i, ν (f i) ≠ 0 := fun h =>
    (hammingNorm_part_le ν hf).not_gt <| few.trans_le <| by simp [hammingNorm, h]
  obtain rfl | rfl := F2.eq_zero_or_one a
  · refine iff_of_false (fun ⟨r, h⟩ => spared (fun c => (k, r, c)) (fun _ _ => by simp) fun c zero => ?_) zero_ne_one
    simpa [zero] using h c
  · refine iff_of_true ?_ rfl
    by_contra! h
    choose c h using h
    exact spared (fun r => (k, r, c r)) (fun _ _ e => congrArg (·.2.1) e) fun r zero => h r (by rw [zero, add_zero])

variable [NeZero T]

/-- Additive shares of `a`, made from the random bits `R`. -/
def share (R : Fin T → F2) (a : F2) (k : Fin T) : F2 := R k + (∑ i, R i + a) * if k = 0 then 1 else 0

/-- Fewer than `T` errors do not change the bit that is read. -/
theorem readsOne_share {ν : Copy T → F2} (few : hammingNorm ν < T) (R : Fin T → F2) (a : F2) :
    ReadsOne (fun c => share R a c.1 + ν c) ↔ a = 1 := by
  have : ∑ k, share R a k = a := by
    simp only [share, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, mul_one, add_add_cancel_left]
  simp only [ReadsOne, exists_full_row_iff few, ← F2.sum_eq_card, this]

/-- The random bits, with the secret added to the `k`th. They are still uniform, and they determine every other share. -/
def masked (k : Fin T) (R : Fin T → F2) (a : F2) (i : Fin T) : F2 := R i + if i = k then a else 0

theorem share_eq_of_masked_eq {k i : Fin T} {R R' : Fin T → F2} {a a' : F2} (h : masked k R a = masked k R' a')
    (ne : i ≠ k) : share R a i = share R' a' i := by
  have (R : Fin T → F2) (a : F2) : share R a i = share (masked k R a) 0 i := by
    simp only [share, masked, ite_eq_right ne, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_zero]
  rw [this R, h, ← this]

omit [NeZero T] in
theorem eq_of_masked_eq {k : Fin T} {R R' : Fin T → F2} {a : F2} (h : masked k R a = masked k R' a) : R = R' :=
  funext fun i => add_right_cancel (congrFun h i)

end SpnFromLpn.Decoder

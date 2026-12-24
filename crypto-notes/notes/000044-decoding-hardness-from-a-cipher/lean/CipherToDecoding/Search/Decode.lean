import CipherToDecoding.Search.Guess
import Shared.Complexity.Circuit.Boolean

/-!
# Finding the final key one bit at a time

We work along the block from the position `start`. To find the next bit, try all guesses for the next `m` bits, and take
the first bit of one that passes the test.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Finset

variable {n m : ℕ} [NeZero n]

/-- The block that has the first `t` bits of `κ`, counted from `start`, then the bits `w`, and then zeros. -/
def guess (start : ZMod n) (t : ℕ) (κ : Block n) (w : Fin m → F2) : Block n :=
  fun x => if (x - start).val < t then κ x else bitsAt (start + (t : ZMod n)) w x

theorem guess_agreeOn (start : ZMod n) (t : ℕ) (k : Block n) (w : Fin m → F2) {a : ZMod n} {offset lo hi : ℤ}
    (ha : a = start + offset) (left : 0 ≤ offset + lo) (right : offset + hi ≤ t) :
    AgreeOn (guess start t k w) k a lo hi := by
  intro x _ _
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ offset + x by omega)
  refine ite_eq_left ?_
  rw [ha, add_assoc, add_sub_cancel_left, ← Int.cast_add, hi, Int.cast_natCast, ZMod.val_natCast]
  exact (Nat.mod_le i n).trans_lt (by omega)

theorem true_guess_agreeOn (start : ZMod n) (t : ℕ) (k : Block n) :
    AgreeOn (guess start t k (bitsFrom m (start + (t : ZMod n)) k)) k (start + t) (-t) m := by
  intro x left right
  by_cases h : x < 0
  · exact guess_agreeOn start t k _ (offset := t) (lo := -t) (hi := 0) (by simp) (by omega) (by omega) x left h
  · rw [guess, bitsAt_bitsFrom m _ k x (by omega) right, ite_self]

/-- At the position `start + t`, the true guess for `k` passes the test, and no guess with a wrong first bit does. -/
def RevealsBit (m : ℕ) (start : ZMod n) (t : ℕ) (pass : Block n → F2) (k : Block n) : Prop :=
  pass (guess start t k (bitsFrom m (start + (t : ZMod n)) k)) = 1 ∧
    ∀ w : Fin m → F2, pass (guess start t k w) = 1 → guess start t k w (start + t) = k (start + t)

/-- We take the next bit to be 1 if some guess that begins with a 1 passes. -/
def nextBit (m : ℕ) (start : ZMod n) (t : ℕ) (pass : Block n → F2) (κ : Block n) : F2 :=
  (∏ w ∈ univ.filter fun w : Fin m → F2 => bitsAt (start + (t : ZMod n)) w (start + t) = 1,
    (pass (guess start t κ w) + 1)) + 1

theorem nextBit_eq {start : ZMod n} {t : ℕ} {pass : Block n → F2} {κ k : Block n} (lt : t < n)
    (reveals : RevealsBit m start t pass k) (right : ∀ a, (a - start).val < t → κ a = k a) :
    nextBit m start t pass κ = k (start + t) := by
  have same (w : Fin m → F2) : guess start t κ w = guess start t k w :=
    funext fun b => ite_congr rfl (right b) fun _ => rfl
  have sound (w : Fin m → F2) (passed : pass (guess start t k w) = 1) :
      bitsAt (start + (t : ZMod n)) w (start + t) = k (start + t) := by
    rw [← reveals.2 w passed, guess, add_sub_cancel_left, ZMod.val_natCast_of_lt lt, ite_eq_right t.lt_irrefl]
  simp only [nextBit, same]
  rcases F2.eq_zero_or_one (k (start + t)) with h | h
  · rw [prod_eq_one, h, CharTwo.add_self_eq_zero]
    exact fun w hw => F2.add_one_eq_one_iff.2 fun passed =>
      zero_ne_one (h.symm.trans ((sound w passed).symm.trans (mem_filter.1 hw).2))
  · rw [prod_eq_zero (i := bitsFrom m (start + (t : ZMod n)) k), h, zero_add]
    exacts [mem_filter.2 ⟨mem_univ _, (sound _ reveals.1).trans h⟩, by rw [reveals.1]; rfl]

variable {X : Type} [Bits X] {S : ℕ}

theorem hasCirc_nextBit (m : ℕ) (start : ZMod n) (t : ℕ) {pass : Block n × X → F2} (circ : HasCirc pass S) :
    HasCirc (fun z : X × Block n => nextBit m start t (fun κ => pass (κ, z.1)) z.2) (2 ^ m * (S + 1) + 1) := by
  have one (w : Fin m → F2) : HasCirc (fun z : X × Block n => pass (guess start t z.2 w, z.1)) S :=
    circ.comp_proj (by unfold guess; fun_prop)
  refine ((HasCirc.prod_unary _ (fun _ b => b + 1) fun w _ => one w).op (· + ·)
    ((IsProj.const 1).hasCirc (s := 0))).mono ?_
  rw [add_zero]
  gcongr
  exact (card_le_univ _).trans (by simp)

/-- A circuit that knows the first `t` bits of `k` finds the others, if the test reveals each of them. -/
theorem exists_decoder (start : ZMod n) (t m : ℕ) (pass : Fin (n - t) → Block n × X → F2)
    (circ : ∀ i, HasCirc (pass i) S) (κ : Block n) :
    ∃ A : X → Block n, HasCirc A (n * (2 ^ m * (S + 1) + 1)) ∧ ∀ x k, AgreeOn κ k start 0 t →
      (∀ i : Fin (n - t), RevealsBit m start (t + i) (fun κ => pass i (κ, x)) k) → A x = k := by
  let position (i : ℕ) : ZMod n := start + (t + i : ℕ)
  let step (i : ℕ) (z : X × Block n) : Block n := if h : i < n - t then
    Function.update z.2 (position i) (nextBit m start (t + i) (fun κ => pass ⟨i, h⟩ (κ, z.1)) z.2) else z.2
  obtain ⟨state, initial, advance⟩ : ∃ state : ℕ → X → Block n,
      (∀ x, state 0 x = κ) ∧ ∀ i x, state (i + 1) x = step i (x, state i x) :=
    ⟨fun i x => i.rec κ fun i found => step i (x, found), fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨state (n - t), ?_, fun x k first reveals => ?_⟩
  · have steps (i) (hi : i < n - t) : HasCirc (step i) (2 ^ m * (S + 1) + 1) :=
      (((IsProj.id.fst.update (position i) IsProj.id.snd).comp_circ ((IsProj.id.snd.hasCirc (s := 0)).prodMk
        (hasCirc_nextBit m start (t + i) (circ ⟨i, hi⟩)))).congr fun z => dite_eq_left hi).mono (zero_add _).le
    exact (HasCirc.iterate (st := state) (t := 0) ((IsProj.const κ).hasCirc.congr initial) steps
      fun i _ => advance i).mono (by rw [zero_add]; gcongr; omega)
  have right : ∀ i ≤ n - t, ∀ a, (a - start).val < t + i → state i x a = k a := by
    intro i hi
    induction i with
    | zero => exact fun a ha => by simpa [initial] using first (a - start).val (by omega) (by omega)
    | succ i ih =>
      intro a ha
      have ih := ih (by omega)
      simp only [advance, step, dite_eq_left (show i < n - t from hi)]
      by_cases new : a = position i
      · rw [new, Function.update_self]
        exact nextBit_eq (by omega) (reveals ⟨i, hi⟩) ih
      · have index : (position i - start).val = t + i := by rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        have := (ZMod.val_injective n).ne (sub_left_injective.ne new : a - start ≠ position i - start)
        exact (Function.update_of_ne new _ _).trans (ih a (by omega))
  exact funext fun a => right _ le_rfl a (by have := ZMod.val_lt (a - start); omega)

end CipherToDecoding.Search

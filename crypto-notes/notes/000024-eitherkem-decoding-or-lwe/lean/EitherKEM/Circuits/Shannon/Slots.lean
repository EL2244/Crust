import EitherKEM.Circuits.Shannon.Basic
import ShannonKEM.Specification.Equations
/-!
# The slot that a message selects

The fields have at most 2^16 elements. We can afford one circuit for each possible multiplier, so only products by
constants are needed.
-/
noncomputable section
namespace EitherKEM.Circuits.Shannon
open ShannonKEM.KEM ShannonKEM.Slots
open Complexity (HasCirc IsProj len_F2 len_fun)
open ShannonKEM (Bit Bits toNumber toNumber_succ)
open ShannonKEM.ReedSolomon (Symbol evalAt evalAt_succ evalAt_zero mul mul_eq_shiftAndAdd shiftAndAdd timesX)
variable {α : Type} [Wired α] {h k s t : ℕ} {S : α → ℕ → Bit}

theorem hasCirc_timesX (p : ℕ) : HasCirc (timesX p : Symbol h → Symbol h) h := by
  have digit := isProj_bitAt (IsProj.id (α := Symbol h))
  have entry (i : Fin h) :=
    IsProj.op (· + ·) (.ite (i.1 = 0) (.const 0) (digit (i - 1))) (.ite (p.testBit i) (digit (h - 1)) (.const 0))
  exact ((HasCirc.pi_const entry).mono (by simp)).congr fun _ => rfl

theorem hasCirc_shiftAndAdd (p k c : ℕ) : HasCirc (shiftAndAdd p k c : Symbol h → Symbol h) (k * (2 * h)) := by
  induction k generalizing c with
  | zero => exact (IsProj.const _).hasCirc
  | succ k ih =>
    have first := IsProj.ite (c % 2 = 1) (IsProj.id (α := Symbol h)) (.const 0)
    refine (((first.hasCirc (s := 0)).add ((ih (c / 2)).comp (hasCirc_timesX p))).mono ?_).congr fun _ => rfl
    simp only [Nat.succ_mul k, len_fun, len_F2, Fintype.card_fin]
    omega

theorem hasCirc_mul (p c : ℕ) : HasCirc (mul p c : Symbol h → Symbol h) (h * (2 * h)) :=
  (hasCirc_shiftAndAdd p h c).congr (mul_eq_shiftAndAdd p c)

/-- Horner's rule. -/
theorem hasCirc_evalAt (p point : ℕ) {c : α → Fin k → Symbol h} (hc : IsProj c) :
    HasCirc (fun x => evalAt p point (c x)) (k * (h * (2 * h) + h)) := by
  induction k with
  | zero => exact (IsProj.const 0).hasCirc.congr fun _ => evalAt_zero ..
  | succ k ih =>
    refine ((((isProj_at hc 0).hasCirc (s := 0)).add
      ((hasCirc_shiftAndAdd p h point).comp (ih (isProj_comp hc Fin.succ)))).mono ?_).congr fun _ => evalAt_succ ..
    simp only [Nat.succ_mul k, len_fun, len_F2, Fintype.card_fin]
    omega

/-- A remainder, by one table for each digit. -/
theorem hasNumber_remainder (hS : ∀ p, IsProj (S · p)) {q : ℕ} (small : 0 < q ∧ q ≤ 2 ^ 16) (n : ℕ) :
    HasNumber 16 (fun x => toNumber (S x) n % q) (n * 2 ^ 23) := by
  induction n generalizing S with
  | zero => exact .const (c := 0 % q) (by simp)
  | succ n ih =>
    exact (((hasNumber_bit (hS 0)).concat (ih fun p => hS (p + 1))).map (b := 16) (· % q)
      fun _ => (Nat.mod_lt _ small.1).trans_le small.2).weaken le_rfl (by omega) fun x => by
        rw [toNumber_succ]
        exact ((Nat.mod_modEq _ q).mul_left 2 |>.add_left _).symm

theorem hasCirc_times (F : ShannonKEM.ReedSolomon.Level) (small : F.h = 8 ∨ F.h = 16) (hS : ∀ p, IsProj (S · p))
    {a : α → Symbol F.h} (ha : HasCirc a s) : HasCirc (fun x => times F (toNumber (S x) 32) (a x)) (s + 2 ^ 29) := by
  have given := IsProj.id (α := α × Symbol F.h)
  have multiplier := (hasNumber_remainder hS (q := 2 ^ F.h - 1)
    (by rcases small with h | h <;> rw [h] <;> decide) 32).comp_proj given.fst
  refine (ha.share (multiplier.cases fun c => (hasCirc_mul F.poly (1 + c)).comp_proj given.snd)).mono ?_
  simp only [len_fun, len_F2, Fintype.card_fin]
  rcases small with h | h <;> rw [h] <;> omega

/-- **The selected slot**, from the message and the strings that are hashed from the tag. -/
theorem hasNumber_selectedSlot {L : Level} (listed : L ∈ levels) {W : α → ℕ → ℕ → Bit} {μ : α → Bits (Fin L.code.m)}
    (hW : ∀ s p, IsProj (W · s p)) (hμ : IsProj μ) (j : Fin L.code.ℓB) :
    HasNumber 15 (fun x => L.code.code.selectedSlot (W x) (μ x) j) (2 ^ 30 + 2 ^ 20) := by
  let C := L.code.code
  have symbol (F : ShannonKEM.ReedSolomon.Level) (small : F.h = 8 ∨ F.h = 16) (start offset : ℕ) :=
    hasCirc_times F small (S := fun x p => C.blockStream (W x) (j / C.G) (offset + p)) (fun _ => hW _ _)
      (hasCirc_evalAt F.poly (F.point (j / C.G)) (c := fun x => F.coef start (μ x))
        (.pi fun _ => .pi fun _ => isProj_bitAt hμ _))
  have pair := (symbol L.code.code.first (by count_at listed) 0 32).prodMk
    (symbol L.code.code.second (by count_at listed) (C.first.h * C.first.k) 64)
  have both := IsProj.id (α := Symbol C.first.h × Symbol C.second.h)
  have inner : HasCirc (fun y : Symbol C.first.h × Symbol C.second.h => slot C.b C.p y.1 y.2 (j % C.G)) _ :=
    hasCirc_evalAt _ _ (.pi fun _ => .pi fun _ => .ite _ (isProj_bitAt both.snd _) (isProj_bitAt both.fst _))
  have number := HasNumber.share (inner.comp pair) (hasNumber_toNumber (isProj_bitAt IsProj.id.snd) C.b)
  have few : j.val < 2 ^ 7 := j.2.trans_le (by count_at listed)
  refine (number.concat (.const few)).weaken (by unfold C; count_at listed) (by unfold C; count_at listed) fun x => ?_
  rw [MessageCode.selectedSlot, MessageCode.slotNumber, Nat.div_add_mod', add_comm]
  rfl

end EitherKEM.Circuits.Shannon

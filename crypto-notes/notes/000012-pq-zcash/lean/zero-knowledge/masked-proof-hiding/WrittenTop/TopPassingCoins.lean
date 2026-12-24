import WrittenTop.TestBits
/-! Steps toward passing coins for the written-out top: some coin makes a read return any given value (cut to the coin's length), and the ring X term has a closed form. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] [Nonempty Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
theorem rd_onto {C : Type} (g) (π : (ℕ → Q) → C) (w : ℕ → Q) : ∃ y, c.rd g π y = some (π fun i => if i < c.n then w i else 0) := by
  obtain ⟨y, e⟩ : ∃ y, (c.tw y, c.cw y) = ((0 : Q), fun i : Fin c.n => w i) := by
    by_contra n; push Not at n
    have := c.unif (· ≠ ((0 : Q), fun i : Fin c.n => w i))
    simp only [pr, filter_true_of_mem fun y _ => n y, card_univ] at this
    rw [div_self (by exact_mod_cast Fintype.card_ne_zero), one_le_div (by exact_mod_cast Fintype.card_pos)] at this
    exact absurd (card_lt_card (filter_ssubset.mpr ⟨((0 : Q), fun i : Fin c.n => w i), mem_univ _, not_not.mpr rfl⟩)) (not_lt.mpr (by exact_mod_cast this))
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
  refine ⟨y, (if_pos fun i _ => by rw [show c.tw y = 0 from e1]; exact BitVec.getLsbD_zero).trans ?_⟩
  rw [show c.cw y = _ from e2]; rfl
theorem rd_ne {C : Type} {g} {π : (ℕ → Q) → C} {ρ} (e : c.rd g π = ρ) : ∃ v y, ρ y = some v := ⟨_, e ▸ rd_onto g π 0⟩
theorem ring_X (U : ℕ) (r : MaskedHiding.Ring Q) (t : List Q) (ρ : Fin 7 → Bool) (b : Fin 6 → Bool) : let i := Nat.ofBits ρ + 128 * (256 * U + 192 + Nat.ofBits b)
    r.2.2 2 * push (range 128) (fun a => et (([r.2.2 0, r.2.2 1, r.2.1 5, r.2.1 4, r.2.1 3, r.1 6, r.2.1 2, r.2.1 1, r.2.1 0] ++ t).take 9) (384 + a)) (fun a => some (blk 0 (384 + a) 0 U)) (i / 64) *
      eqT [r.1 0, r.1 1, r.1 2, r.1 3, r.1 4, r.1 5] (i % 64) = MaskedHiding.ringX r ρ b := by
  intro i
  have e1 := eqT_bits 9 ![r.2.1 0, r.2.1 1, r.2.1 2, r.1 6, r.2.1 3, r.2.1 4, r.2.1 5, r.2.2 1, r.2.2 0] ![b 0, b 1, b 2, ρ 6, b 3, b 4, b 5, true, true]
  have e2 := eqT_bits 6 ![r.1 0, r.1 1, r.1 2, r.1 3, r.1 4, r.1 5] ![ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, ρ 5]
  have n1 : ∀ ρ : Fin 7 → Bool, Nat.ofBits ![ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, ρ 5] = Nat.ofBits ρ % 64 ∧ (ρ 6).toNat = Nat.ofBits ρ / 64 := by decide +kernel
  have n2 : ∀ (b : Fin 6 → Bool) (x : Bool), Nat.ofBits ![b 0, b 1, b 2, x, b 3, b 4, b 5, true, true] = 384 + (Nat.ofBits b % 8 + 8 * x.toNat + 16 * (Nat.ofBits b / 8)) := by decide +kernel
  have l1 := Nat.ofBits_lt_two_pow ρ; have l2 := Nat.ofBits_lt_two_pow b
  rw [n2, (n1 ρ).2] at e1; rw [(n1 ρ).1] at e2
  have k : ∀ a < 128, blk 0 (384 + a) 0 U = i / 64 ↔ a = Nat.ofBits b % 8 + 8 * (Nat.ofBits ρ / 64) + 16 * (Nat.ofBits b / 8) := fun a l => by
    have k0 : ∀ a < 128, ∀ x < 2, ∀ B < 64, (384 + a) / 8 % 2 + 2 * ((384 + a) % 8) + 16 * ((384 + a) / 16) = x + 2 * (192 + B) ↔ a = B % 8 + 8 * x + 16 * (B / 8) := by decide +kernel
    rw [← k0 a l _ (by omega) _ l2, blk, show i / 64 = Nat.ofBits ρ / 64 + 2 * (192 + Nat.ofBits b) + 512 * (0 + 2 ^ 0 * U) by simp only [i, pow_zero]; omega, add_left_inj]
  rw [push, sum_eq_single_of_mem (Nat.ofBits b % 8 + 8 * (Nat.ofBits ρ / 64) + 16 * (Nat.ofBits b / 8)) (mem_range.mpr (by omega)) fun a m n => if_neg fun e => n ((k a (mem_range.mp m)).mp (Option.some.inj e)),
    if_pos (congrArg some ((k _ (by omega)).mpr rfl)), show i % 64 = Nat.ofBits ρ % 64 by simp only [i]; omega]
  refine (congrArg₂ (r.2.2 2 * · * ·) e1 e2).trans ?_
  simp only [MaskedHiding.eqv, MaskedHiding.ringX, Fin.prod_univ_succ (n := 8), Fin.prod_univ_eight, Fin.prod_univ_seven, Fin.prod_univ_six, Fin.prod_univ_three]
  simp only [Matrix.cons_val_succ, Matrix.cons_val, if_true]
  generalize (fun j => if ρ j = true then r.1 j else 1 - r.1 j) = A
  ac_rfl
end TowerProofs.ReferenceVerifier

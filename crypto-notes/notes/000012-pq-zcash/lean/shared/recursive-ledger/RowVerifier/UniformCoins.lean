import RowVerifier.RowOnCells
import RowVerifier.ColumnValues
import TowerProofs.ChildCommitBuiltField
/-! The coins of a row are uniform parts of a cell, apart from the ground bits. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms TowerProofs.SqueezeOracle TowerProofs.IP
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD
def eC : Cell ≃ (Fin 32 → K) := ⟨fun y i => cw y i, fun w => let d := fun a b c d => (⟨w a, w b, w c, w d⟩ : Dg); ((d 0 1 2 3, d 4 5 6 7), (d 8 9 10 11, d 12 13 14 15), (d 16 17 18 19, d 20 21 22 23), d 24 25 26 27, d 28 29 30 31),
  fun _ => rfl, fun w => funext fun i => by fin_cases i <;> rfl⟩
theorem drawB {C ι : Type} [Fintype C] [Fintype ι] {g : ℕ} {δ ε : ℝ} {π : Cell → C} (f : ι → Fin 32 × Fin 64) (E : (ι → Bool) ≃ C) (h : ∀ y, π y = E fun x => (cw y (f x).1).getLsbD (f x).2)
    (i : Function.Injective f) (l : ∀ x, (f x).1 ≠ 7) (g1 : g ≤ 32) (d : δ ≤ 2 ^ g * ε) : Draw ε δ fun y => if gr g y then some (π y) else none := fun p hp => by
  let f' : ι ⊕ Fin g → Fin 32 × Fin 64 := Sum.elim f fun j => (7, ⟨32 + j, by omega⟩)
  have i' : Function.Injective f' := i.sumElim (fun a b z => by simpa [Fin.ext_iff] using z) fun a b z => l a (congrArg Prod.fst z)
  let q : (ι ⊕ Fin g → Bool) → Prop := fun b => p (E (b ∘ .inl)) ∧ b ∘ .inr = fun _ => false
  have a := (pr_equiv (eC.trans ((Equiv.piCongrRight fun _ => HiddenFolds.eb).trans (Equiv.curry _ _ _).symm)) fun b => q (b ∘ f')).trans (HiddenFolds.pr_comp i' q)
  have b := (pr_equiv (Equiv.sumArrowEquivProdArrow ι (Fin g) Bool) fun z => p (E z.1) ∧ z.2 = fun _ => false).trans (pr_and (fun z => p (E z)) (· = fun _ => false))
  have k : (pr fun z : Fin g → Bool => z = fun _ => false) ≤ 1 / 2 ^ g := (pr_card (a := 1) (by rw [filter_eq']; simp)).trans (by simp)
  refine le_trans (pr_mono fun y ⟨c, u, v⟩ => ?_) ((a.trans b).le.trans ?_); swap
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at u
    refine ⟨by rw [← u.2, h] at v; exact v, funext fun j => ?_⟩
    have := congrArg (·.getLsbD (32 + j)) u.1
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel_left, j.2, show 32 + j.1 < 64 by omega, Nat.le_add_right, decide_true, Bool.and_true] at this
    exact this.trans BitVec.getLsbD_zero
  · rw [pr_equiv E p]; refine (mul_le_mul (hp.trans d) k (pr_nonneg _) ((pr_nonneg _).trans (hp.trans d))).trans (le_of_eq (by field_simp))
theorem plc_pos (c : Par) (y j) : plc c y j = pos c.s.d (fun k => cw y (8 + k)) j := Fin.ext (Nat.eq_of_testBit_eq fun i => by
  simp only [plc, pos, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_ofBits, BitVec.testBit_toNat, add_comm i]; split <;> simp [*])
namespace Emb
variable {F : Type} [Field F] [CharP F 2] [Fintype F] (e : Emb F) (q : Fintype.card F = 2 ^ 128)
include q
theorem drawE {C κ : Type} [Fintype C] [Fintype κ] {g : ℕ} {δ ε : ℝ} {π : Cell → C} (f : κ → ℕ) (E : (κ → F) ≃ C) (h : ∀ y, π y = E fun x => e.el y (f x))
    (i : Function.Injective f) (l : ∀ x, f x < 16 ∧ f x ≠ 3) (g1 : g ≤ 32) (d : δ ≤ 2 ^ g * ε) : Draw ε δ fun y => if gr g y then some (π y) else none := by
  refine drawB (ι := κ × Fin 2 × Fin 64) (fun x => (⟨2 * f x.1 + x.2.1, by have := l x.1; omega⟩, x.2.2))
    (((Equiv.curry _ _ _).trans (.piCongrRight fun _ => (Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ => HiddenFolds.eb.symm).trans ((piFinTwoEquiv fun _ => K).trans (e.kE q))))).trans E) (fun y => (h y).trans (congrArg E (funext fun x => ?_)))
    (fun ⟨a, b, c⟩ ⟨a', b', c'⟩ z => ?_) (fun x z => by have := l x.1; have := congrArg Fin.val z; simp at this; omega) g1 d
  · exact congrArg e.k (Prod.ext (HiddenFolds.eb.symm_apply_apply _).symm (HiddenFolds.eb.symm_apply_apply _).symm)
  · simp only [Prod.mk.injEq, Fin.ext_iff] at z ⊢; exact ⟨i (by omega), by omega, z.2⟩
omit e in
theorem dd (g x : ℕ) {a : ℕ} (h : a ≤ 2 ^ g) : (a : ℝ) / Fintype.card F ≤ 2 ^ (x + g) * (1 / 2 ^ (128 + x)) := by
  rw [q, pow_add, pow_add, Nat.cast_pow, Nat.cast_ofNat]; refine le_trans (b := 2 ^ g / 2 ^ 128) (by gcongr; exact_mod_cast h) (le_of_eq (by field_simp))
theorem draw1 {g x a : ℕ} (n) (l : n < 3) (g1 : x + g ≤ 32) (h : a ≤ 2 ^ g) : Draw (1 / 2 ^ (128 + x)) ((a : ℝ) / Fintype.card F) fun y => if gr (x + g) y then some (e.el y n) else none :=
  e.drawE q (fun _ : Unit => n) (.funUnique _ _) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => by omega) g1 (dd q g x h)
attribute [local irreducible] Draw gr cw pr in
theorem row_ok {c : Par} (o : c.ok = true) (l : c.lay = true) (g x) : (e.row c g x).OK (1 / 2 ^ (128 + c.s.x)) := by
  have l := of_decide_eq_true l; have d := (Par.el o).1
  refine ⟨e.F3_ok (x.getD · 0) e.dK o (by positivity) (fun n u => ?_)
    ?_, e.C3_ok _ _ o q ?_ ?_, ⟨rfl, rfl⟩, rfl, d.2.2.2.2.2.2.2.2.2.2, e.F3_tau c (x.getD · 0) e.dK _ _, ?_, ?_⟩
  · exact e.draw1 q (x := c.s.x) (g := n) (a := 2 ^ n) 2 (by omega) (by omega) le_rfl
  · exact e.drawE q (fun i : Fin 8 => 4 + if i.1 < 6 then i.1 else i.1 + 1) (.refl _) (fun _ => rfl) (by decide) (by decide) (by omega) (dd q 3 c.s.x (a := 8) le_rfl)
  · have := e.drawE q (g := 0) (δ := 1 / 2 ^ (128 + c.s.x)) (ε := 1 / 2 ^ (128 + c.s.x)) (π := fun y (i : Fin (c.s.r + 1)) => (e.el y (4 + 2 * i), e.el y (4 + (2 * i + 1)))) (fun i : Fin (c.s.r + 1) × Fin 2 => 4 + (2 * i.1.1 + i.2.1))
      ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => piFinTwoEquiv fun _ => F)) (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ z => by simp only [Prod.mk.injEq, Fin.ext_iff] at z ⊢; omega) (fun i => by omega) (by omega) (by simp)
    simpa only [show ∀ y, gr 0 y from fun y => by unfold gr; simp, if_true] using this
  · let E : (Fin c.s.t × Fin c.s.d → Bool) → Fin c.s.t → Fin (2 ^ c.s.d) := fun x j => ⟨Nat.ofBits fun i => x (j, i), Nat.ofBits_lt_two_pow _⟩
    have bi : Function.Bijective E := ⟨fun x y z => funext fun ⟨j, i⟩ => by simpa [E] using congrArg (fun v => (v j).1.testBit i) z,
      fun v => ⟨fun x => (v x.1).1.testBit x.2, funext fun j => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v j).2))⟩⟩
    exact drawB (ι := Fin c.s.t × Fin c.s.d) (fun x => (⟨8 + x.1.1 / 4, by omega⟩, ⟨16 * (x.1.1 % 4) + x.2.1, by omega⟩)) (.ofBijective E bi) (fun y => funext fun j => by rw [plc_pos, Equiv.ofBijective_apply]; simp only [E, pos])
      (fun ⟨_, _⟩ ⟨_, _⟩ z => by simp only [Prod.mk.injEq, Fin.ext_iff] at z ⊢; omega) (fun x z => by have := congrArg Fin.val z; simp at this; omega) (by omega) le_rfl
  · simpa only [row, apply_ite (Option.map _), Option.map_some, Option.map_none] using e.draw1 q (g := 2) (x := c.s.x) (a := 2) 2 (by omega) (by omega) (by omega)
  · simpa only [row, apply_ite (Option.map _), Option.map_some, Option.map_none] using e.draw1 q (g := 2) (x := c.s.x) (a := 1) 0 (by omega) (by omega) (by omega)
#print axioms row_ok
end Emb
end CompiledCircuits.BlakeRowVerifier

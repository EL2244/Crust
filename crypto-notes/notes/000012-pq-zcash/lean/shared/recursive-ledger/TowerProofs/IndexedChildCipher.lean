import TowerProofs.PlainOracleStep
/-! The cipher under both hidden children: a step and its squeezes are one cell, whatever the tag. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.ChildLayoutSteps
open TowerField Rows
open BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
def cT (t : K) : D := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1b00000040#64⟩
def kd (t : K) : ℕ := t.toNat / 4294967296 % 16
def st (z : In) (t : K) : In := { z with ct := cT t }
def ix (t : K) : ℕ := t.toNat % 4294967296
def jx (t : K) : ℕ := t.toNat / 1099511627776 % 256
abbrev Cell := Fin 257 → Out
noncomputable instance : Fintype Cell := @Pi.instFintype _ _ (fun a b => instDecidableEqFin _ a b) _ _
def tx (t : K) : ℕ := t.toNat / 281474976710656
@[irreducible] def tq (x k b i : ℕ) : K := .ofNat 64 (i + 4294967296 * (k + 256 * b + 65536 * x))
noncomputable def own (z : In) : In × Fin 257 := if z.ct = cT (tq (tx z.ct.c) 2 (jx z.ct.c) (ix z.ct.c)) then (st z (tq (tx z.ct.c) 1 0 (ix z.ct.c)), ⟨jx z.ct.c + 1, by unfold jx; omega⟩) else (z, 0)
theorem ix_tq {x k b i} (h : k < 16 ∧ x < 65536 ∧ b < 256 ∧ i < 4294967296) : ix (tq x k b i) = i ∧ tx (tq x k b i) = x ∧ kd (tq x k b i) = k := by delta tq; rw [ix, tx, kd, BitVec.toNat_ofNat]; omega
theorem own_inj : Function.Injective own := Function.LeftInverse.injective (g := fun p => if p.2 = 0 then p.1 else st p.1 (tq (tx p.1.ct.c) 2 (p.2 - 1) (ix p.1.ct.c))) fun z => by
  unfold own; split
  · next h =>
    have u := ix_tq (x := tx z.ct.c) (k := 1) (b := 0) (i := ix z.ct.c) (by unfold ix tx; omega)
    dsimp only; rw [if_neg (by simp), show ix (st z _).ct.c = _ from u.1, show tx (st z _).ct.c = _ from u.2.1]; exact congrArg (fun c => { z with ct := c }) h.symm
  · rfl
noncomputable def bun : Bun ((D × D) ⊕ In × Fin 257) Out In 257 where
  pt z j := if h : ∃ p, own p = (z, j) then (.inl (eI h.choose).1, (eI h.choose).2) else (.inr (z, j), default)
  inj {z j z' j'} e := by
    split_ifs at e with h h' h' <;> replace e := Prod.mk.inj e
    · exact Prod.mk.inj (h.choose_spec.symm.trans ((congrArg own (eI.injective (Prod.ext (Sum.inl.inj e.1) e.2))).trans h'.choose_spec))
    · cases e.1
    · cases e.1
    · exact Prod.mk.inj (Sum.inr.inj e.1)
  Real k := k.isLeft
  own p := own (eI.symm (p.1.elim id fun _ => default, p.2))
  own_pt k x r := by
    cases k with
    | inr => cases r
    | inl k => have h : ∃ p, own p = own (eI.symm (k, x)) := ⟨_, rfl⟩; exact (dif_pos h).trans (congrArg (fun p => ((Sum.inl (eI p).1 : (D × D) ⊕ In × Fin 257), (eI p).2)) (own_inj h.choose_spec))
/-- The model: a uniform cipher on 512-bit states under 512-bit keys, asked both ways; a cell shows the cipher's values -/
theorem cell_own (ω z) : bun.cell ω (own z).1 (own z).2 = ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ := congrArg (fun p => ω p.1 p.2) (bun.own_pt (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ rfl)
/-- calls with their output blocks -/
def prim (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C ((own g.1).1, c) ∧ outp g.1.cv (c (own g.1).2) = g.2
end TowerProofs.ChildLayoutSteps

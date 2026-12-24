import BlockCiphers.ShortWitnesses.Summation.NodeOfStage

/-! The keys, positions, cells and words of a single node are given a common size bound (`Deal.Bounded`,
`Block.Bounded`). Bounds are proved for the lengths of shares and labels, and for the circuits that select a cell,
open the sealed entries and decode the shares (`Block.Small.deal`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

open Finset

namespace Deal

variable {lam s p a W Z : ℕ} {δ₀ δ₁ : ℝ} {D : Type} [Fintype D] {B : Deal lam D s δ₀ δ₁}

/-- A common bound Z for keys, positions, cells and words. -/
structure Bounded (B : Deal lam D s δ₀ δ₁) (Z : ℕ) : Prop where
  two_le : 2 ≤ Z
  key : lam ≤ Z
  card_Θ : Fintype.card B.Θ ≤ Z
  card_cell : Fintype.card B.Cell ≤ Z
  len_cell : len B.Cell ≤ Z
  card_Wd : Fintype.card B.Wd ≤ Z

theorem Small.mono {W' : ℕ} (h : B.Small p a W) (hW : W ≤ W') : B.Small p a W' :=
  ⟨h.card_Θ, h.cells, h.card_Lt.trans hW, h.len_Sh.trans hW, h.len_Pb.trans hW, h.dec_circ.mono hW⟩

theorem card_cell_le (h : 2 ^ (len B.Fs + 1) ≤ a) : Fintype.card B.Cell ≤ a :=
  card_le_two_pow_len.trans (le_of_eq_of_le (by simp [add_comm]) h)

theorem bounded (hΘ : Fintype.card B.Θ ≤ Z) (cells : 2 ^ (len B.Fs + 1) ≤ Z) (hLt : Fintype.card B.Lt < Z)
    (key : lam ≤ Z) : B.Bounded Z :=
  ⟨(Nat.le_self_pow (Nat.succ_ne_zero _) 2).trans cells, key, hΘ, card_cell_le cells,
    by simpa [add_comm] using Nat.lt_two_pow_self.le.trans cells, Fintype.card_option.trans_le hLt⟩

theorem Bounded.card_Lt (h : Bounded B Z) : Fintype.card B.Lt ≤ Z :=
  (Fintype.card_le_of_injective some (Option.some_injective _)).trans h.card_Wd

theorem Bounded.hasCirc_cell (h : Bounded B Z) (θ : B.Θ) : HasCirc (B.cell · θ) (Z * (Z + 1)) := by
  have := B.restr_affine
  have affine : IsAffine (B.cell · θ) := by unfold cell word; fun_prop
  refine affine.hasCirc.mono ?_
  rw [len_fun, len_F2, mul_one]
  gcongr
  exacts [h.len_cell, h.card_Wd]

theorem hasCirc_unsealEntries : HasCirc B.unsealEntries (Fintype.card B.Wd * (18 * lam + 8)) := by
  have one (l : B.Lt) : HasCirc (fun p : B.Sealed × (B.Wd → F2) × (B.Lt → Key lam × Key lam) =>
      p.1 (1 + p.2.1 none, l, p.2.1 (some l)) + p.2.2 l) (18 * lam + 8) := by
    refine ((HasCirc.cases (α := B.Sealed × (B.Wd → F2) × (B.Lt → Key lam × Key lam)) (s := 0) (t := 0)
      (a := fun p => (p.2.1 none, p.2.1 (some l))) (f := fun w p => p.1 (1 + w.1, l, w.2))
      (IsProj.hasCirc (by fun_prop)) fun w => IsProj.hasCirc (by fun_prop)).add
      (IsProj.hasCirc (s := 0) (f := fun p => p.2.2 l) (by fun_prop))).mono ?_
    simp
    omega
  refine HasCirc.pi_const fun o => ?_
  cases o with
  | none => exact IsProj.id.fst.comp_circ (one _)
  | some l => exact IsProj.id.snd.comp_circ (one l)

end Deal

namespace Block

variable {lam s p p' a a' e W W' Z : ℕ} {ε : ℝ} {D : Type} [Fintype D] {B : Block lam D s ε}

/-- A common bound Z for the sizes of a block. -/
structure Bounded (B : Block lam D s ε) (Z : ℕ) : Prop extends B.deal.Bounded Z where
  card_enc : Fintype.card (B.Lt × B.En) ≤ Z
  card_U : 2 * Fintype.card B.U ≤ Z
  basic_circ : HasCirc B.basic Z

namespace Small

variable (h : B.Small p a e W)
include h

theorem mono (hp : p ≤ p') (ha : a ≤ a') (hW : W ≤ W') : B.Small p' a' e W' :=
  ⟨h.card_Θ.trans hp, h.cells.trans ha, h.card_enc, h.card_Lt, h.len_share.trans hW, h.basic_circ.mono hW,
    fun q => (h.dec_circ q).mono hW⟩

theorem one_le : 1 ≤ p := Fintype.card_pos.trans_le h.card_Θ

theorem two_le : 2 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) 2).trans h.cells

theorem le_mul : a ≤ e * a := Nat.le_mul_of_pos_left a (Fintype.card_pos.trans_le h.card_Lt)

theorem card_Wd : Fintype.card B.Wd ≤ e + 1 := by simpa using h.card_Lt

theorem card_bits : Fintype.card (B.Lt × B.En) ≤ e := (Fintype.card_prod ..).trans_le h.card_enc

theorem card_cell : Fintype.card B.Cell ≤ a := Deal.card_cell_le h.cells

theorem len_sealed : len B.deal.Sealed ≤ 8 * e * lam := by
  have := Nat.mul_le_mul_right lam h.card_Lt
  simp only [len_fun, len_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin, len_F2]
  nlinarith

theorem len_Share : len B.Share ≤ W :=
  calc len B.Share = 2 * (Fintype.card B.Lt * Fintype.card B.En) * Fintype.card B.U * 1 := by
        simp only [len_fun, len_F2, Fintype.card_prod, ZMod.card]
        ring
    _ ≤ W := le_trans (by have := h.card_enc; gcongr <;> omega) h.len_share

theorem len_Labels : len B.Labels ≤ W :=
  calc len B.Labels = 2 * 1 * Fintype.card B.U * (lam + 1) := by
        simp only [len_fun, len_prod, len_F2, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        ring
    _ ≤ W := le_trans (by gcongr <;> omega) h.len_share

/-- A circuit computing the keys of the literals of a word from the bits of the encodings. -/
theorem hasCirc_keys : HasCirc (fun (p : (B.Lt → F2) × (B.Lt × B.En → F2)) l => B.dec (l, p.1 l) fun e => p.2 (l, e))
    (e * (2 * W + 8 * lam + 2)) := by
  refine (HasCirc.pi_const fun l => (HasCirc.cases (α := (B.Lt → F2) × (B.Lt × B.En → F2)) (t := 0)
    (a := fun p => p.1 l) (f := fun b p => B.dec (l, b) fun e => p.2 (l, e)) (IsProj.hasCirc (by fun_prop))
    fun b => (h.dec_circ (l, b)).comp_proj (by fun_prop))).mono (Nat.mul_le_mul h.card_Lt ?_)
  simp
  omega

theorem hasCirc_unsealEntries : HasCirc B.unsealEntries ((e + 1) * (2 * W + 40 * lam + 10)) := by
  refine (Deal.hasCirc_unsealEntries.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk (h.hasCirc_keys.comp_proj
      (f := fun p : B.deal.Sealed × (B.Wd → F2) × (B.Lt × B.En → F2) => (fun l => p.2.1 (some l), p.2.2))
      (by fun_prop))))).mono ?_
  nlinarith [Nat.mul_le_mul_right (18 * lam + 8) h.card_Wd, Nat.zero_le (e * lam)]

theorem bounded (hp : p ≤ Z) (ha : a ≤ Z) (hW : W ≤ Z) : Bounded B Z := by
  have share {x y z : ℕ} (hx : x ≤ e + 1) (hy : y ≤ Fintype.card B.U + 1) (hz : z ≤ lam + 1) : 2 * x * y * z ≤ Z :=
    le_trans (by gcongr) (h.len_share.trans hW)
  have he := share le_rfl (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  have hU := share (Nat.le_add_left 1 _) le_rfl (Nat.le_add_left 1 _)
  have hl := share (Nat.le_add_left 1 _) (Nat.le_add_left 1 _) le_rfl
  have := h.card_bits
  exact ⟨Deal.bounded (h.card_Θ.trans hp) (h.cells.trans ha) (h.card_Lt.trans_lt (by omega)) (by omega), by omega,
    by omega, h.basic_circ.mono hW⟩

/-- Size bounds for the shares, ignoring their internal structure. -/
theorem deal (hp : p ≤ Z) (ha : a ≤ Z) (hW : W ≤ Z) (he : e ≤ Z) : B.deal.Small p a (16 * Z ^ 4) := by
  have b := h.bounded hp ha hW
  have two := b.two_le
  have le : Z ≤ 16 * Z ^ 4 := (Nat.le_self_pow four_ne_zero Z).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨h.card_Θ, h.cells, b.card_Lt.trans le, (h.len_Share.trans hW).trans le, by simp, ?_⟩
  let In := (B.Lt → F2) × (B.Θ → B.Share) × (Empty → F2)
  have term (θ : B.Θ) (j : B.Lt × B.En) := HasCirc.sum univ fun (u : B.U) _ =>
    ((IsProj.apply u).comp_circ (b.basic_circ.comp_proj (f := fun q : In => q.1) (by unfold In; fun_prop))).mul
      (HasCirc.lookup (T := fun (q : In) b => q.2.1 θ ((j.1, b), j.2) u) (a := fun q => q.1 j.1)
        (IsProj.hasCirc (s := 0) (by unfold In; fun_prop)) (IsProj.hasCirc (s := 0) (by unfold In; fun_prop)))
  have sums := HasCirc.pi_const fun j => HasCirc.sum univ fun θ _ => term θ j
  refine (h.hasCirc_keys.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk sums)).mono ?_
  simp only [len_F2, ZMod.card, card_univ, zero_add]
  calc _ ≤ Z * (2 * Z + 8 * Z + 2) + Z * (Z * (Z * (Z + 2 * (1 + 2 * 1) + 1 + 1) + 1)) := by
        gcongr
        exacts [b.key, b.card_enc, b.card_Θ, (Nat.le_mul_of_pos_left _ two_pos).trans b.card_U]
    _ ≤ _ := by
        nlinarith [Nat.mul_le_mul_right (Z ^ 3) two, Nat.mul_le_mul_right (Z ^ 2) two, Nat.mul_le_mul_right Z two]

end Small

end Block

end Pke.Kdm

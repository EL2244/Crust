import BlockCiphers.ShortWitnesses.KeysWithoutSampler.LastSummationStage
import BlockCiphers.ShortWitnesses.Summation.SizeOfNode

/-! The last stage of a summation scheme (`Release`) satisfies explicit bounds on its output, its opening circuit
and its numbers of calls and queries (`Bounded.small_releaseH`). Given garbling, such a stage therefore exists for
all small shares (`topH`), in particular for the shares of a block (`exists_topH`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm.Deal

open Finset

section Sizes

variable {lam s p a W Z S H g t : ℕ} {ε δ δ₀ δ₁ : ℝ} {D : Type} [Fintype D] {B : Deal lam D s δ₀ δ₁}

variable (h : Bounded B Z)
include h

theorem Bounded.hasCirc_keyEntriesH : HasCirc B.keyEntries (10 * Z ^ 3) := by
  have := HasCirc.pi_const (f := B.keyEntries) fun θ =>
    (HasCirc.lookup (T := fun q : B.KeyTables × (B.Wd → F2) => (q.1 θ).1) (IsProj.hasCirc (s := 0) (by fun_prop))
      ((h.hasCirc_cell θ).comp_proj IsProj.id.snd)).share (HasCirc.pi_const fun i =>
        HasCirc.lookup (T := fun q : (B.KeyTables × (B.Wd → F2)) × Key lam => (q.1.1 θ).2 i) (a := fun q => q.2 i)
          (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)))
  refine this.mono ?_
  have := h.two_le
  simp only [len_fun, len_F2, Fintype.card_fin, ZMod.card, mul_one, zero_add]
  calc _ ≤ Z * (Z * (Z + Z) + Z * (Z + 2 * Z) + Z * (2 * (1 + 2 * Z))) := by
        gcongr <;> first | omega | exact h.card_Θ | exact h.card_cell | exact h.len_cell | exact h.key
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (Z * Z) this]

theorem Bounded.hasCirc_nodeEntriesH (hPb : len B.Pb ≤ Z) (hdec : HasCirc B.dec Z) :
    HasCirc (TopH.nodeEntries (B := B)) (22 * Z ^ 4) := by
  let In := (B.Sealed × (F2 → B.Pb)) × (B.Wd → F2) × (B.Θ → B.Sh)
  have pub := HasCirc.lookup (T := fun (q : In) b => q.1.2 (1 + b)) (a := fun q => q.2.1 none)
    (IsProj.hasCirc (s := 0) (by unfold In; fun_prop)) (IsProj.hasCirc (s := 0) (by unfold In; fun_prop))
  have keys := hdec.comp ((IsProj.hasCirc (s := 0) (f := fun q : In => B.word q.2.1)
    (by unfold In word; fun_prop)).prodMk ((IsProj.id.snd.snd.hasCirc (s := 0)).prodMk pub))
  refine (hasCirc_unsealEntries.comp ((IsProj.id.fst.fst.hasCirc (s := 0)).prodMk
    ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk keys))).mono ?_
  have := h.two_le
  simp only [len_F2, ZMod.card, zero_add]
  calc _ ≤ Z * (18 * Z + 8) + (Z + 2 * (1 + 2 * Z)) := by gcongr; exacts [h.card_Wd, h.key]
    _ ≤ _ := by
        nlinarith [Nat.mul_le_mul_right (Z ^ 3) this, Nat.mul_le_mul_right (Z ^ 2) this, Nat.mul_le_mul_right Z this]

variable {Pt K : Str} {σ : LockSig lam Pt K B.Sh} {Gb : GarblingH B.keyEntries s δ H} {mask : Key lam → σ.T}
  {pad : Key lam → TopH.Pad Gb}

theorem Bounded.hasCirc_openedH (ha : Fintype.card B.Cell ≤ a) (hσ : σ.Small S (S * t) g)
    (hmask : LocalCirc mask t) :
    HasCirc (TopH.opened σ Gb mask) (Fintype.card B.Θ * (6 * Z ^ 2 + (4 * a * S + 2 * (S * t) + S))) := by
  refine HasCirc.pi_const (δ := fun _ => B.Sh × (σ.X.X → Key lam)) fun θ => ?_
  have cell := (h.hasCirc_cell θ).comp_proj (f := fun (q : TopH.Input σ Gb) o => q.2.2.1 (.inl o)) (by fun_prop)
  have env := HasCirc.lookup (T := fun (q : TopH.Input σ Gb) c => q.1 (θ, c)) (IsProj.hasCirc (s := 0) (by fun_prop))
    cell
  have str := HasCirc.lookup (T := fun q : TopH.Input σ Gb => q.2.1.2.2 θ) (IsProj.hasCirc (s := 0) (by fun_prop)) cell
  have unmask := str.add (hmask.hasCirc.comp_proj (f := fun q i => q.2.2.1 (.inr ⟨θ, .inl i⟩)) (by fun_prop))
  refine (hσ.op_circ.comp (env.prodMk (unmask.prodMk (IsProj.hasCirc (s := 0) (by fun_prop))))).mono ?_
  have := h.two_le
  have look {n : ℕ} (hn : n ≤ S) : Fintype.card B.Cell * (len B.Cell + 2 * n) ≤ Z * Z + a * (2 * S) := by
    rw [mul_add]
    gcongr
    exacts [h.card_cell, h.len_cell]
  have := Nat.mul_le_mul_right t hσ.len_T
  nlinarith [look hσ.len_T, look hσ.len_Env, hσ.len_T]

theorem Bounded.hasCirc_entriesH (ha : Fintype.card B.Cell ≤ a) (hσ : σ.Small S (S * t) g)
    (hmask : LocalCirc mask t) (hpad : LocalCirc pad t) (hH : H ≤ Z) (ht : t ≤ Z) (hPb : len B.Pb ≤ Z)
    (hdec : HasCirc B.dec Z) :
    HasCirc (TopH.entries σ Gb mask pad) (32 * Z ^ 4 + Fintype.card B.Θ * (4 * a * S + 2 * (S * t) + S)) := by
  -- in order: the opened locks, the pads of the entries of the node, the garbled circuit
  let Opened := B.Θ → B.Sh × (σ.X.X → Key lam)
  have act := (HasCirc.pi_const (f := fun (G : B.Wd → Key lam) o => pad (G o)) fun o =>
      hpad.hasCirc.comp_proj (IsProj.apply o)).comp
    ((h.hasCirc_nodeEntriesH hPb hdec).comp_proj
      (f := fun q : TopH.Input σ Gb × Opened => (q.1.2.1.1, fun o => q.1.2.2.1 (.inl o), fun θ => (q.2 θ).1))
      (by fun_prop))
  have ev := (Gb.ev_circ.comp_proj (f := fun q : (TopH.Input σ Gb × Opened) × (B.Wd → TopH.Pad Gb) =>
    (fun o => q.1.1.2.2.1 (.inl o), fun o => (q.2 o).2, q.1.1.2.1.2.1.1)) (by fun_prop)).add
    (IsProj.hasCirc (s := 0) (f := fun q => q.1.1.2.1.2.1.2) (by fun_prop))
  have last : IsProj fun q : ((TopH.Input σ Gb × Opened) × (B.Wd → TopH.Pad Gb)) × (B.Θ → Fin lam → Key lam) =>
      (Sum.elim (fun o => (q.1.2 o).1) fun c => Sum.elim (q.2 c.1) (q.1.1.2 c.1).2 c.2 :
        (TopH.Coords σ).X → Key lam) := by
    refine .sumElim (by fun_prop) (.pi fun ⟨θ, c⟩ => ?_)
    cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine ((h.hasCirc_openedH ha hσ hmask).share (act.share (ev.share (last.hasCirc (s := 0))))).mono ?_
  have := h.two_le
  have pads : Fintype.card B.Wd * (len (TopH.Pad Gb) * t) ≤ Z * ((Z + Z) * Z) := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    gcongr
    exacts [h.card_Wd, h.key, Gb.len_Pd.trans hH]
  have out : len (Str.of (B.Θ → Fin lam → Key lam)) ≤ Z * (Z * Z) := by
    simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
    gcongr
    exacts [h.card_Θ, h.key, h.key]
  have := Nat.mul_le_mul_right (6 * Z ^ 2) h.card_Θ
  nlinarith [Nat.mul_le_mul_right (Z ^ 3) h.two_le, Nat.le_self_pow (show 4 ≠ 0 by decide) Z]

theorem Bounded.pow_fourH : 8 * Z ≤ Z ^ 4 ∧ 4 * (Z * Z) ≤ Z ^ 4 ∧ 2 * (Z * (Z * Z)) ≤ Z ^ 4 := by
  have h2 : 2 * Z ≤ Z * Z := Nat.mul_le_mul_right Z h.two_le
  have h3 : 2 * (Z * Z) ≤ Z * (Z * Z) := Nat.mul_le_mul_right _ h.two_le
  have h4 : 2 * (Z * (Z * Z)) ≤ Z ^ 4 := (Nat.mul_le_mul_right _ h.two_le).trans_eq (by ring)
  omega

theorem Bounded.le_pow_sevenH (ht : t ≤ Z) : 10 * Z ^ 3 + len B.KeyTables + Fintype.card B.Wd +
    len (Str.of (B.Θ → Fin lam → Key lam)) + lam + t ≤ Z ^ 7 := by
  refine le_pow_add (l := 3) 4 h.two_le ?_
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, ZMod.card, mul_one]
  calc _ ≤ 10 * Z ^ 3 + Z * (Z * Z + Z * (2 * Z)) + Z + Z * (Z * Z) + Z + Z := by
        gcongr <;> first | exact h.card_Θ | exact h.card_cell | exact h.card_Wd | exact h.key
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right Z (Nat.mul_le_mul h.two_le h.two_le)]

theorem Bounded.small_releaseH {G : ℕ} {Ωm Ωk : Type} [Finite Ωm] [Nonempty Ωm] [Finite Ωk] [Nonempty Ωk]
    {dm : Ωm → Key lam} {dk : Ωk → Key lam} (hB : B.Small p a Z) (hσ : σ.Small S (S * t) g)
    (hmask : Pseudorandom s ε fun ω => mask (dm ω)) (hpad : Pseudorandom s ε fun ω => pad (dk ω)) (cmask : LocalCirc mask t) (cpad : LocalCirc pad t)
    (hH : H ≤ Z) (ht₁ : 1 ≤ t) (ht : t ≤ Z) (hG : 32 * Z ^ 4 ≤ G) {δ' : ℝ} (hδ) :
    (TopH.release σ Gb hmask hpad (δ' := δ') hδ).Small (8 * p * a * (S + G) * t) (p * g) := by
  have hΘ := hB.card_Θ
  have hp : 1 ≤ p := Fintype.card_pos.trans_le hΘ
  have ha : 2 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) 2).trans hB.cells
  have hC := card_cell_le hB.cells
  have big {x y z : ℕ} (hx : x ≤ G) (hy : y ≤ p * z) (hz : z ≤ 8 * (a * S * t)) : x + y ≤ 8 * p * a * (S + G) * t :=
    calc x + y ≤ 1 * 1 * 1 * G * 1 + p * z := by omega
      _ ≤ 8 * p * a * G * t + p * (8 * (a * S * t)) := by gcongr <;> omega
      _ = _ := by ring
  have hS : 2 * S ≤ a * S ∧ a * S ≤ a * S * t ∧ 2 * (S * t) ≤ a * S * t :=
    ⟨by gcongr, Nat.le_mul_of_pos_right _ ht₁, by rw [mul_assoc]; gcongr⟩
  have := h.pow_fourH
  have hl := h.key
  have hWd := h.card_Wd
  refine ⟨(Fintype.card_prod ..).trans_le (big (x := _ * _) (y := 0) (z := 0) ?_ le_rfl (Nat.zero_le _)), ?_, ?_,
    (h.hasCirc_entriesH hC hσ cmask cpad hH ht hB.len_Pb hB.dec_circ).mono (big hG (Nat.mul_le_mul_right _ hΘ) ?_), ?_⟩
  · exact (Nat.mul_le_mul h.card_Θ h.card_cell).trans (by omega)
  · change len (TopH.Out σ Gb) ≤ _
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, Fintype.card_prod, ZMod.card, mul_one, ← add_assoc]
    refine big ?_ (Nat.mul_le_mul hΘ (Nat.mul_le_mul hC hσ.len_T)) (by omega)
    calc _ ≤ 2 * (Z * 2) * (Z + Z) + 2 * Z + Z + Z * (Z * Z) := by
          gcongr
          exacts [h.card_Lt, hB.len_Pb, Gb.len_R.trans hH, h.card_Θ]
      _ = 8 * (Z * Z) + 3 * Z + Z * (Z * Z) := by ring
      _ ≤ G := by omega
  · change Fintype.card (B.Wd ⊕ Σ _ : B.Θ, Fin lam ⊕ σ.X.X) ≤ _
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
    rw [mul_add, ← add_assoc]
    have := Nat.mul_le_mul h.card_Θ hl
    exact big (by omega) (Nat.mul_le_mul hΘ hσ.card_X) (by omega)
  · rw [mul_assoc 4]
    omega
  · change Fintype.card (Σ _ : B.Θ, σ.Q.Q) ≤ _
    simpa using Nat.mul_le_mul hΘ hσ.card_Q

end Sizes

theorem _root_.Pke.Kdm.topH (hg : GarbleStatementH) : TopStatementH := by
  obtain ⟨c, garble⟩ := hg
  refine ⟨(7 * c + 1) * 9, fun {lam s M t ε δ₀ δ₁} sec D _ B p a W hB Pt K σ S g G hσ hG hGM hSM => ?_⟩
  -- X is a bound for the shares, and Z covers the garbling as well
  obtain ⟨X, hX⟩ : ∃ X, X = W + lam + t + p + a := ⟨_, rfl⟩
  have two := sec.two_le
  have bound {Z : ℕ} (hZ : X ≤ Z) : B.Bounded Z :=
    bounded (hB.card_Θ.trans (by omega)) (hB.cells.trans (by omega)) (hB.card_Lt.trans_lt (by omega)) (by omega)
  have bX := bound le_rfl
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X ^ (7 * c + 1) := ⟨_, rfl⟩
  have hXZ : X ≤ Z := hZ ▸ Nat.le_self_pow (by omega) X
  have bZ := bound hXZ
  rw [← hX, pow_mul, ← hZ] at hG
  replace hG : 32 * Z ^ 4 ≤ G := (le_pow_add 5 bZ.two_le le_rfl).trans hG
  obtain ⟨H, hH⟩ : ∃ H, H = (X ^ 7) ^ c := ⟨_, rfl⟩
  have hHZ : H ≤ Z := by
    rw [hH, hZ, ← pow_mul]
    exact Nat.pow_le_pow_right (Nat.le_of_succ_le bX.two_le) (Nat.le_succ _)
  have := bZ.pow_fourH
  have := bZ.key
  obtain ⟨Gb⟩ := hH ▸ garble sec B.keyEntries bX.hasCirc_keyEntriesH (bX.le_pow_sevenH (by omega)) (by omega)
  obtain ⟨_, _, _, _, mask, hmask, cmask⟩ := sec.pads σ.T (hσ.len_T.trans hSM)
  obtain ⟨_, _, _, _, pad, hpad, cpad⟩ := sec.pads (TopH.Pad Gb) (by
    have := Gb.len_Pd
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    omega)
  have error : Fintype.card B.Wd + (H + Fintype.card B.Θ * Fintype.card B.Cell) ≤ G := by
    have := Nat.mul_le_mul bZ.card_Θ bZ.card_cell
    have := bZ.card_Wd
    have := bZ.two_le
    omega
  refine ⟨TopH.release σ Gb hmask hpad (le_trans (le_of_eq ?_)
    (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 error) sec.nonneg) _)),
    (Fintype.card_prod ..).trans_le (Nat.mul_le_mul hB.card_Θ (card_cell_le hB.cells)),
    bZ.small_releaseH (hB.mono (by omega)) hσ hmask hpad cmask cpad hHZ sec.one_le (by omega) hG _⟩
  push_cast
  ring

end Pke.Kdm.Deal

namespace Pke.Kdm.Block

/-- The last stage, applied to the shares of a block. -/
theorem exists_topH (hg : GarbleStatementH) :
    ∃ c, ∀ {lam s M t : ℕ} {ε : ℝ}, SecH lam s ε M t → ∀ {D : Type} [Fintype D] (B : Block lam D s ε)
    {p a e W : ℕ}, B.Small p a e W → ∀ {Pt K : Str} (σ : LockSig lam Pt K (.of B.Share)) {S g G : ℕ},
    σ.Small S (S * t) g → (W + t + p + e * a) ^ c ≤ G → G ≤ M → S ≤ M →
    ∃ R : Release σ D s (G * ε), Fintype.card R.Call ≤ p * a ∧ R.Small (8 * p * a * (S + G) * t) (p * g) := by
  obtain ⟨c, top⟩ := topH hg
  refine ⟨9 * c + 3, fun {lam s M t ε} sec D _ B p a e W hB Pt K σ S g G hσ hG hGM hSM => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = W + t + p + e * a := ⟨_, rfl⟩
  have haX := hB.le_mul
  have heX := Nat.mul_le_mul_left e hB.two_le
  have bX := hB.bounded (Z := X) (by omega) (by omega) (by omega)
  have two := bX.two_le
  have key := bX.key
  have four : X ≤ X ^ 4 := Nat.le_self_pow four_ne_zero X
  have size : (16 * X ^ 4 + lam + t + p + a) ^ c ≤ X ^ (9 * c) :=
    pow_le_pow_mul (le_pow_add (l := 4) 5 two (by omega)) c
  have room : X ^ (9 * c) + 4 ≤ G :=
    (le_pow_add (l := 9 * c) 3 two (by have := Nat.one_le_pow (9 * c) X (by omega); omega)).trans (hX ▸ hG)
  obtain ⟨R, hC, hR⟩ := top sec B.deal (hB.deal (Z := X) (by omega) (by omega) (by omega) (by omega)) σ hσ size
    (by omega) hSM
  have error : ((X ^ (9 * c) : ℕ) : ℝ) + 4 ≤ G := by exact_mod_cast room
  exact ⟨R.weaken (by nlinarith [sec.nonneg]), hC, (hR.mono (by gcongr; omega) le_rfl).weaken _⟩

end Pke.Kdm.Block

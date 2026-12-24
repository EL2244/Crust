import Join.KitSystem
import Join.ApprovalLeaf
/-! The approval leaf (three coins) as a kind of Kit. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
variable (S : Car) (B L : Type) [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L]
structure Ap extends ApprovalProof.Three S.Hd S.Port S.Msg S.Sym S.Chal B L where
  wit : S.Hd → (D → I → B) → S.Wit
  er : ℕ
variable {S B L}
noncomputable abbrev Ap.lf (Z : Ap S B L) : Lf S :=
  ⟨2, Z.l, Z.A, Z.er, Z.pos, ApprovalProof.Three.acc Z.toThree, ApprovalProof.Three.bad Z.toThree, fun hd ps _ _ => Z.wit hd (ApprovalProof.Three.dec Z.toThree ps)⟩
namespace Kit
structure ApprOK (R : Kit S) (id : S.Ty) (Z : Ap S B L) : Prop where
  kind : R.kind id = .inl Z.lf
  sound : Z.Sound (R.ε id)
  coins : Z.Coins (R.law id)
  t0 : 0 < Z.l
  ix : Set.InjOn Z.ix (univ.map Z.pt : Finset B) ∧ ∀ z, Z.ix (Z.pt z) < R.ℓ id
  e : Z.d + 1 + 2 * Z.er ≤ Z.A
  wb : 1 + (Z.A : ℝ) / (Z.er + 1) ≤ R.wb
  /-- tables: solutions of gates and claims give witnesses -/
  rows : ∀ hd q w, (Z.n hd q).Wit w → R.Rel id hd q (Z.wit hd w)
variable {R : Kit S} {id : S.Ty} {Z : Ap S B L} (h : R.ApprOK id Z)
include h
theorem ApprOK.three : ApprovalProof.Three.Leaf (S := R.sys) Z.toThree id Z.wit where
  sound := h.sound
  last := by simp only [h.kind, Sum.elim_inl]
  coins := h.coins
  bad p c L e := by subst e; simp only [h.kind, Sum.elim_inl]
  V p nv ρ e v := by subst e; simpa only [h.kind, Sum.elim_inl] using v.2
  ix := h.ix.1
  pos := by simp only [h.kind, Sum.elim_inl]
  v := by simpa only [h.kind, Sum.elim_inl, true_and] using h.e
  Dec _ _ _ _ _ := by simp only [h.kind, Sum.elim_inl]
  EQ := h.rows
theorem ApprOK.ty : R.TyOK id where
  last := by simp [h.kind]
  pos ρ := by
    simp only [h.kind, Sum.elim_inl]
    exact ⟨Z.pos_ne h.t0 ρ, image_subset_iff.mpr fun _ _ => mem_range.mpr (h.ix.2 _), Z.pos_card ρ⟩
  loc r b f f' e p a := by
    subst e
    have := a.2
    refine ⟨a.1, ?_⟩
    simp only [rpos, Rec.pre, h.kind, Sum.elim_inl] at this p ⊢
    exact ApprovalProof.Three.acc_local _ p this
  small := ApprovalProof.Three.small h.three
  ε0 := h.sound.ε0
  ev := by have := h.e; simp only [h.kind, Sum.elim_inl]; omega
  leaf _ := ⟨by simpa only [h.kind, Sum.elim_inl] using h.wb, ApprovalProof.Three.cov h.three, ApprovalProof.Three.hasL h.three⟩
  node n := absurd (by simp [leaf, h.kind]) n
end Kit
end LoggedLedger

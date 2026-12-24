import Join.CheckHashLinear
/-! A laid-out slot: bit solutions have words whose slices pass Check, and conversely. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine.Car
variable {B K Cp J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype Cp] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] {S : CompiledLine.Sys} {Z : Sponge B K Cp} (Y : Bytes S Z)
variable (N : Sys F2 B K J I A1 A2 T2 E σ Q) (ts : List S.Ty) (Φ : List S.Rec → (Fin ts.length → S.Port) → Prop)
/-- The children of a slot, of types ts; a predicate Φ, affine in their ports; the one test for all. -/
structure Kin where
  lay : ∀ j : Fin ts.length, Lay Y ts[j]
  ver : ∀ j, (lay j).Ver (gates N)
  r0 : S.Rec
  Cφ : Type
  [fφ : Fintype Cφ]
  aφ : List S.Rec → Cφ → Af B K (Σ j, (lay j).Xs)
  hφ : ∀ l d, (∀ e, (aφ l e).ev d = 0) ↔
    Φ l fun j => (lay j).port (l.getD j r0) fun x => d ⟨j, .inl (.inl x)⟩
attribute [instance] Kin.fφ
variable {Y N ts Φ} in
noncomputable def Kin.all (k : Kin Y N ts Φ) :=
  (HL.all (fun j => (k.ver j).hl) fun (l : List S.Rec) j => l.getD j k.r0).also k.aφ (G := fun l b => Φ l fun j => (b j).y)
    fun l d _ _ => k.hφ l d
/-- With the wide rows that vectors share, and padding. -/
structure Kids extends Kin Y N ts Φ where
  W : Type
  [fW : Fintype W]
  π : toKin.all.t.Ve → W
  sel : W → Fin N.k → toKin.all.t.Ve
  own : ∀ r e w j, toKin.all.t.g r e w j ≠ 0 → ∀ v v', (∀ n, sel (π w) n = w → v n = v' n) → gates N j v = gates N j v'
  idle : ℕ × ℕ × ℕ
attribute [instance] Kids.fW
variable {Y N ts Φ} in
noncomputable def Kids.hl (k : Kids Y N ts Φ) := (k.all.merge k.π k.sel k.own).pad k.idle
variable (c : Fin N.cb) (Γ : List S.Rec → N.Gam) (slice : List S.Rec → ℕ → (A1 → T2 → K) → S.Body)
/-- The gates hold the permutation, the shape fits, and co, U, Γ and the slices are those of the layout. -/
structure Slot extends Kids Y N ts Φ where
  (H Rr Ep JK Sp : Type)
  [fH : Fintype H] [fR : Fintype Rr] [fE : Fintype Ep] [fJ : Fintype JK] [fS : Fintype Sp]
  hw : H → Fin Z.R → K
  holds : Holds N Z.p hw Rr Ep
  fits : Fits toKids.hl.Ca toKids.hl.test.Bf toKids.hl.test.Ve toKids.hl.test.Cn holds c JK Sp
  x0 : toKids.hl.Ca
  co : N.co c = fits.co
  U : N.U c = fits.U (toKids.hl.sh x0)
  Γ_eq : ∀ l, Γ l = fits.Γ (toKids.hl.sh x0) (toKids.hl.test.coef H l)
  slice_eq : ∀ l (j : Fin _) Ω, slice l j Ω = toKids.hl.slice fits x0 l Ω j
attribute [instance] Slot.fH Slot.fR Slot.fE Slot.fJ Slot.fS

variable {Y N ts Φ c Γ slice} (s : Slot Y N ts Φ c Γ slice) (ok : N.OK) (tr : N.tr = Algebra.trace F2 B) {l : List S.Rec}
  (ad : l.map (·.id) = ts)
include ad in
theorem Slot.dom (j : Fin ts.length) : l[j.1]? = some (l.getD j s.r0) ∧ (l.getD j s.r0).id = ts[j] := by
  have lt : j.1 < l.length := by simpa [← ad] using j.2
  simp [List.getElem?_eq_getElem lt, ← ad]
include ok tr ad
include s in
theorem Slot.sound {W} (h : N.Eqs W c (Γ l) 0) : (∀ j r, l[j]? = some r → S.Check r (slice l j (N.word W c))) ∧
    Φ l fun j => (slice l j (N.word W c)).y := by
  rw [s.Γ_eq] at h
  obtain ⟨a, b⟩ := (s.hl.closure s.fits s.x0 ok tr s.co s.U fun j => (s.dom ad j).2).1 W h
  refine ⟨fun j r hj => ?_, by simpa only [s.slice_eq] using b⟩
  have lt : j < ts.length := by simpa [← ad] using (List.getElem?_eq_some_iff.mp hj).1
  have := (a ⟨j, lt⟩).2
  rwa [← s.slice_eq, ← Option.some.inj (hj.symm.trans (s.dom ad ⟨j, lt⟩).1)] at this
/-- Bodies in format that pass Check and Φ, at places in range, give bit rows that solve the slot, whatever the other rows. -/
theorem Slot.complete (b : Fin ts.length → S.Body) (hΦ : Φ l fun j => (b j).y)
    (hb : ∀ j r, l[j.1]? = some r → (s.lay j).Range r ∧ S.Check r (b j) ∧ ∃ u ys, (s.lay j).Shows r u ys (b j)) :
    ∃ W0 : _ → Fin N.k → F2, ∀ W, (∀ x, W (s.fits.pr x) = W0 x) → N.Eqs W c (Γ l) 0 := by
  have := fun j => let ⟨a, c, _, _, f⟩ := hb j _ (s.dom ad j).1; (s.ver j).onto (s.dom ad j).2 a f c
  choose d hd τ using this
  obtain ⟨W0, w⟩ := (s.hl.closure s.fits s.x0 ok tr s.co s.U fun j => (s.dom ad j).2).2 (fun x => d x.1 x.2)
    ⟨fun j => ⟨(hb j _ (s.dom ad j).1).1, hd j⟩, (congrArg (Φ l) (funext τ)).mpr hΦ⟩
  exact ⟨W0, fun W x => by rw [s.Γ_eq]; exact (w W x).1⟩
end LoggedLedger

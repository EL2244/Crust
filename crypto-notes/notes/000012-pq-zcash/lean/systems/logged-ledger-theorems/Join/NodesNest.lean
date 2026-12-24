import Join.LaidSlot
import Join.IopHashLinear
/-! Nodes nest: the table hypothesis of a node type (Kit.NodeOK.rows, Six.Node.EQ) follows from the slot layout. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.NodeRounds.Sys
variable {C : Car} {B K' Cp : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype Cp]
  {R : Kit C} {Z : Sponge B C.K Cp} {Y : Bytes R.sys Z} {id : C.Ty} (L : Lay Y id)
  {Gk Gm : Type} [Fintype Gm] (ga : Gm → (Gk → C.K) → C.K)
variable {ga}
/-- The further tests of Check (lengths, nx, group) hold on bodies in format, but for a test q of the record alone. -/
def Lay.Fixed (q : C.Rec → Prop) (n : ℕ) : Prop := ∀ (r : C.Rec) u ys b, r.id = id → L.Range r → L.Shows r u ys b →
  (q r ↔ R.fmt id r.hd (b.τ n) (r.past n) (r.st n).cl r.nv (r.st n).ρ)

section
variable {J I A1 A2 T2 E σ Q : Type} [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] (R' : Kit C)
  (hd : C.Hd) (c : C.Sl) (N : NodeRounds.Sys F2 B C.K J I A1 A2 T2 E σ Q) (k : Fin N.cb) (Γ : List C.Rec → N.Gam)
  (wd : (A1 → T2 → C.K) → C.Word)
variable (Y id) in
/-- Solutions of the slot's equations have valid words (the census of the node's tables, assumed); or slot c of R' under header
hd is void, or laid out on block k of N, with a predicate that implies φ. R has the Check of
R' (it may be R'; it lets Γ and the slices of R' be defined from the layout). -/
def Laid : Prop := (∀ l W y, l.map (·.id) = R'.types id hd c → N.Eqs W k (Γ l) 0 → R'.sys.Valid id hd c l y (wd (N.word W k))) ∨
  (∀ r b, R.sys.Check r b ↔ R'.sys.Check r b) ∧ ((R'.types id hd c = [] ∧ ∀ y Ω, R'.φ id hd c [] y Ω) ∨
  ∃ ts Φ sl, R'.types id hd c = ts ∧ Nonempty (Slot Y N ts Φ k Γ sl) ∧ (∀ l j Ω, R'.slice id hd c l j (wd Ω) = sl l j Ω) ∧
    ∀ l y Ω, (Φ l fun j => (R'.slice id hd c l j Ω).y) → R'.φ id hd c l y Ω)
variable {R' hd c N k Γ wd} in
theorem Laid.valid (h : Laid Y id R' hd c N k Γ wd) (ok : N.OK) (tr : N.tr = Algebra.trace F2 B) {l : List C.Rec} {W} (y)
    (ad : l.map (·.id) = R'.types id hd c) (e : N.Eqs W k (Γ l) 0) : R'.sys.Valid id hd c l y (wd (N.word W k)) := by
  obtain h | ⟨ck, ⟨z, p⟩ | ⟨ts, Φ, sl, t, ⟨s⟩, hs, p⟩⟩ := h
  · exact h l W y ad e
  · obtain rfl := List.map_eq_nil_iff.mp (ad.trans z)
    exact ⟨by simp, p _ _⟩
  · obtain ⟨a, b⟩ := Slot.sound (S := R.sys) (l := l) s ok tr (ad.trans t) e
    simp only [← hs] at a b
    exact ⟨fun j r hj => (ck _ _).mp (a j r hj), p _ _ _ b⟩
end
end LoggedLedger

import Region.NarrowShapeDefs
/-! Shapes: narrow or wide front; seeded last level, or none (un); a region (rg, under un). -/
open Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
variable (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc) (U : List (Tab (List K))) (o : Ov) (v : ℕ → K)
/-- a shape: narrow (Shp) or wide (Shw); kl = the block lists that the shape reads -/
abbrev Sx := Shp ⊕ Shw
namespace Sx
variable (x : Sx)
def s : Shp := x.elim id (·.s)
/-- the list levels, if none is seeded or the shape has a region -/
def un : Option Shw := x.s.lv.head?.map (⟨x.s, ·, x.s.lv.tail⟩)
/-- the certificate -/
def Ok : Prop := x.un.elim (x.elim Shp.ok Shw.ok) fun w => (if w.s.rg then w.okR else w.okU) ∧ x.isRight = decide (w.s.k0 = 7)
def ok : Prop := x.Ok ∧ (x.isRight → ∀ q r, 6 ≤ r / 128 % 8 → kl q r = [])
def ly : Tag.Sh := x.un.elim (x.elim (·.sh 0) (·.sh 0)) fun w => if w.s.rg then w.shR 0 else w.shU 0
noncomputable def VN := x.un.elim (x.elim (·.VU kl G) (·.VN kl G)) fun w => if w.s.rg then w.VR kl G else w.VU kl G
noncomputable def VL := x.un.elim (x.elim (·.VL kl G) (·.VL kl G)) fun w => (if w.s.rg then w.VR kl G else w.VU kl G).bind fun o => .ret o.1
def Tb : Prop := x.un.elim (x.elim (·.Tb kl U o v) (·.Tb U o v)) fun w => if w.s.rg then w.Tb U o v else w.TbU kl U o v
/-- the named table satisfies the rows -/
def Dec : Prop := ∃ v, x.Tb kl U o v ∧ RowsX x.s kl (G o.1.1) o.1.1 v
theorem VN_eq : ((x.VN kl G).bind fun o => .ret o.1) = x.VL kl G := by unfold VN VL; cases x.un; cases x; exacts [Shp.VU_eq .., Shw.VN_eq .., rfl]
variable {x kl G U o v}
theorem pin (h : x.s.lv = []) : x.un = none := by rw [un, h]; rfl
theorem un_s {w} (h : x.un = some w) : w.s = x.s ∧ w.l0 :: w.ls = x.s.lv := by unfold un at h; cases e : x.s.lv <;> rw [e] at h <;> cases h; exact ⟨rfl, rfl⟩
theorem no_rg (h : x.un = none) : x.s.rg = false := by unfold un at h; unfold Shp.rg; cases e : x.s.lv <;> rw [e] at h <;> cases h; rfl
/-- the four kinds -/
theorem Ok.cases (h : x.Ok) : (x.un = none ∧ ((∃ s, x = .inl s ∧ s.ok) ∨ ∃ w, x = .inr w ∧ w.ok)) ∨ (∃ w, x.un = some w ∧ w.okU ∧ x.isRight = decide (w.s.k0 = 7) ∧ ¬ w.s.rg = true) ∨ ∃ w, x.un = some w ∧ w.okR ∧ x.isRight = false ∧ w.s.rg = true := by
  unfold Ok at h; cases e : x.un <;> rw [e] at h; cases x; exacts [.inl ⟨rfl, .inl ⟨_, rfl, h⟩⟩, .inl ⟨rfl, .inr ⟨_, rfl, h⟩⟩, by
    obtain ⟨a, b⟩ := h; split at a; exacts [.inr (.inr ⟨_, rfl, a, b.trans (by rw [a.2.1.2.1]; rfl), ‹_›⟩), .inr (.inl ⟨_, rfl, a, b, ‹_›⟩)]]
/-- what every kind has -/
theorem Ok.sz (h : x.Ok) : x.s.nb ≤ 20 ∧ if x.isRight then x.s.zk = false ∧ 11 ≤ x.s.nb else x.s.k0 ≤ 8 ∧ x.s.k0 < x.s.nb := by
  obtain ⟨-, ⟨s, rfl, k⟩ | ⟨w, rfl, k⟩⟩ | ⟨w, e, k, r, -⟩ | ⟨w, e, k, r, -⟩ := h.cases
  · have := k.2.2.2.1.1; exact ⟨k.2.2.2.2.1.1, by show s.k0 ≤ 8; omega, k.2.2.2.2.1.2⟩
  · exact ⟨k.2.2.2.1.2.1, k.2.2.2.1.1, k.2.2.2.1.2.2⟩
  · have z := k.2.2; rw [← (un_s e).1, r]; simp only [decide_eq_true_eq] at z ⊢; refine ⟨k.2.1.2.2.2.1, ?_⟩; split_ifs at z ⊢; exacts [⟨z.1, z.2.1⟩, ⟨k.2.1.2.1, k.2.1.2.2.2.2⟩]
  · have z := k.2.1; rw [← (un_s e).1, r, if_neg nofun]; omega
variable (h : x.ok kl)
include h
theorem Tb.one {v'} (a : x.Tb kl U o v) (b : x.Tb kl U o v') : v = v' := by
  obtain ⟨e, ⟨s, rfl, k⟩ | ⟨w, rfl, k⟩⟩ | ⟨w, e, k, -, r⟩ | ⟨w, e, k, -, r⟩ := h.1.cases <;> rw [Tb, e] at a b
  exacts [Shp.Tb.one k a b, Shw.Tb.one k a b, Shw.TbU.one k ((if_neg r).mp a) ((if_neg r).mp b), k.one ((if_pos r).mp a) ((if_pos r).mp b)]
#print axioms Tb.one
#print axioms VN_eq
end Sx
end RecursiveVerifier

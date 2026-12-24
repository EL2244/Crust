import RecursiveVerifier.Shapes
import Region.RegionFront
import Region.MatrixRows
/-! The theorem with the named extractor for a shape with a region, and for every kind of shape. -/
open Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
variable {kl : ℕ → ℕ → List ℕ} {G : List K → ℕ → ℕ → Lc} [Fintype HiddenFolds.Cl]
namespace Shw
variable {w : Shw} (h : w.okR)
include h
theorem okR.zb : w.s.zb = 0 := if_neg (by simp [h.zk])
theorem okR.fx (x) : (w.fx kl G x).OK ((2 ^ (3 * (11 - 11 + 6)) + 2 ^ 31) / 2 ^ 192) := have z := h.2.1; have y := h.2.2
  have d : (2 : ℝ) ^ 31 / Fintype.card FF ≤ (2 ^ (3 * (11 - 11 + 6)) + 2 ^ 31) / 2 ^ 192 := by rw [card_FF, Nat.cast_pow, Nat.cast_ofNat]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  ⟨⟨ch_le d, c2_le d, by positivity, ⟨by show w.s.nb ≤ 20; omega, h.zb.trans_lt (by positivity)⟩, fun x a y b e => om_inj cantor 6 (by omega) x (Finset.mem_range.1 a) y (Finset.mem_range.1 b) e, r6_ok,
    fun _ _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], fun _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], be_inj⟩, ⟨h.zb, y.2.1⟩, fun _ l => RegionReader.M2_bit l⟩
variable (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * w.s.zb < 2 ^ (w.s.nb + 8))
include hk hG
theorem okR.rows {x v} (r : (w.fx kl G x).Rel (fun j => ek (x.getD j 0)) fun y => ek (v y)) : RowsR w.s kl (G x) x v := by
  obtain ⟨a, b⟩ := RegionReader.holds h.2.2.1 rfl h.2.2.2.1 r; have z := h.zb
  have := RecursiveVerifier.rows (s := w.s) (kl := fun _ _ => []) (x := (x.getD · 0)) (w := v) nofun (hG x) ⟨fun _ _ _ _ => by simp [Fr.bl, Shp.fr, mbL, dot], r.2.1, fun j l => (congrArg (fun n => ek (v (256 * n + 168 + j))) z).trans (r.2.2 j l)⟩
  refine ⟨by simpa only [RowsW, z, mul_zero, add_zero] using this, fun j l n q m => bF_and ?_, a⟩
  have e : (w.N kl G x).z (fun y => ek (v y)) j = fun y => bF (Bits.col (RowChecker.blk v j) y) := funext fun y => by rw [Fr.z, if_neg (z ▸ Nat.not_lt_zero _ :)]; refine (cd_ek _ _).trans ?_; rw [add_comm]; rfl
  have := b j l n q m; simp only [Fr.bl, e] at this
  simp only [← dot_mb 16384 _ _ (hk _ _)]; exact this
attribute [local irreducible] Fx.frontR Fx.Rel RegionReader.M2 in
theorem knowR : (w.VR kl G).Safe (1 / 2 ^ 132) (fun U o => ∃ v, w.Tb U o v ∧ RowsR w.s kl (G o.1.1) o.1.1 v) [] := by
  have z := h.2.1
  have k := Pn.knowW h.pn (ch _ _ w.d0 h.chain) (nb := w.s.nb) ⟨z.1.trans_le (by omega), by show w.l0.m = 8 - w.l0.R + _; omega⟩ (by positivity)
    (list_ok h.1 :) φ64 φ_io (fun s ρ => show φ64 (w.d0 s ρ) = w.d0 s ρ by simp only [d0, TowerProofs.trunc]; split; exacts [φ_io _, map_zero _])
    (fr := fun x => (w.fx kl G x).frontR dE fun j => ek (x.getD j 0)) (Rel := fun x => (w.fx kl G x).Rel fun j => ek (x.getD j 0)) fun x W u n =>
    (Fx.frontR_safe (P := w.fx kl G x) dE _ (h.fx x) (fun y => φ_sum _ (u y)) n).mono fun _ y => y
  refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) k)
  choose v t using fun y => φ_fix (u y); rw [show Pn.wd _ f = fun y => ek (v y) from funext t] at r
  exact ⟨v, ⟨f, by simpa only [Fin.ofNat_val_eq_self] using a, fun _ => by rw [h.zb, mul_zero, add_zero]; exact t _⟩, h.rows hk hG r⟩
end Shw
theorem Sx.know {x : Sx} (h : x.ok kl) (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ y q r, ∀ e ∈ G y q r, e.1 + 256 * x.s.zb < 2 ^ (x.s.nb + 8)) : (x.VN kl G).Safe (1 / 2 ^ 132) (x.Dec kl G) [] := by
  obtain ⟨e, ⟨s, rfl, k⟩ | ⟨w, rfl, k⟩⟩ | ⟨w, e, k, r, g⟩ | ⟨w, e, k, -, g⟩ := h.1.cases <;> unfold VN Dec Tb RowsX
  · rw [no_rg e, e]; exact Shp.knowU k hk hG
  · rw [no_rg e, e]; exact Shw.know_rows k hk (h.2 rfl) hG
  all_goals rw [← (un_s e).1] at hG ⊢; simp only [e, Option.elim_some, if_true, g, if_false, Bool.false_eq_true]
  exacts [Shw.knowU k hk (fun y => h.2 (r.trans (decide_eq_true y))) hG, Shw.knowR k hk hG]
#print axioms Sx.know
end RecursiveVerifier

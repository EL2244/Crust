import RecursiveVerifier.WideFrontField
import RecursiveVerifier.PlainShapeLevels
import RecursiveVerifier.RowCheckerRows
/-! The wide dial: the concrete verifier, its certificate, rows on words. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
@[reducible] noncomputable def Ln.lw (n : Ln) (dec : List K → ℕ → FF) : Lw FF HiddenFolds.Cl (List K) := ⟨n.t * 2 ^ n.d, n.t, 2 ^ n.d, n.R, n.k, n.m, n.a, n.L, n.B, dec, qc n.g n.t n.d, ps n.t n.d⟩
def Ln.okC (n : Ln) (e : ℕ) (C : Prop) : Prop := let N := n.t * 2 ^ n.d
  (n.g + n.t * n.d ≤ 64000 ∧ 0 < n.t ∧ 1 < n.a ∧ N ≤ 2 ^ 32 ∧ ((n.a - 1) ^ n.t * 2 ^ 192 + e * N ^ n.t) * 2 ^ 132 ≤ 2 ^ n.g * (N ^ n.t * 2 ^ 192)) ∧ (n.k ≤ 2 ^ n.m ∧ n.B + n.L * 2 ≤ 2 ^ 60) ∧
  (N : ℤ) * (n.a - (n.k - 1 : ℕ)) < (n.L + 1) * (n.a ^ 2 - N * (n.k - 1 : ℕ)) ∧ 0 < n.k ∧ n.k ≤ n.a ∧ n.a ≤ N ∧ C
def Ln.ok (n : Ln) (e : ℕ) : Prop := let N := n.t * 2 ^ n.d; n.okC e (CorrAgreeCount.Cert N (n.k - 1) n.a n.cm n.cb n.cH ∧ CorrAgreeCount.bound N (n.k - 1) n.a n.cb n.cH ≤ n.B)
def chain (s : Shp) : List Ln → Ln → Prop
  | [], n => n.ok n.t ∧ n.k = 2 ^ s.kk * (2 ^ s.mm * s.H) ∧ n.m = s.mh + (s.kk + s.mm)
  | n' :: r, n => n.ok (n'.L * (n.t + 1)) ∧ n.k = 2 ^ n'.R * n'.k ∧ n.m = n'.R + n'.m ∧ n'.L * (n'.L * 2 ^ n.m) ≤ 2 ^ 60 ∧ chain s r n'
/-- s holds nb, the rows R and the fixed level; l0 = level 0, ls = the other list levels -/
structure Shw where
  s : Shp
  l0 : Ln
  ls : List Ln
namespace Shw
variable (w : Shw) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc)
def ok : Prop := let s := w.s; let k := 2 ^ s.mm * s.H; let k2 := 2 ^ s.mm * (s.H + 3) - 1
  (Shp.qk s.g1 s.t1 s.d1 (max s.As (k2 + s.r)) ∧ (k + 3 * s.r + 1 ≤ s.As ∧ s.r + 1 ≤ 1000 ∧ s.r + s.H + 2 ≤ 2 ^ 60) ∧
    (s.H ≤ 2 ^ s.mh ∧ s.mh ≤ s.mq ∧ 3 * 2 ^ s.kk ≤ 2 ^ s.li ∧ k + s.r + 1 ≤ 2 ^ s.mm * 2 ^ s.mq ∧ k2 ≤ 2 ^ s.mm * 2 ^ s.mq) ∧
    (3 * 2 ^ s.kk) ^ (s.r + 1) * (s.t1 * 2 ^ s.d1).choose (k + 2 * s.r + 1) * 2 ^ 132 ≤ (2 ^ 64) ^ (s.r + 1) * (s.As - (s.r + 1)).choose (k + s.r)) ∧
  chain s w.ls w.l0 ∧ (w.l0.R ≤ 8 ∧ w.l0.m = 8 - w.l0.R + s.nb) ∧ (s.zk = false ∧ s.nb ≤ 20 ∧ 11 ≤ s.nb) ∧ w.l0.L * (2 ^ (3 * (s.nb - 11 + 6)) + 2 ^ 31) ≤ 2 ^ 60
noncomputable def d0 (c : List K) : ℕ → FF := trunc w.s.R fun ρ => ek (c.getD ρ 0)
@[reducible] noncomputable def N (x : List K) : Fr FF HiddenFolds.Cl := { w.s.fr fun q r => mbL (kl q r) with Mg := fun q r => mgL (256 * w.s.zb) (G x q r) }
/-- THE WIDE VERIFIER, with the true values of the two claims -/
noncomputable def VL : IOP (List K) HiddenFolds.Cl (List K) (List K × List K) :=
  (w.s.pn.VW (w.ls.map (·.lw dE)) (w.l0.lw w.d0) fun x => (wf (w.N kl G x) (w.s.nb - 11)).frontW dE fun j => ek (x.getD j 0)).bind fun x => .ret (x, [])
def Dec (U : List (Tab (List K))) (o : List K × List K) : Prop := ∃ f, Cand ptE (w.l0.t * 2 ^ w.l0.d) w.l0.k w.l0.a (2 ^ w.l0.R) (fun y => (U.headD (fun _ => none) y).map w.d0) f ∧
  ∃ v : ℕ → K, (∀ y, Pn.wd (8 - w.l0.R) f y = ek (v y)) ∧ RowsW w.s kl (G o.1) o.1 fun i => v (i + 256 * w.s.zb)
variable [Fintype HiddenFolds.Cl] {w kl G}
theorem lvC {s : Shp} {n : Ln} {e C} (h : n.okC e C) (mc : MCA ptE (n.t * 2 ^ n.d) n.k n.a n.B) (de) : s.pn.Lv (1 / 2 ^ 132) (n.lw de) ∧ ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin (n.t * 2 ^ n.d)), #I < n.a → (pr fun w => ∀ j, ps n.t n.d w j ∈ I) ≤ μ) ∧ Draw (1 / 2 ^ 132) (μ + e / Fintype.card FF) (qc n.g n.t n.d) := by
  obtain ⟨q, b, j, m⟩ := h
  have p : s.pn.pK = ptE := funext pt_eq
  have y : 0 < n.t * 2 ^ n.d := Nat.mul_pos q.2.1 (by positivity)
  refine ⟨⟨p ▸ ptE_inj q.2.2.2.1, ⟨m.2.1, b.1, by have := q.2.2.1; show 0 < n.a; omega⟩, j, p ▸ mc, ch_ok ?_⟩, ((n.a - 1 : ℕ) / (n.t * 2 ^ n.d : ℕ)) ^ n.t, by positivity, fun I hI => ?_, qc_le q.1 ?_⟩
  · exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) b.2).trans (pow_add 2 60 132).ge
  · have := q_strata q.2.2.1 (fun _ : Unit => n.t) (fun _ => 2 ^ n.d) (fun _ => rfl) y (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
    rw [Fintype.sum_unique, ← pr_equiv (Equiv.funUnique Unit _).symm] at this
    exact (pr_mono fun w z _ j => z j).trans this
  · rw [card_FF, div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (e : ℝ)]; exact_mod_cast q.2.2.2.2
theorem lv {s : Shp} {n : Ln} {e} (h : n.ok e) (de) : s.pn.Lv (1 / 2 ^ 132) (n.lw de) ∧ ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin (n.t * 2 ^ n.d)), #I < n.a → (pr fun w => ∀ j, ps n.t n.d w j ∈ I) ≤ μ) ∧ Draw (1 / 2 ^ 132) (μ + e / Fintype.card FF) (qc n.g n.t n.d) :=
  lvC h (mca_of _ _ _ (ptE_inj h.1.2.2.2.1) h.2.2.2) de
theorem ch {s : Shp} : ∀ (r : List Ln) (n : Ln) de, chain s r n → s.pn.Chain (1 / 2 ^ 132) (r.map (·.lw dE)) (n.lw de)
  | [], _, de, h => ⟨(lv h.1 de).1, (lv (s := s) h.1 de).2, h.2⟩
  | n' :: r, n, de, h => ⟨(lv h.1 de).1, by simpa only [Nat.cast_mul, mul_div_assoc] using (lv (s := s) h.1 de).2, h.2.1, h.2.2.1, by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact ch_ok (by exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) h.2.2.2.1).trans (pow_add 2 60 132).ge), ch r n' dE h.2.2.2.2⟩
variable (h : w.ok)
include h
theorem pn_ok : w.s.pn.OK (1 / 2 ^ 132) := by
  obtain ⟨⟨q, b, z, sd⟩, -⟩ := h
  refine ⟨by positivity, fun x y e => ptE_inj q.2.2.2.1 (by simp only [← pt_eq]; exact congrArg _ e), ind, crd_sum, b.1, z, ch_ok ?_, seed_le b.2.1 ?_, q_ok q.1 q.2.1 q.2.2.1 q.2.2.2.2⟩
  · exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) b.2.2).trans (pow_add 2 60 132).ge
  · have := b.1; have c : 0 < (w.s.As - (w.s.r + 1)).choose (2 ^ w.s.mm * w.s.H + w.s.r) := Nat.choose_pos (by omega)
    rw [card_KK, div_pow, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast sd
theorem wf_ok' (e : ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []) (x) : (wf (w.N kl G x) (w.s.nb - 11)).OK ((2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) / 2 ^ 192) := by
  have nb := h.2.2.2.1
  have d : (2 : ℝ) ^ 31 / Fintype.card FF ≤ (2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) / 2 ^ 192 := by rw [card_FF, Nat.cast_pow, Nat.cast_ofNat]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have zb : (w.N kl G x).zb = 0 := if_neg (by simp [nb.1])
  exact wf_ok ⟨ch_le d, c2_le d, by positivity, ⟨nb.2.1, by rw [zb]; positivity⟩, fun x a y b e => om_inj cantor 6 (by omega) x (mem_range.1 a) y (mem_range.1 b) e, r6_ok,
    fun _ _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], fun _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], be_inj⟩ ⟨zb, (Nat.sub_add_cancel nb.2.2).symm⟩ (fun q r y v => if_neg (by simp [e q r v, mbL])) le_rfl
theorem list_ok : (w.l0.L : ℝ) * ((2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) / 2 ^ 192) ≤ 1 / 2 ^ 132 := by
  have : (w.l0.L : ℝ) * (2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) ≤ 2 ^ 60 := by exact_mod_cast h.2.2.2.2
  rw [← mul_div_assoc]; exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
/-- THE KNOWLEDGE THEOREM for wide shapes at the field and coins of the instance -/
theorem sound_rows (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (e : ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * w.s.zb < 2 ^ (w.s.nb + 8)) : (w.VL kl G).Safe (1 / 2 ^ 132) (w.Dec kl G) [] := by
  have k := Pn.soundW (pn_ok h) (ch _ _ w.d0 h.2.1) h.2.2.1 (by positivity) (list_ok h) φ64 φ_io (fun s ρ => show φ64 (w.d0 s ρ) = w.d0 s ρ by simp only [d0, TowerProofs.trunc]; split; exacts [φ_io _, map_zero _])
    (fr := fun x => (wf (w.N kl G x) (w.s.nb - 11)).frontW dE fun j => ek (x.getD j 0)) (Rel := fun x => (w.N kl G x).Rel fun j => ek (x.getD j 0)) fun x W u n =>
    (Wf.frontW_safe dE _ (wf_ok' h e x) (fun y => φ_sum _ (u y)) n).mono fun _ y => y.2
  refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) k)
  choose v t using fun y => φ_fix (u y); rw [show Pn.wd _ f = fun y => ek (v y) from funext t] at r; rw [show w.s.pn.pK = ptE from funext pt_eq] at a
  exact ⟨f, a, v, t, rows (x := (x.getD · 0)) hk (hG x) r⟩
#print axioms sound_rows
end Shw
def swW : Shw := ⟨⟨false, 17, 106, 0, 30, 7, 0, 0, 0, 4, 9, 32, 14, 97, 1252, 5, 5, 6, 6, 0, 0, 0, 0, 0, 0, 0, [], .empty⟩, ⟨7, 11, 237, 16, 245760, 18, 345732, 197, 28983386423018, 208, 292, 42127⟩, [⟨4, 10, 91, 14, 15360, 14, 37932, 275, 4050528384038, 166, 409, 46755⟩]⟩
def swD : Shw := ⟨⟨false, 14, 106, 0, 20, 7, 0, 0, 0, 5, 11, 21, 16, 98, 935, 5, 5, 5, 7, 0, 0, 0, 0, 0, 0, 0, [], .empty⟩, ⟨7, 12, 63, 17, 20480, 15, 72812, 793, 117632522377551, 335, 1190, 265824⟩, []⟩
end RecursiveVerifier

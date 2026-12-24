import UnpinnedLevels.UnpinnedLastLevel
import RecursiveVerifier.NamedTableField
import RecursiveVerifier.WideLayoutStep
/-! Unpinned shapes at the built field: verifier, certificate, named table, layout. A Shw holds zk, nb, rows, ns, k0, gf in s and ALL levels in l0, ls. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
/-- a level without seed; THE COUNT of its folds: the certified count, or the cube-root lemma alone -/
def Ln.okU (n : Ln) (e : ℕ) : Prop := rung(n.ok e, n.okC e (Cube.Cert (n.t * 2 ^ n.d) (n.k - 1) n.a n.B))
instance (n : Ln) (e) : Decidable (n.okU e) := rung(inferInstanceAs (Decidable (n.ok e)), by unfold Ln.okU Ln.okC; infer_instance)
theorem Ln.okU.mca {n : Ln} {e} (h : n.okU e) : MCA ptE (n.t * 2 ^ n.d) n.k n.a n.B := rung(mca_of _ _ _ (ptE_inj h.1.2.2.2.1) h.2.2.2, mca_cube (ptE_inj h.1.2.2.2.1) h.2.2.2.1 h.2.2.2.2.2.2)
def chainU : List Ln → Ln → Prop
  | [], n => n.okU n.t
  | n' :: r, n => n.okU (n'.L * (n.t + 1)) ∧ n.k = 2 ^ n'.R * n'.k ∧ n.m = n'.R + n'.m ∧ n'.L * (n'.L * 2 ^ n.m) ≤ 2 ^ 60 ∧ chainU r n'
/-- the coin of a fold round: words 1..3 if word 0 is ground -/
noncomputable def chF (g : ℕ) (c : HiddenFolds.Cl) : Option FF := some (el c (min g 1))
theorem chF_ok [Fintype HiddenFolds.Cl] (g) {a : ℝ} (h : a * 2 ^ 132 ≤ 2 ^ 192) : Draw (1 / 2 ^ 132) (a / Fintype.card FF) (chF g) :=
  tot (fun i : Fin 3 => min g 1 + i.1) e3 (fun _ _ e => Fin.ext (Nat.add_left_cancel e)) (fun _ => by omega) (by rw [card_FF, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h)
namespace Shw
variable (w : Shw) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc) (U : List (Tab (List K))) (o : Ov) (v : ℕ → K)
def okU : Prop := let s := w.s; chainU w.ls w.l0 ∧ (w.l0.R = s.k0 ∧ s.k0 ≤ 8 ∧ w.l0.m = 8 - s.k0 + s.nb ∧ s.nb ≤ 20 ∧ s.k0 < s.nb) ∧
  if s.k0 = 7 then s.zk = false ∧ 11 ≤ s.nb ∧ w.l0.L * (2 ^ (3 * (s.nb - 11 + 6)) + 2 ^ 31) ≤ 2 ^ 60 else w.l0.L ≤ 2 ^ 29
/-- points, coins, decoders; no seed, no query -/
@[reducible] noncomputable def pU : Pn KK FF Unit (List K) HiddenFolds.Cl (List K) := ⟨0, 0, 0, 0, w.l0.k, 0, 1 * w.l0.k + 1, w.l0.m, w.l0.m + 2, 2, ptK, yF, dF, dE, dF, chF w.s.gf, fun _ => none, fun _ => none, fun _ => id, good, crd⟩
@[reducible] noncomputable def bU (mb : ℕ → ℕ → ℕ → Bool) : NarrowIop KK FF Unit Unit (List K) HiddenFolds.Cl (List K) := let s := w.s
  ⟨w.pU, s.fr mb, w.l0.t * 2 ^ w.l0.d, 0, s.k0, 8 - s.k0, w.l0.a, w.l0.L, w.l0.B, if s.zk then s.R + 2 + s.ns else 0, pos, s.dc, fun _ => none, fun _ => Fin.elim0⟩
/-- THE VERIFIER, with true claims; wide iff k0 = 7 -/
noncomputable def VU : IOP (List K) HiddenFolds.Cl (List K) Ov := let r := w.ls.map (·.lw dE); let L := w.l0.lw w.d0
  if w.s.k0 = 7 then (w.pU.VU RecursiveVerifier.ch r L fun x => (wf (w.N kl G x) (w.s.nb - 11)).frontW dE fun j => ek (x.getD j 0)).bind fun k => .ret ((k.1, []), k.2.1, 0, k.2.2)
  else ((w.bU fun q r => mbL (kl q r)).VU RecursiveVerifier.ch r L fun x q r => mgL (256 * w.s.zb) (G x q r)).bind fun k => .ret (k.1, k.2.1 :: [k.2.2.1] :: k.2.2.2.1, 0, k.2.2.2.2)
/-- v = the words of THE table that the extractor names -/
def TbU : Prop := let r := w.ls.map (·.lw dE); let L := w.l0.lw w.d0; let Z := w.bU fun q r => mbL (kl q r)
  ∃ f, if w.s.k0 = 7 then w.pU.DecU r L U (o.2.1, o.2.2.2) f ∧ ∀ i, Pn.wd (8 - w.l0.R) f (i + 256 * w.s.zb) = ek (v i)
  else Z.DecU r L U (o.1, o.2.1.getD 0 [], (o.2.1.getD 1 []).getD 0 0, o.2.1.drop 2, o.2.2.2) f ∧ ∀ i, Z.wd f (i + 256 * w.s.zb) = ek (v i)
/-- segments and trees -/
def shU (dm : ℕ) : Tag.Sh := let s := w.s; let S := fun n => List.replicate n (6, false); let Z := fun n => List.replicate s.zk.toNat (n, false); let F := fun n => List.replicate n (6 + min s.gf 1, false); let l := w.l0 :: w.ls
  ⟨dm, [(8, false), (4 + (if s.zk then s.R + 2 + s.ns else 0), true)] ++ (if s.k0 = 7 then S (s.nb + 5) ++ [(21, false), (2295, false)] ++ List.replicate (s.nb + 4) (9, false) ++ [(21, false)] else (189, false) :: S (s.nb + 8) ++ Z 6 ++ [(18, false)]) ++
    S 8 ++ Z 3 ++ [(192, false)] ++ F s.k0 ++ Z 6 ++ w.ls.flatMap (fun n => [(4, true), (4, false)] ++ F n.R) ++ (3 * (w.ls.getLastD w.l0).k + 1, false) :: S (w.ls.getLastD w.l0).m,
    ((l.map (·.t)).getD · 0), ((l.map (·.d)).getD · 0), (((s.ns + s.R + 3 * s.zk.toNat) :: w.ls.map fun n : Ln => 3 * 2 ^ n.R).getD · 0)⟩
variable [Fintype HiddenFolds.Cl] {w kl G U o v}
theorem lvU {n : Ln} {e} (h : n.okU e) (de) : w.pU.Lv (1 / 2 ^ 132) (n.lw de) := have a := (lvC (s := w.s) h (Ln.okU.mca h) de).1
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, chF_ok _ (by exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) h.2.1.2).trans (pow_add 2 60 132).ge)⟩
theorem chU : ∀ (r : List Ln) (n : Ln) de, chainU r n → w.pU.Lv (1 / 2 ^ 132) (n.lw de) ∧ w.pU.Chu RecursiveVerifier.ch (1 / 2 ^ 132) (r.map (·.lw dE)) (n.lw de)
  | [], _, de, h => ⟨lvU h de, (lvC (s := w.s) h (Ln.okU.mca h) de).2⟩
  | n' :: r, n, de, h => have a := lvC (s := w.s) h.1 h.1.mca de; ⟨lvU h.1 de, a.1.2.1.2, by simpa only [Nat.cast_mul, mul_div_assoc] using a.2, h.2.1, h.2.2.1, by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact ch_ok (by exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) h.2.2.2.1).trans (pow_add 2 60 132).ge), chU r n' dE h.2.2.2.2⟩
theorem no {C} [Fintype C] (δ) : Draw (1 / 2 ^ 132) δ fun _ : HiddenFolds.Cl => (none : Option C) := fun _ _ => by rw [pr_false (by simp)]; positivity
variable (h : w.okU)
include h
theorem bU_ok (mb) : (w.bU mb).OK (1 / 2 ^ 132) := by
  obtain ⟨p, ⟨a, b, -⟩, j, m, d⟩ := (chU (w := w) _ _ w.d0 h.1).1; obtain ⟨-, z, y, x, -⟩ := h.2.1; have e : (w.bU mb).kd = w.l0.k := by simp [NarrowIop.kd, Pn.k]
  have b : w.l0.k ≤ 2 ^ w.l0.m := b; have c : 2 ^ w.l0.m ≤ 2 ^ 28 := Nat.pow_le_pow_right two_pos (by omega); have := Nat.two_pow_pos w.l0.m
  exact ⟨⟨by positivity, nofun, ind, crd_sum, le_rfl, by simp only [Pn.k, Pn.k2, Pn.w, pow_add]; omega, chF_ok _ (by exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) (show 0 + w.l0.k + 2 ≤ 2 ^ 60 by omega)).trans (pow_add 2 60 132).ge), no _, 1, zero_le_one, fun _ _ => pr_le_one _, no _⟩,
    p, e ▸ a, e ▸ j, e ▸ m, d, ⟨1, zero_le_one, fun _ _ => pr_le_one _, no _⟩, ⟨Nat.sub_add_cancel z, y⟩, fun e _ _ => by have e : w.s.zk = false := e; simp [Shp.dc, e]⟩
theorem frU {δ} (d : (2 : ℝ) ^ 31 / Fintype.card FF ≤ δ) (mb Mg) : ({ w.s.fr mb with Mg := Mg } : Fr FF HiddenFolds.Cl).OK δ :=
  ⟨ch_le d, c2_le d, le_trans (by positivity) d, ⟨h.2.1.2.2.2.1, by show (if _ then _ else _) < _; split; exacts [Nat.pow_lt_pow_right one_lt_two h.2.1.2.2.2.2, by positivity]⟩,
    fun x a y b e => om_inj cantor 6 (by omega) x (mem_range.1 a) y (mem_range.1 b) e, r6_ok, fun _ _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], fun _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], be_inj⟩
theorem TbU.one {v'} (a : w.TbU kl U o v) (b : w.TbU kl U o v') : v = v' := by
  obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b; have c := chU (w := w) _ _ w.d0 h.1
  split_ifs at a b <;> [cases Pn.DecU.one c.1 c.2 a.1 b.1; cases NarrowIop.DecU.one (bU_ok h _) ⟨rfl, by simp [NarrowIop.kd, Pn.k], rfl, rfl⟩ c.2 a.1 b.1] <;> exact funext fun i => ek_inj ((a.2 i).symm.trans (b.2 i))
/-- knowU with the named extractor, unpinned shapes -/
theorem knowU (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (e : w.s.k0 = 7 → ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * w.s.zb < 2 ^ (w.s.nb + 8)) :
    (w.VU kl G).Safe (1 / 2 ^ 132) (fun U o => ∃ v, w.TbU kl U o v ∧ RowsW w.s kl (G o.1.1) o.1.1 v) [] := by
  have c := chU (w := w) _ _ w.d0 h.1; have z := h.2.2; have p : Draw (1 / 2 ^ 132) (2 / Fintype.card FF) RecursiveVerifier.ch := ch_ok (by norm_num)
  unfold VU TbU; dsimp only at z ⊢; split_ifs at z ⊢ with y
  · have d : (2 : ℝ) ^ 31 / Fintype.card FF ≤ (2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) / 2 ^ 192 := by rw [card_FF, Nat.cast_pow, Nat.cast_ofNat]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have l : (w.l0.L : ℝ) * (2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) ≤ 2 ^ 60 := by exact_mod_cast z.2.2
    refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) (Pn.knowU (by positivity) p c.1 c.2 ⟨h.2.1.1.trans_le h.2.1.2.1, h.2.1.2.2.1.trans (by rw [← h.2.1.1])⟩ (le_trans (by positivity) d)
      (by rw [← mul_div_assoc]; exact (div_le_div_of_nonneg_right l (by positivity)).trans (by norm_num)) φ64 φ_io (fun s ρ => show φ64 (w.d0 s ρ) = w.d0 s ρ by simp only [d0, TowerProofs.trunc]; split; exacts [φ_io _, map_zero _])
      (Rel := fun x => (w.N kl G x).Rel fun j => ek (x.getD j 0)) fun x W u n => (Wf.frontW_safe dE _ (wf_ok (frU h d _ _) ⟨if_neg (by simp [z.1]), (Nat.sub_add_cancel z.2.1).symm⟩ (fun q r _ v => if_neg (by simp [e y q r v, mbL])) le_rfl) (fun y => φ_sum _ (u y)) n).mono fun _ y => y.2))
    choose v t using fun y => φ_fix (u y); rw [show Pn.wd _ f = fun y => ek (v y) from funext t] at r
    exact ⟨_, ⟨f, a, fun _ => t _⟩, rows (x := (x.1.getD · 0)) hk (hG _) r⟩
  have l : (w.l0.L : ℝ) ≤ 2 ^ 29 := by exact_mod_cast z
  refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) (NarrowIop.knowU (bU_ok h _) ⟨rfl, by simp [NarrowIop.kd, Pn.k], rfl, rfl⟩ c.2 p _ (fun _ => frU h le_rfl _ _)
    (by rw [card_FF]; exact (mul_le_mul_of_nonneg_right l (by positivity)).trans (by norm_num)) φ64 φ_io w.s.φ_dc φ_sum))
  choose v t using fun y => φ_fix (u y); rw [show NarrowIop.wd _ f = fun y => ek (v y) from funext t] at r
  exact ⟨_, ⟨f, a, fun _ => t _⟩, rows (x := (x.1.1.getD · 0)) hk (hG _) r⟩
#print axioms knowU
#print axioms TbU.one
end Shw
instance (n D A m B H) : Decidable (CorrAgreeCount.Cert n D A m B H) := by unfold CorrAgreeCount.Cert; infer_instance
instance chainU.dec : ∀ r n, Decidable (chainU r n)
  | [], _ => by unfold chainU; infer_instance
  | n' :: r, _ => by unfold chainU; have := chainU.dec r n'; infer_instance
instance (w : Shw) : Decidable w.okU := by unfold Shw.okU; dsimp only; infer_instance
end RecursiveVerifier

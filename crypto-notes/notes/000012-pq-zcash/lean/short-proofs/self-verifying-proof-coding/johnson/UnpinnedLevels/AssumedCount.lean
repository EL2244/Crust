import RecursiveGate.KeyRegistry
/-! Knowledge soundness given the coding fact Ln.M at the exponent-7 count (after 2025/2051), with ground fold bits credited. VG is the gate's VU if gf = 0 (VG_eq). It is unproved that the seal's verifier is VG. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
/-- the coin of a fold round; with g ground bits in word 0: words 1..3 -/
noncomputable def chG (g : ℕ) : HiddenFolds.Cl → Option FF := g.casesOn ch fun g c => if ∀ p < g + 1, bt c p = false then some (el c 1) else none
theorem chG_eq {g c y} (h : chG g c = some y) : el c (min g 1) = y := by cases g; exact Option.some.inj h; replace h : ite _ _ _ = _ := h; split at h; exacts [by simpa using h, nomatch h]
theorem chG_ok [Fintype HiddenFolds.Cl] (g) {a : ℝ} (h : a * 2 ^ 132 ≤ 2 ^ 192) : Draw (1 / 2 ^ 132) (a / Fintype.card FF) (chG g) := fun p u => (pr_mono fun _ ⟨y, a, b⟩ => ⟨y, congrArg some (chG_eq a), b⟩).trans <|
  tot (fun i : Fin 3 => min g 1 + i.1) e3 (fun _ _ e => Fin.ext (Nat.add_left_cancel e)) (fun _ => by omega) (by rw [card_FF, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h) p u
namespace Shw
variable (w : Shw) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc) (U : List (Tab (List K))) (o : Ov) (v : ℕ → K)
def okZ : Prop := let s := w.s; (w.l0.R = s.k0 ∧ s.k0 ≤ 8 ∧ w.l0.m = 8 - s.k0 + s.nb ∧ s.nb ≤ 20 ∧ s.k0 < s.nb) ∧
  if s.k0 = 7 then s.zk = false ∧ 11 ≤ s.nb ∧ w.l0.L * (2 ^ (3 * (s.nb - 11 + 6)) + 2 ^ 31) ≤ 2 ^ 60 else w.l0.L ≤ 2 ^ 29
@[reducible] noncomputable def pG := { w.pU with ch := chG w.s.gf }
@[reducible] noncomputable def bG (mb : ℕ → ℕ → ℕ → Bool) := { w.bU mb with P := w.pG }
/-- VU, and the ground bits are tested -/
noncomputable def VG : IOP (List K) HiddenFolds.Cl (List K) Ov := let r := w.ls.map (·.lw dE); let L := w.l0.lw w.d0
  if w.s.k0 = 7 then (w.pG.VU RecursiveVerifier.ch r L fun x => (wf (w.N kl G x) (w.s.nb - 11)).frontW dE fun j => ek (x.getD j 0)).bind fun k => .ret ((k.1, []), k.2.1, 0, k.2.2)
  else ((w.bG fun q r => mbL (kl q r)).VU RecursiveVerifier.ch r L fun x q r => mgL (256 * w.s.zb) (G x q r)).bind fun k => .ret (k.1, k.2.1 :: [k.2.2.1] :: k.2.2.2.1, 0, k.2.2.2.2)
/-- v = the words of THE table that the extractor names -/
def TbG : Prop := let r := w.ls.map (·.lw dE); let L := w.l0.lw w.d0; let Z := w.bG fun q r => mbL (kl q r)
  ∃ f, if w.s.k0 = 7 then w.pG.DecU r L U (o.2.1, o.2.2.2) f ∧ ∀ i, Pn.wd (8 - w.l0.R) f (i + 256 * w.s.zb) = ek (v i)
  else Z.DecU r L U (o.1, o.2.1.getD 0 [], (o.2.1.getD 1 []).getD 0 0, o.2.1.drop 2, o.2.2.2) f ∧ ∀ i, Z.wd f (i + 256 * w.s.zb) = ek (v i)
attribute [local irreducible] Pn.VU NarrowIop.VU IOP.bind Pn.DecU NarrowIop.DecU in
theorem VG_eq (h : w.s.gf = 0) : w.VG kl G = w.VU kl G ∧ w.TbG kl U o v = w.TbU kl U o v := by obtain ⟨⟨⟩, _, _⟩ := w; cases h; exact ⟨rfl, rfl⟩
variable [Fintype HiddenFolds.Cl] {w kl G U o v}
variable (h : (w.pG.Lv (1 / 2 ^ 132) (w.l0.lw w.d0) ∧ w.pG.Chu RecursiveVerifier.ch (1 / 2 ^ 132) (w.ls.map (·.lw dE)) (w.l0.lw w.d0)) ∧ w.okZ)
include h
theorem bC_ok (mb) : (w.bG mb).OK (1 / 2 ^ 132) := by
  obtain ⟨p, ⟨a, b, -⟩, j, m, d⟩ := h.1.1; obtain ⟨-, z, y, x, -⟩ := h.2.1; have e : (w.bG mb).kd = w.l0.k := by simp [NarrowIop.kd, Pn.k]
  have b : w.l0.k ≤ 2 ^ w.l0.m := b; have c : 2 ^ w.l0.m ≤ 2 ^ 28 := Nat.pow_le_pow_right two_pos (by omega); have := Nat.two_pow_pos w.l0.m
  exact ⟨⟨by positivity, nofun, ind, crd_sum, le_rfl, by simp only [Pn.k, Pn.k2, Pn.w, pow_add]; omega, chG_ok _ (by exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) (show 0 + w.l0.k + 2 ≤ 2 ^ 60 by omega)).trans (pow_add 2 60 132).ge), no _, 1, zero_le_one, fun _ _ => pr_le_one _, no _⟩,
    p, e ▸ a, e ▸ j, e ▸ m, d, ⟨1, zero_le_one, fun _ _ => pr_le_one _, no _⟩, ⟨Nat.sub_add_cancel z, y⟩, fun e _ _ => by have e : w.s.zk = false := e; simp [Shp.dc, e]⟩
theorem frG {δ} (d : (2 : ℝ) ^ 31 / Fintype.card FF ≤ δ) (mb Mg) : ({ w.s.fr mb with Mg := Mg } : Fr FF HiddenFolds.Cl).OK δ :=
  ⟨ch_le d, c2_le d, le_trans (by positivity) d, ⟨h.2.1.2.2.2.1, by show (if _ then _ else _) < _; split; exacts [Nat.pow_lt_pow_right one_lt_two h.2.1.2.2.2.2, by positivity]⟩,
    fun x a y b e => om_inj cantor 6 (by omega) x (mem_range.1 a) y (mem_range.1 b) e, r6_ok, fun _ _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], fun _ _ => by show Bit (if _ then _ else _); split <;> simp [Bit], be_inj⟩
theorem TbG.oneC {v'} (a : w.TbG kl U o v) (b : w.TbG kl U o v') : v = v' := by
  obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b; have c := h.1
  split_ifs at a b <;> [cases Pn.DecU.one c.1 c.2 a.1 b.1; cases NarrowIop.DecU.one (bC_ok h _) ⟨rfl, by simp [NarrowIop.kd, Pn.k], rfl, rfl⟩ c.2 a.1 b.1] <;> exact funext fun i => ek_inj ((a.2 i).symm.trans (b.2 i))
theorem knowC (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (e : w.s.k0 = 7 → ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * w.s.zb < 2 ^ (w.s.nb + 8)) :
    (w.VG kl G).Safe (1 / 2 ^ 132) (fun U o => ∃ v, w.TbG kl U o v ∧ RowsW w.s kl (G o.1.1) o.1.1 v) [] := by
  have c := h.1; have z := h.2.2; have p : Draw (1 / 2 ^ 132) (2 / Fintype.card FF) RecursiveVerifier.ch := ch_ok (by norm_num)
  unfold VG TbG; dsimp only at z ⊢; split_ifs at z ⊢ with y
  · have d : (2 : ℝ) ^ 31 / Fintype.card FF ≤ (2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) / 2 ^ 192 := by rw [card_FF, Nat.cast_pow, Nat.cast_ofNat]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have l : (w.l0.L : ℝ) * (2 ^ (3 * (w.s.nb - 11 + 6)) + 2 ^ 31) ≤ 2 ^ 60 := by exact_mod_cast z.2.2
    refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) (Pn.knowU (by positivity) p c.1 c.2 ⟨h.2.1.1.trans_le h.2.1.2.1, h.2.1.2.2.1.trans (by rw [← h.2.1.1])⟩ (le_trans (by positivity) d)
      (by rw [← mul_div_assoc]; exact (div_le_div_of_nonneg_right l (by positivity)).trans (by norm_num)) φ64 φ_io (fun s ρ => show φ64 (w.d0 s ρ) = w.d0 s ρ by simp only [d0, TowerProofs.trunc]; split; exacts [φ_io _, map_zero _])
      (Rel := fun x => (w.N kl G x).Rel fun j => ek (x.getD j 0)) fun x W u n => (Wf.frontW_safe dE _ (wf_ok (frG h d _ _) ⟨if_neg (by simp [z.1]), (Nat.sub_add_cancel z.2.1).symm⟩ (fun q r _ v => if_neg (by simp [e y q r v, mbL])) le_rfl) (fun y => φ_sum _ (u y)) n).mono fun _ y => y.2))
    choose v t using fun y => φ_fix (u y); rw [show Pn.wd _ f = fun y => ek (v y) from funext t] at r
    exact ⟨_, ⟨f, a, fun _ => t _⟩, rows (x := (x.1.getD · 0)) hk (hG _) r⟩
  have l : (w.l0.L : ℝ) ≤ 2 ^ 29 := by exact_mod_cast z
  refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) (NarrowIop.knowU (bC_ok h _) ⟨rfl, by simp [NarrowIop.kd, Pn.k], rfl, rfl⟩ c.2 p _ (fun _ => frG h le_rfl _ _)
    (by rw [card_FF]; exact (mul_le_mul_of_nonneg_right l (by positivity)).trans (by norm_num)) φ64 φ_io w.s.φ_dc φ_sum))
  choose v t using fun y => φ_fix (u y); rw [show NarrowIop.wd _ f = fun y => ek (v y) from funext t] at r
  exact ⟨_, ⟨f, a, fun _ => t _⟩, rows (x := (x.1.1.getD · 0)) hk (hG _) r⟩
end Shw
/-- m = cm: a >= (1 + 1 / 2m) sqrt(n k), B >= (m + 1/2)^7 n^2 / (3 (k / n)^1.5) -/
def Ln.cntSeven (n : Ln) : Prop := let N := n.t * 2 ^ n.d; 3 ≤ n.cm ∧ (2 * n.cm + 1) ^ 2 * (N * n.k) ≤ (2 * n.cm * n.a) ^ 2 ∧ (2 * n.cm + 1) ^ 14 * N ^ 7 ≤ 9 * 2 ^ 14 * n.k ^ 3 * n.B ^ 2
def Ln.okM (n : Ln) (gf e : ℕ) : Prop := let N := n.t * 2 ^ n.d
  (n.g + n.t * n.d ≤ 64000 ∧ 0 < n.t ∧ 1 < n.a ∧ N ≤ 2 ^ 32 ∧ ((n.a - 1) ^ n.t * 2 ^ 192 + e * N ^ n.t) * 2 ^ 132 ≤ 2 ^ n.g * (N ^ n.t * 2 ^ 192)) ∧ (n.k ≤ n.a ∧ n.k ≤ 2 ^ n.m ∧ gf ≤ 64 ∧ n.B + n.L * 2 ≤ 2 ^ gf * 2 ^ 60) ∧
  (N : ℤ) * (n.a - (n.k - 1 : ℕ)) < (n.L + 1) * (n.a ^ 2 - N * (n.k - 1 : ℕ)) ∧ n.cntSeven
def chainM (gf : ℕ) : List Ln → Ln → Prop
  | [], n => n.okM gf n.t
  | n' :: r, n => n.okM gf (n'.L * (n.t + 1)) ∧ n.k = 2 ^ n'.R * n'.k ∧ n.m = n'.R + n'.m ∧ n'.L * (n'.L * 2 ^ n.m) ≤ 2 ^ 60 ∧ chainM gf r n'
instance (n : Ln) (gf e) : Decidable (n.okM gf e) := by unfold Ln.okM Ln.cntSeven; dsimp only; infer_instance
instance chainM.dec (gf) : ∀ r n, Decidable (chainM gf r n)
  | [], _ => by unfold chainM; infer_instance
  | n' :: r, _ => by unfold chainM; have := chainM.dec gf r n'; infer_instance
variable [Fintype HiddenFolds.Cl] {w : Shw}
theorem chG_le {ε δ : ℝ} : ∀ {g}, g ≤ 64 → δ ≤ 2 ^ g * ε → Draw ε δ (chG g)
  | 0, _, h => ch_le (by simpa using h)
  | g + 1, l, h => fun p u => (pr_mono fun c ⟨y, a, b⟩ => ⟨(nofun, y), by
      replace a : ite _ _ _ = _ := a; rw [qc, show (g + 1 + 0 * 0 + 63) / 64 = 1 by omega]; split_ifs at a ⊢; cases a; exact congrArg some (Prod.ext (funext nofun) rfl), b⟩).trans
      (qc_le (g := g + 1) (t := 0) (d := 0) (by omega) h (p ·.2) ((pr_equiv (Equiv.uniqueProd FF _) p).trans_le u))
/-- the coding fact at one level, for all rows at once -/
def Ln.M (n : Ln) : Prop := n.cntSeven → MCA ptE (n.t * 2 ^ n.d) n.k n.a n.B
theorem lvM {n : Ln} {e} (M : n.M) (h : n.okM w.s.gf e) (de) : w.pG.Lv (1 / 2 ^ 132) (n.lw de) ∧ ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin (n.t * 2 ^ n.d)), #I < n.a → (pr fun w => ∀ j, ps n.t n.d w j ∈ I) ≤ μ) ∧ Draw (1 / 2 ^ 132) (μ + e / Fintype.card FF) (qc n.g n.t n.d) := by
  obtain ⟨q, b, j, m⟩ := h; have p : w.pG.pK = ptE := funext pt_eq; have y : 0 < n.t * 2 ^ n.d := Nat.mul_pos q.2.1 (by positivity)
  refine ⟨⟨p ▸ ptE_inj q.2.2.2.1, ⟨b.1, b.2.1, q.2.2.1.le⟩, j, p ▸ M m, chG_le b.2.2.1 ?_⟩, ((n.a - 1 : ℕ) / (n.t * 2 ^ n.d : ℕ)) ^ n.t, by positivity, fun I hI => ?_, qc_le q.1 ?_⟩
  · have : (n.B : ℝ) + n.L * 2 ≤ 2 ^ w.s.gf * 2 ^ 60 := by exact_mod_cast b.2.2.2
    rw [card_FF]; exact (div_le_div_of_nonneg_right this (by positivity)).trans (by rw [mul_div_assoc]; norm_num)
  · have := q_strata q.2.2.1 (fun _ : Unit => n.t) (fun _ => 2 ^ n.d) (fun _ => rfl) y (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
    rw [Fintype.sum_unique, ← pr_equiv (Equiv.funUnique Unit _).symm] at this; exact (pr_mono fun w z _ j => z j).trans this
  · rw [card_FF, div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (e : ℝ)]; exact_mod_cast q.2.2.2.2
theorem chM : ∀ (r : List Ln) (n : Ln) de, (∀ x ∈ n :: r, x.M) → chainM w.s.gf r n → w.pG.Lv (1 / 2 ^ 132) (n.lw de) ∧ w.pG.Chu RecursiveVerifier.ch (1 / 2 ^ 132) (r.map (·.lw dE)) (n.lw de)
  | [], _, de, M, h => lvM (M _ (.head _)) h de
  | n' :: r, n, de, M, h => have a := lvM (M _ (.head _)) h.1 de; ⟨a.1, a.1.2.1.2, by simpa only [Nat.cast_mul, mul_div_assoc] using a.2, h.2.1, h.2.2.1, by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact ch_ok (by exact_mod_cast (Nat.mul_le_mul_right (2 ^ 132) h.2.2.2.1).trans (pow_add 2 60 132).ge), chM r n' dE (fun x m => M x (.tail _ m)) h.2.2.2.2⟩
/-- knowledge from M at the exponent-7 count -/
theorem knowM (M : ∀ x ∈ w.l0 :: w.ls, x.M) (h : chainM w.s.gf w.ls w.l0 ∧ w.okZ) {kl G} (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (e : w.s.k0 = 7 → ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * w.s.zb < 2 ^ (w.s.nb + 8)) :
    (w.VG kl G).Safe (1 / 2 ^ 132) (fun U o => ∃ v, w.TbG kl U o v ∧ RowsW w.s kl (G o.1.1) o.1.1 v) [] := Shw.knowC ⟨chM _ _ _ M h.1, h.2⟩ hk e hG
#print axioms knowM
end RecursiveVerifier
namespace RecursiveGate
open RecursiveVerifier TowerField TowerProofs
/-- the gate's levels, agreement and list, with the least m that the agreement allows and its count -/
def reSeven (n : Ln) : Ln := let N := n.t * 2 ^ n.d; let m := ((List.range' 3 200).find? fun m => (2 * m + 1) ^ 2 * (N * n.k) ≤ (2 * m * n.a) ^ 2).getD 0
  { n with cm := m, B := ((2 * m + 1) ^ 14 * N ^ 7 / (9 * 2 ^ 14 * n.k ^ 3) + 1).sqrt + 1 }
def shSeven (e : Array ℕ) : Shw := let w := shU e; ⟨w.s, reSeven w.l0, w.ls.map reSeven⟩
def countB (e : Array ℕ) : Bool := let w := shSeven e; decide (chainM w.s.gf w.ls w.l0)
section
variable {F E Q Q' M C S ι : Type} [Field F] [Field E] [Algebra F E] (χ : C → Option E) (u : ι → Lw E C S) (g : ι → ℕ)
theorem opu_B (P : Pn F E Q M C S) : ∀ (r : List ι) (L : Lw E C S) b, P.opu χ (r.map fun n => { u n with B := g n }) { L with B := b } = P.opu χ (r.map u) L
  | [], _, _ => rfl
  | _ :: r, _, _ => by funext l V A c; simp only [List.map_cons, Pn.opu, opu_B P r]
theorem VU_B (P : Pn F E Q M C S) (r : List ι) (L : Lw E C S) (b) : P.VU χ (r.map fun n => { u n with B := g n }) { L with B := b } = P.VU χ (r.map u) L := by funext f; simp only [Pn.VU, opu_B]
theorem VZ_B (Z : NarrowIop F E Q Q' M C S) (r : List ι) (L : Lw E C S) (b) : NarrowIop.VU { Z with B := b } χ (r.map fun n => { u n with B := g n }) { L with B := b } = Z.VU χ (r.map u) L := by funext f; simp only [NarrowIop.VU, opu_B]; rfl
end
attribute [local irreducible] Pn.VU NarrowIop.VU IOP.bind in
theorem VU_re (f g : Ln → ℕ) (w : Shw) (kl G) : let re := fun n : Ln => { n with cm := f n, B := g n }; Shw.VG ⟨w.s, re w.l0, w.ls.map re⟩ kl G = w.VG kl G := by
  intro re; unfold Shw.VG; dsimp only; rw [List.map_map, ← VU_B ch (Ln.lw · dE) g _ _ _ (g w.l0), ← VZ_B ch (Ln.lw · dE) g _ _ _ (g w.l0)]; rfl
/-- End result: the verifier of the words e, from the coding fact at the exponent-7 count -/
theorem know_shape [Fintype HiddenFolds.Cl] {e} (M : ∀ x ∈ (shSeven e).l0 :: (shSeven e).ls, x.M) (h : countB e = true) (z : (shU e).okZ) {kl G} (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (u : e[8]! = 7 → ∀ q r, 6 ≤ r / 128 % 8 → kl q r = [])
    (hG : ∀ x q r, ∀ y ∈ G x q r, y.1 + 256 * (shU e).s.zb < 2 ^ (e[0]! + 8)) : ((shU e).VG kl G).Safe (1 / 2 ^ 132) (fun U o => ∃ v, (shSeven e).TbG kl U o v ∧ RowsW (shU e).s kl (G o.1.1) o.1.1 v) [] :=
  by unfold countB shSeven at *; have a : e[8]! = (shU e).s.k0 ∧ e[0]! = (shU e).s.nb := ⟨rfl, rfl⟩; rw [a.1] at u; rw [a.2] at hG; generalize shU e = w at *; rw [← VU_re _ _ w]; exact knowM (w := ⟨w.s, reSeven w.l0, w.ls.map reSeven⟩) M ⟨of_decide_eq_true h, z⟩ hk u hG
/-- mca_of gives the hypothesis where its count is no larger -/
theorem M_of {n : Ln} {e} (h : n.ok e) (l : n.B ≤ (reSeven n).B) : (reSeven n).M := fun _ N u v => (HiddenFolds.mca_of _ _ _ (ptE_inj h.1.2.2.2.1) h.2.2.2 N u v).trans l
/-- the test on the rows under a key -/
def countK (key : LedgerRules.ChainCircuits.W4) (k : ByteArray) (S : Array LedgerRules.BackendDecider.Sp) : Bool := LedgerRules.BackendDecider.regKeyWide k S = LedgerRules.BackendDecider.ws4 key && (S.toList.map (·.e)).eraseDups.all fun e => e[3]! / 2 % 2 = 0 ∧ shB e ∧ countB e
#print axioms know_shape
#print axioms Shw.VG_eq
end RecursiveGate

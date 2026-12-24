import TowerProofs.SkipHypotheses
import TowerProofs.PowerPublicWeights
import TowerProofs.ProgramCheckTables
/-! The layer evaluators are exact, and the reference verifier computes them (HP for plain layers, HS for skip layers). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt IndexMaps
attribute [local irreducible] instFintypeQ
noncomputable def plE (L : KL) (P : SlotProgramsModel.Prog) (nt : ℕ) : PlE Q where
  C l al p r := TowerProofs.ip 7 (Sys.tp ((L.sys P).c l) al p) (Sys.pf (fiP L.ne (9 + nt)) r ((L.sys P).ct l))
  W l al p q := mle q fun x => Sys.tp ((L.sys P).t l) al p x + al ^ 3 * if (L.sys P).out x then eqT p x else 0
  U l al p r := mle r (Sys.tp ((L.sys P).w l) al p)
  w _ := wPs L.g L.C nt
theorem plE_exact {L : KL} (P) {nt} (h : 4 ≤ L.ne ∧ nt ≤ L.ne ∧ L.g ≤ nt ∧ L.C ≤ 2 ^ (nt - L.g) ∧ 11 + L.g ≤ L.nJ) : (plE L P nt).Exact (L.sys P) (9 + nt) (fiP L.ne (9 + nt)) L.nJ :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ j a b => wP_ext j a b h⟩
noncomputable def sysE (L : KL) (P : SlotProgramsModel.Prog) (c : LC Q) : SysE Q where
  C l al p z r := TowerProofs.ip 7 (Sys.tp ((L.sys P).c l) al p) ((L.sys P).fl c z r ((L.sys P).ct l))
  W l al p q b := ∑ z ∈ range 64, folds q (fun x => Sys.tp ((L.sys P).t l) al p x + al ^ 3 * if (L.sys P).out x then eqT p x else 0) (rev6 z) * b z
  U l al p r := mle r (Sys.tp ((L.sys P).w l) al p)
  w _ z := wLs L.g L.C (c.lag 7 z) c.RV
theorem sysE_exact {L : KL} (P c) (h : 4 ≤ L.ne ∧ L.g ≤ L.ne ∧ L.C ≤ 2 ^ (L.ne - L.g) ∧ 11 + L.g ≤ L.nJ) : (sysE L P c).Exact (L.sys P) c L.nJ :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ j a b => wL_ext _ _ j a b h⟩
theorem lag_one {c : LC Q} (h : c.OK) (z) : ∑ d ∈ range 128, c.lag 7 z d = 1 := by
  obtain ⟨P, a, b⟩ : Deg 127 fun z => ∑ d ∈ range 128, c.lag 7 z d - 1 := (Deg.sum _ fun d m => c.lag_deg 7 d (mem_range.mp m)).sub (Deg.const _)
  have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := fun d : Fin 128 => c.om d) (fun d e q => by_contra fun n => zero_ne_one
    ((prod_eq_zero (i := e.1) (mem_erase.mpr ⟨fun x => n (Fin.ext x).symm, mem_range.mpr e.2⟩) (sub_eq_zero.mpr q)).symm.trans (h.n7 d d.2)))
    (fun d => by rw [b, sub_eq_zero]; simpa using c.lag_sum (m := 7) d.2 (h.n7 d d.2) fun _ => 1) (by rw [Fintype.card_fin]; omega)
  exact sub_eq_zero.mp ((b z).symm.trans (by rw [this, Polynomial.eval_zero]))
theorem le_lg (n) : n ≤ 2 ^ lg n := by
  unfold lg; split
  · simpa
  · have := Nat.lt_log2_self (n := n - 1); omega
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) (f : Fmt)
def Lag (c : LC Q) (z : Q) (o : LV) : Prop := o.length = 128 ∧ ∀ d < 128, C.D (g o d) = c.lag 7 z d
/-- HS for any list o of Lagrange weights -/
structure HS' (c : LC Q) (e : SysE Q) : Prop where
  c' : ∀ l < 4, ∀ al (rho o : LV) z, rho.length = f.NE + 13 → C.Lag c z o → e.C l (C.D al) ((C.dl rho).drop f.NE) z ((C.dl rho).take f.NE) =
    C.D (tabT (7 + l) (FP f.NE rho al [1] (f.cfv l (f.euS rho) ((R 64).map fun k => g o (2 * k) + g o (2 * k + 1)))))
  W : ∀ l < 4, 0 < l → ∀ al (rho q b : LV) (b' : ℕ → Q), rho.length = f.NE + 13 → q.length = 7 → (∀ i < 64, b' i = C.D (g b i)) →
    e.W l (C.D al) ((C.dl rho).drop f.NE) (C.dl q) b' = C.D (tabT (3 + l) (FP f.NE rho al b (eqt q)))
  fin : ∀ l < 4, ∀ al (rho o s : LV) z v, rho.length = f.NE + 13 → C.Lag c z o → s.length = IndexMaps.ns l → C.RL f l ⟨v, FP f.NE rho al [] [], (f.reT rho).drop (f.NE - f.gg), [g s 0, g s 1], f.euS rho, o⟩
    ⟨C.D v, fun r => e.U l (C.D al) ((C.dl rho).drop f.NE) (C.dl s ++ r), e.w l z ((C.dl rho).take f.NE) (C.dl s), fun _ => 0⟩
/-- side conditions: tables 0..10 are tabN, the format's numbers and constants are the lane's -/
structure Fit (L : KL) (P : SlotProgramsModel.Prog) : Prop where
  tv : ∀ t < 11, ∀ F, C.tv t F = SlotProgramsModel.tabN t fun i y => (F.getD i []).getD y 0
  num : f.gg = L.g ∧ f.neu = L.C ∧ f.C = L.C ∧ 0 < L.C ∧ 4 * L.C ≤ f.nU ∧ f.gg + 1 ≤ f.LN
  ct : ∀ l < 4, ∀ y < 128, ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y
variable {C f}
theorem eqt_k (v : LV) {k i} (a : v.length = k) (b : i < 2 ^ k) : C.D (g (eqt v) i) = et (C.dl v) i := (eqt_full v).2 i (a ▸ b)
theorem d_flat' (e : LV) {m} (h : e.length = m) (p : 0 < m) : ∀ (s : LV) (i), C.D (g (s.flatMap fun x => e.map (x * ·)) i) = C.D (g s (i / m)) * C.D (g e (i % m))
  | [], _ => by simp [g]
  | x :: s, i => by
    rw [List.flatMap_cons, g]
    by_cases l : i < m
    · rw [List.getD_append _ _ _ _ (by simpa [h] using l), Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]; simp [g, h, l]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← g, d_flat' e h p s, List.length_map, h, Nat.div_eq_sub_div p (not_lt.mp l), Nat.mod_eq_sub_mod (not_lt.mp l)]; rfl
theorem at_FP {n} {rho : LV} (l : rho.length = n + 13) (al a b) : ProgramTables.At (fun i y => (((FP n rho al a b).map C.dl).getD i []).getD y 0) (C.D al) ((C.dl rho).drop n) where
  len := by simp [dl_len, l]
  x0 i h := (D_g ..).symm.trans ((eqt_k _ (k := 6) (by simp [sl, l]) h).trans (by rw [sl, List.take_of_length_le (by simp [l]), List.drop_drop, dl, dl, List.map_drop]; rfl))
  x2 i h := (D_g ..).symm.trans ((eqt_k _ (k := 7) (by simp [sl, l]) h).trans (by rw [sl, dl, dl, List.map_take, List.map_drop]; rfl))
  x5 i h := (D_g ..).symm.trans ((pw_spec al (by omega)).2 i h)
  one := ⟨rfl, rfl, rfl⟩
theorem eql_k (r : LV) {c i} (h : i < c) : C.D (g (eql r c) i) = eqT (C.dl r) i := WeightExact.d_eql _ _ _ h
theorem f_om (x) : f.om x = TowerProofs.om f.CB x := by
  have : ∀ n, (List.range n).foldl (fun s i => if x.testBit i then s + f.CB i else s) 0 = ∑ i ∈ range n, if x.testBit i then f.CB i else 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ, List.foldl_cons, List.foldl_nil]; split <;> simp
  exact this 32
/-- the Lagrange weights as the code computes them -/
theorem lag_o {c : LC Q} (hC : Cantor f.CB) (e : c.om = TowerProofs.om f.CB) (z) (n : C.NZ z) : (∀ d < 256, c.lag 8 (C.D z) d = (C.D (sT z) + 1) * C.D (g (f.LT z) d)) ∧ ∀ d < 128, c.lag 7 (C.D z) d = C.D (g (f.LT z) d) := by
  have v : C.D (sT z) = (fun s => s + s ^ 2)^[7] (C.D z) := by simp [sT, R, List.range_succ]
  have k : ∀ d < 256, c.lag 8 (C.D z) d * (C.D z + c.om d) = C.D (sT z) + C.D (sT z) ^ 2 := fun d h => by
    have := lag_div hC c.RV c.TH (m := 8) (by omega) h (C.D z); rwa [Function.iterate_succ_apply', ← v, ← e] at this
  have ne : ∀ d < 256, C.D z + c.om d ≠ 0 := fun d h x => n (by rw [D_add, D_fr, add_comm, pow_one, ← k d h, x, mul_zero])
  have t : ∀ d < 256, C.D (g (f.LT z) d) = C.D (sT z) * (C.D z + c.om d)⁻¹ := fun d h => by rw [Fmt.LT, R, g_map _ h, D_div, D_add, D_con, f_om, e]
  refine ⟨fun d h => by rw [t d h, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ (ne d h), k d h]; ring, fun d h => ?_⟩
  have := lag_div hC c.RV c.TH (m := 7) (by omega) h (C.D z)
  rw [← v, ← e] at this
  rwa [t d (by omega), eq_mul_inv_iff_mul_eq₀ (ne d (by omega))]
variable {L : KL} {P A TB} (F : C.Fit f L P)
include F
theorem u_eq {l n} (hl : l < 4) {rho s r : LV} (a : rho.length = n + 13) (b : s.length = IndexMaps.ns l) (c : r.length = 11) (al v x y z) :
    mle (C.dl s ++ C.dl r) (Sys.tp ((L.sys P).w l) (C.D al) ((C.dl rho).drop n)) = C.D (uL l ⟨v, FP n rho al [] [], x, [g s 0, g s 1], y, z⟩ r) := by
  have ls := dl_len (C := C) s
  refine (ProgramTables.tab_wide_mle (at_FP a al (eqt (r.drop 5)) _) hl (by simp [dl_len, b, c]) (fun i h => (D_g ..).symm.trans ?_) fun i h => (D_g ..).symm.trans ?_).symm.trans ((F.tv l (by omega) _).symm.trans (D_tab ..).symm)
  · have e := et_blk (r := C.dl s ++ (C.dl r).take 5) (s := 5) (by simp [dl_len, c]) (i % 32) (i / 32) (Nat.mod_lt _ (by omega))
    rw [show i % 32 + 2 ^ 5 * (i / 32) = i by omega, show (C.dl s ++ (C.dl r).take 5).length - 5 = (C.dl s).length by simp [dl_len, c], List.drop_left, List.take_left] at e
    rw [d_flat' _ (m := 32) (by rw [(eqt_full (C := C) _).1]; simp [c]) (by omega), eqt_k (r.take 5) (k := 5) (i := i % 32) (by simp [c]) (Nat.mod_lt _ (by omega)), ← b, ← ls, List.take_length_add_append, mul_comm]
    refine Eq.trans (congrArg₂ _ (by rw [dl, List.map_take]; rfl) ?_) e.symm
    unfold IndexMaps.ns at b h; split_ifs at b h ⊢
    · obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp b; exact eqt_k _ (k := 2) rfl (by omega)
    · rw [List.length_eq_zero_iff.mp b, show i / 32 = 0 by omega]; rfl
  · rw [eqt_k _ (k := 6) (by simp [c]) h, ← b, ← ls, List.drop_length_add_append, dl, List.map_drop]; rfl
theorem lay {l} {rl eu s RS : LV} {re : List Q} (j) (a : C.dl rl = re.drop (re.length - f.gg) ∧ f.gg ≤ re.length) (b : s.length = IndexMaps.ns l)
    (c : eu.length ≤ f.neu ∧ ∀ u < f.neu, C.D (g eu u) = et (re.take (re.length - f.gg)) u) (d : RS.length = f.LN + 10) :
    wE L.g L.C re (C.dl s) j (C.dl RS) = C.E j rl (RS.drop 9) * C.E j [g s 0, g s 1] (RS.drop (9 + f.gg)) * C.D (ip eu (f.T0 RS) 0 j) := by
  obtain ⟨n1, n2, -, n4, n5, n6⟩ := F.num
  have lp : (C.dl RS).length = f.LN + 10 := (dl_len _).trans d
  rw [← n1, ← n2, D_ip _ _ _ _ f.neu ((min_le_left ..).trans c.1), D_0, add_zero, wE, E, E, WeightExact.ee_take _ _ _ (by simp; omega), a.1]
  refine congrArg₂ _ (congrArg₂ _ (by rw [dl, dl, List.map_drop]) ?_) (sum_congr rfl fun u m => ?_)
  · rw [show C.dl (RS.drop (9 + f.gg)) = (C.dl RS).drop (9 + f.gg) from List.map_drop]
    unfold IndexMaps.ns at b; split_ifs at b
    · obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp b
      rw [ee_sum j rfl (by simp [lp, dl_len]; omega), WeightExact.ee_take _ _ _ (by simp [dl_len])]; rfl
    · rw [List.length_eq_zero_iff.mp b, TowerProofs.Lv.drop_cons (η := C.dl RS) (by omega), TowerProofs.Lv.drop_cons (η := C.dl RS) (j := 9 + f.gg + 1) (by omega)]; simp [dl, g, ee, eqP, tenE, et, eqT, CharTwo.sub_eq_add]
  · have := mem_range.mp m
    rw [c.2 u this, T0, eql_k _ (by omega), sl, List.take_of_length_le (l := RS.drop _) (by simp; omega), dl, dl, List.map_drop]
omit F in
theorem ic_eq (RS : LV) : C.dl (icT RS) = ic (C.dl RS) := by simp only [dl, icT, List.map_map, ic, pick]; exact List.map_congr_left fun _ _ => D_g ..
theorem eu_ok {r : LV} : (eqt r f.neu).length ≤ f.neu ∧ ∀ u < f.neu, C.D (g (eqt r f.neu) u) = et (C.dl r) u :=
  ⟨by rw [WeightExact.l_eqt _ (by have := F.num; omega)]; exact min_le_left .., fun _ => WeightExact.d_eqt _ _ _⟩
theorem hp (h : L.OK P A TB) (pl : f.pl = true) (nt : f.NT ≤ L.ne) : C.HP f (plE L P f.NT) := by
  obtain ⟨n1, n2, n3, -⟩ := F.num
  have e : f.NT = lg f.neu + f.gg := rfl
  refine ⟨fun l hl al rho n => ?_, fun l hl l0 al rho q n m => ?_, fun l hl al rho s v n m => ⟨rfl, fun r k => ⟨u_eq F hl n m k .., rfl⟩, fun j _ RS k => ?_⟩⟩
  · refine (ProgramTables.tab_coeff_ip (at_FP n ..) hl (fun y hy => (D_g ..).symm.trans ?_) rfl).symm.trans ((F.tv _ (by omega) _).symm.trans (D_tab ..).symm)
    have q : ∀ k ∈ range 64, C.D (g (eqt (sl rho (3 + f.NT) 6)) k) = et (C.dl (sl rho (3 + f.NT) 6)) k := fun k m => eqt_k _ (k := 6) (by simp [sl]; omega) (mem_range.mp m)
    have o := WeightExact.et_one (C.dl (sl rho (3 + f.NT) 6)); rw [show (C.dl (sl rho (3 + f.NT) 6)).length = 6 by simp [dl_len, sl]; omega] at o
    rw [KL.cf_plain h (by simp [dl_len]; omega) ⟨nt, by omega, by rw [← n1, ← n2, e, Nat.add_sub_cancel]; exact le_lg _⟩, Cx.D, WeightExact.d_cfv _ _ f hy (F.ct l hl y hy) _ ((sum_congr rfl q).trans o), n3]
    refine sum_congr rfl fun t m => congrArg₂ _ (((eu_ok F).2 t (n2 ▸ mem_range.mp m)).trans ?_) (sum_congr rfl fun k m => congrArg (· * _) ((q k m).trans ?_))
    · rw [List.drop_take, List.take_take, min_eq_left (by omega), ← n1, sl, dl, dl, List.map_take, List.map_drop]
    · rw [List.drop_take, show 9 + f.NT - (3 + f.NT) = 6 by omega, sl, dl, dl, List.map_take, List.map_drop]
  · exact (ProgramTables.tab_sum_mle (at_FP n ..) l0 hl ((dl_len _).trans m) (fun i k => (D_g ..).symm.trans ((eqt_k _ (k := 7) (by simp [m]) k).trans (by rw [dl, List.map_take]; rfl)))
      fun i k => (D_g ..).symm.trans ((eqt_k _ (k := 6) (by simp [m]) k).trans (by rw [dl, List.map_drop]; rfl))).symm.trans ((F.tv _ (by omega) _).symm.trans (D_tab ..).symm)
  · have lr : ((((C.dl rho).take (9 + f.NT)).drop 3).take f.NT).length = f.NT := by simp [dl_len]; omega
    refine (mul_comm _ _).trans (congrArg₂ _ (lay F j ⟨?_, by omega⟩ m ⟨(eu_ok F).1, fun u x => ((eu_ok F).2 u x).trans ?_⟩ k) ?_)
    · rw [lr, List.drop_take, List.drop_drop, List.drop_take, List.take_take, min_eq_left (by omega), sl, dl, dl, List.map_take, List.map_drop]; congr 2 <;> omega
    · rw [lr, List.take_take, List.drop_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega), sl, dl, dl, List.map_take, List.map_drop]
    · rw [if_pos pl, E, ic_eq, List.drop_take, List.take_take, min_eq_left (by omega), show 9 + f.NT - (3 + f.NT) = 6 by omega]
      simp only [dl, sl, List.map_append, List.map_take, List.map_drop]
theorem hs' (h : L.OK P A TB) {c : LC Q} (hc : c.OK) (pl : f.pl = false) (ne : f.NE = L.ne ∧ L.g ≤ L.ne ∧ L.C ≤ 2 ^ (L.ne - L.g)) (rv : ∀ i < 4, f.v i = c.RV i) : C.HS' f c (sysE L P c) := by
  obtain ⟨n1, n2, n3, -⟩ := F.num
  have := h.ne.1
  have re : ∀ rho : LV, rho.length = f.NE + 13 → ((C.dl rho).take f.NE).length = f.NE ∧ (C.dl (f.reT rho)).length = f.NE ∧
      ((C.dl rho).take f.NE).drop (f.NE - 4) ++ ((C.dl rho).take f.NE).take (f.NE - 4) = C.dl (f.reT rho) := fun rho n => ⟨by simp [dl_len, n], by simp [dl_len, reT, sl, n]; omega, by
    rw [List.drop_take, List.take_take, min_eq_left (by omega), show f.NE - (f.NE - 4) = 4 by omega]; simp only [dl, reT, sl, List.map_append, List.map_take, List.map_drop]⟩
  refine ⟨fun l hl al rho o z n a => ?_, fun l hl l0 al rho q b b' n m a => ?_, fun l hl al rho o s z v n a m => ⟨rfl, fun r k => ⟨u_eq F hl n m k .., rfl⟩, fun j _ RS k => ?_⟩⟩
  · refine (ProgramTables.tab_coeff_ip (at_FP n ..) hl (fun y hy => (D_g ..).symm.trans ?_) rfl).symm.trans ((F.tv _ (by omega) _).symm.trans (D_tab ..).symm)
    have q : ∀ k ∈ range 64, C.D (g ((R 64).map fun k => g o (2 * k) + g o (2 * k + 1)) k) = c.lag 7 z (2 * k) + c.lag 7 z (2 * k + 1) := fun k m => by
      have := mem_range.mp m; rw [R, g_map _ this, D_add, a.2 _ (by omega), a.2 _ (by omega)]
    have o := lag_one hc z; rw [show 128 = 2 ^ (6 + 1) from rfl, sum_pow] at o
    rw [KL.cf_skip h hc ((re rho n).1.trans ne.1) ne.2, Cx.D, WeightExact.d_cfv _ _ f hy (F.ct l hl y hy) _ ((sum_congr rfl q).trans o), n3, ← ne.1, (re rho n).2.2]
    exact sum_congr rfl fun t m => congrArg₂ _ (((eu_ok F).2 t (n2 ▸ mem_range.mp m)).trans (by rw [← n1, dl, dl, List.map_take])) (sum_congr rfl fun k m => congrArg (· * _) (q k m))
  · exact (ProgramTables.tab_sum_exact (at_FP n ..) l0 hl ((dl_len _).trans m) (fun i k => (D_g ..).symm.trans (eqt_k _ (k := 7) m k)) fun i k => (D_g ..).symm.trans (a i k).symm).symm.trans
      ((F.tv _ (by omega) _).symm.trans (D_tab ..).symm)
  · show wLs _ _ _ _ _ _ _ _ = _
    rw [wLs, (re rho n).1, (re rho n).2.2, mul_assoc, wL, if_neg (by simp [pl])]
    refine congrArg₂ _ (lay F j ⟨by rw [(re rho n).2.1, dl, dl, List.map_drop], by rw [(re rho n).2.1]; omega⟩ m ⟨(eu_ok F).1, fun u x => ((eu_ok F).2 u x).trans (by rw [(re rho n).2.1, dl, dl, List.map_take])⟩ k) (congrArg₂ _ ?_ ?_)
    · rw [D_ip _ _ _ _ 128 ((min_le_left ..).trans a.1.le), D_0, add_zero]
      exact sum_congr rfl fun d x => by rw [a.2 d (mem_range.mp x), eql_k ((icT RS).drop 2) (by simpa [icT] using x), ← ic_eq, dl, dl, List.map_drop]
    · rw [D_sum, List.map_map]
      refine Eq.trans (sum_congr rfl fun i x => ?_) (sum_R 4 _).symm
      rw [Function.comp, D_sc, sq_eq, rv i (mem_range.mp x), eql_k ((icT RS).take 2) (by simpa [icT] using x), ← ic_eq, dl, dl, List.map_take]
theorem hs (h : L.OK P A TB) {c : LC Q} (hc : c.OK) (hC : Cantor f.CB) (e : c.om = TowerProofs.om f.CB) (pl : f.pl = false) (ne : f.NE = L.ne ∧ L.g ≤ L.ne ∧ L.C ≤ 2 ^ (L.ne - L.g))
    (con : ∀ i < 4, c.TH i = f.th i ∧ c.RV i = f.v i) : C.HS f c (sysE L P c) :=
  have k := hs' F h hc pl ne fun i x => (con i x).2.symm
  have o : ∀ z, C.NZ z → C.Lag c (C.D z) ((f.LT z).take 128) := fun z n => ⟨by simp [Fmt.LT, R], fun d x => by rw [(lag_o hC e z n).2 d x]; simp [g, List.getD, List.getElem?_take_of_lt x]⟩
  ⟨con, lag_o hC e, fun l a al z rho n b => k.c' l a al rho _ _ b (o z n), fun l a b al rho q y u v _ => k.W l a b al rho q y _ u v fun _ _ => rfl, fun l a al z rho s v n b y => k.fin l a al rho _ s _ v b (o z n) y⟩
#print axioms hp
#print axioms hs
end Cx
end TowerProofs.ReferenceVerifier

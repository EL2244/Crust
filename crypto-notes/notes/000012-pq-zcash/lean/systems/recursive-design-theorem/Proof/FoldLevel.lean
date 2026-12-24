import Proof.WholeMessages
import Proof.ReedSolomonRows
import Proof.KernelShapes
/-! One level: the columns that pass are the table's places on the fold. -/
open Finset Classical
set_option linter.deprecated false
namespace ReadStatement
open TowerProofs TowerProofs.HiddenFolds TowerField RecursiveVerifier RecursiveGate LedgerRules.BackendDecider RecursiveVerifier.ProductDecider
noncomputable def t3 (F : ℕ → FF) (o : ℕ) : FF := F o + F (o + 1) * yF + F (o + 2) * yF ^ 2
theorem t3_inj {a b : ℕ → U} {o p} (e : t3 (eu ∘ a) o = t3 (eu ∘ b) p) : ∀ j < 3, a (o + j) = b (p + j) := fun j l => by
  have := φ_inj (x := ⟨a o, a (o + 1), a (o + 2)⟩) (y := ⟨b p, b (p + 1), b (p + 2)⟩) e; injection this; interval_cases j <;> assumption
theorem t3_sur (y : FF) : ∃ a : ℕ → U, t3 (eu ∘ a) 0 = y := have ⟨t, e⟩ := iF_sur y; ⟨([⟨t.1⟩, ⟨t.2⟩, ⟨t.3⟩].getD · 0), by rw [← e]; simp only [t3, iF, eu, ek, Function.comp, zero_add, List.getD_cons_zero, List.getD_cons_succ]⟩
theorem t3_ev (k x) (F : ℕ → ℕ → FF) (o) : t3 (fun j => (cmb XP k (F j)).eval x) o = (cmb XP k fun i => t3 (F · i) o).eval x := by
  simp only [t3, cmb_ev, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
/-- an element row is three word rows -/
theorem ev_split {q k} (a : q < 2 ^ 24) (b : k ≤ 2 ^ 32) {t : ℕ → ℕ → U} {d : ℕ → U} {o} (e : (cmb XP k fun i => t3 (fun j => eu (t j i)) o).eval (ptE q) = t3 (eu ∘ d) o) : ∀ j < 3, (cmb XP k fun i => eu (t (o + j) i)).eval (ptE q) = eu (d (o + j)) := fun j l => by
  rw [← t3_ev k _ fun j i => eu (t j i)] at e; simp only [← eu_ev a b] at e ⊢; exact congrArg eu (t3_inj (a := fun j => evU q k (t j)) e j l)
variable (w : Shw) (l : ℕ) (e c : List K)
noncomputable def Dk (j : ℕ) : FF := if l ≠ 0 then ek (c.getD j 0) else if j < w.s.R then w.s.un e c j else if j < 2 ^ w.s.k0 then 0 else w.s.un e c (w.s.R + (j - 2 ^ w.s.k0))
/-- the fold of a column by the coins r, y -/
noncomputable def Fo (r : List FF) (y : FF) : FF := mle r (fun j => if l = 0 then Dk w l e c j else t3 (Dk w l e c) (3 * j)) + if l = 0 ∧ w.s.zk then y * t3 (Dk w l e c) (2 ^ (lv w l).R) else 0
variable {w l e c} {p : ℕ} (h : Fit w p) (u : l ≤ w.ls.length)
theorem ok_all : ∀ {r n}, chainU r n → ∀ m ∈ n :: r, ∃ e, m.okU e
  | [], _, k => List.forall_mem_singleton.2 ⟨_, k⟩
  | _ :: _, _, k => List.forall_mem_cons.2 ⟨⟨_, k.1⟩, ok_all k.2.2.2.2⟩
include h u
theorem lv_ok : ∃ e, (lv w l).okU e := ok_all h.1.1.1 _ (by rw [lv, List.getD_eq_getElem _ _ (by simpa)]; exact List.getElem_mem _)
theorem lv_z : let n := lv w l; n.t * 2 ^ n.d ≤ 2 ^ 24 ∧ n.k ≤ n.a ∧ n.a ≤ n.t * 2 ^ n.d := have ⟨_, o⟩ := lv_ok h u; ⟨(h.2.2.2 l u).1, o.2.2.2.2.1, o.2.2.2.2.2.1⟩
theorem tdw_eq : tdw w l = ((lv w l).t, (lv w l).d, if l = 0 then w.s.ns + w.s.R + 3 * w.s.zk.toNat else rw w l) := by
  cases l; rfl; simp [tdw, Shw.shU, lv, rw, show _ < w.ls.length from u]
omit u in
theorem ns0 : w.s.zk = false → w.s.ns = 0 := by have := h.1.2; unfold SzU at this; split at this; exacts [fun _ => this.2.2.1, this.1.2.2.2.2.2]
omit u in
theorem pow_k0 : 2 ^ (8 - w.s.k0) * 2 ^ w.s.k0 = 256 := by rw [← pow_add, Nat.sub_add_cancel h.1.1.2.1.2.1]; rfl
theorem ix_on : ∀ y < rw w l * (lv w l).k, ∃ j < rw w l, ∃ i < (lv w l).k, ixU w p l j i = y := fun y b => by
  have r := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt b); unfold ixU
  cases l; swap; exact ⟨_, Nat.mod_lt y r, _, Nat.div_lt_of_lt_mul b, (if_pos (Nat.succ_ne_zero _)).trans (Nat.mod_add_div ..)⟩
  have k := pow_k0 h; have z : w.s.zk.toNat ≤ 1 := Bool.toNat_le _
  simp only [rw, lv, List.getD_cons_zero, h.2.1.2.2.2, if_true, ne_eq, not_true, if_false] at b ⊢; have o := Nat.two_pow_pos (8 - w.s.k0)
  generalize 2 ^ (8 - w.s.k0) = a at *; generalize 2 ^ w.s.k0 = t at *; generalize w.s.zb = s at *; rw [add_mul, ← mul_assoc, mul_comm t, k] at b
  by_cases g : y < 256 * (p + s)
  · have m : y % 256 / a < t := Nat.div_lt_of_lt_mul (by omega); have n := Nat.mod_lt (y / 256 + s) (show 0 < p + s by omega); have v := Nat.mod_lt (y % 256) o
    refine ⟨y % 256 / a, by omega, y % 256 % a + a * ((y / 256 + s) % (p + s)), by nlinarith, ?_⟩
    rw [if_pos m, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ o, Nat.div_eq_of_lt v, zero_add, Nat.mod_add_mod, Nat.mod_add_div, add_assoc, add_comm s, Nat.add_mod_right, Nat.mod_eq_of_lt (a := y / 256) (by omega)]; omega
  · obtain z | z : w.s.zk.toNat = 0 ∨ w.s.zk.toNat = 1 := by omega
    all_goals rw [z] at b ⊢
    exacts [by omega, ⟨t + (y - 256 * (p + s)) % 3, by omega, (y - 256 * (p + s)) / 3, by omega, by rw [if_neg (by omega)]; omega⟩]
theorem dec_eq {x : ℕ → U} (a : l = 0 → w.s.zk → ∀ j < w.s.R + 2 + w.s.ns, (x (at8 (8 + j))).toBitVec = e.getD j 0) (b : ∀ j < (tdw w l).2.2, (x (14 * (hb w l + 1) + at8 j)).toBitVec = c.getD j 0) :
    ∀ j < rw w l, eu (decU w l j x) = Dk w l e c j := fun j m => by
  rw [tdw_eq h u] at b; unfold decU Dk; dsimp only; split; rw [eu, b j (by rwa [if_neg ‹_›])]
  obtain rfl : l = 0 := by omega
  have : ∀ r < w.s.R + 3 * w.s.zk.toNat, eu (w.s.ns.fold (fun i _ u => u ^^^ RowChecker.kU (x (at8 (8 + r + i))) (x (14 * (hb w 0 + 1) + at8 i))) (x (14 * (hb w 0 + 1) + at8 (w.s.ns + r)))) = w.s.un e c r := fun r v => by
    rw [eu_fold, Shp.un, eu, b _ (by simp; omega)]; refine congrArg _ (sum_congr rfl fun i n => ?_); have n := mem_range.1 n
    have z : w.s.zk := by_contra fun z => by have := ns0 h (by simpa using z); omega
    rw [eu_mul, eu, eu, add_assoc, a rfl z _ (by simp [z] at v; omega), b _ (by simp; omega)]
  rw [rw, if_pos rfl] at m; split_ifs; exacts [this _ (by omega), ek_0, this _ (by omega)]
/-- coins and next message as pass reads them -/
def coA (w : Shw) (l : ℕ) : ℕ := if l = 0 then rowEval w else segAt w (l - 1) + 2
noncomputable def co (z : Shown) (a : ℕ) : FF := t3 (eu ∘ (z.ctx.getD · 0)) (4 * a + min (shw z.kind).s.gf 1)
noncomputable def nx (z : Shown) (l : ℕ) (v : Table) (i : ℕ) : FF := t3 (eu ∘ ((if l = (shw z.kind).ls.length then z.ctx.drop 1024 else v).getD · 0)) (3 * i)
variable {z : Shown} (k : shw z.kind = w) {v : Table}
include k
theorem pass_iff {q} (a : q < 2 ^ 24) {y} (d : ∀ j < rw w l, eu (decU w l j ((raw y).getD · 0)) = Dk w l e c j) : passN z l v q (raw y) = true ↔ (∀ x ∈ y, plain x.t x.lf) ∧
    Fo w l e c (Rn (lv w l).R fun i => co z (coA w l + i)) (co z (coA w l + (lv w l).R)) = (cmb XP (lv w l).k (nx z l v)).eval (ptE q) := by
  have b := lv_z h u; subst k
  simp only [passN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, raw_len, Nat.mul_div_cancel_left _ (show 0 < 14 by omega), Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  refine and_congr (by rw [List.forall_mem_iff_getElem]; exact forall₂_congr fun j n => by rw [raw_at (by omega) _ _ _ (List.getElem?_eq_getElem n), ← add_zero (14 * j), raw_at (by omega) _ _ _ (List.getElem?_eq_getElem n)]; rfl)
    ((Function.Injective.eq_iff fun _ _ => φ_inj).symm.trans (Eq.congr ?_ ?_))
  · have r : (lv (shw z.kind) 0).R = (shw z.kind).s.k0 := h.1.1.2.1.1
    rw [φ_add, ProductDecider.φ_sum, Fo, mle_eq, ip, RareEvents.Rn_len]; refine congrArg₂ _ (sum_congr rfl fun j m => ?_) ?_
    · have m := mem_range.1 m; rw [φ_mul, φ_eq]; refine congrArg₂ _ (by simp only [ls, Array.toList_map, Array.toList_range, List.map_map]; rfl) ?_
      unfold rw at d; split_ifs at d ⊢ with g; subst g; exact (φ_kf _).trans (d j (by rw [r] at m; omega))
      rw [t3, ← d _ (by omega), ← d _ (by omega), ← d _ (by omega)]; rfl
    · split; swap; exact φ_0
      obtain ⟨rfl, g⟩ := ‹_ ∧ _›; simp only [rw, g, if_true, Bool.toNat_true] at d; rw [φ_mul, t3, r, ← d _ (by omega), ← d _ (by omega), ← d _ (by omega)]; rfl
  · unfold nx; generalize (if l = _ then _ else v) = g; refine Eq.trans ?_ ((t3_ev _ _ (fun j i => eu (g.getD (3 * i + j) 0)) 0).trans (by simp only [t3, Function.comp, zero_add, add_zero]; rfl))
    simp only [← eu_ev a (show (lv (shw z.kind) l).k ≤ _ by omega)]; rfl
variable {f : Cf} {C : Set Call} (n : C.InjOn (f · |>.1)) {d : W} {x t} (hd : Pth (Ac f C) (.replicate (hb w l) 0) d (x :: t)) {r : RecursiveVerifier.WholeMessageStep.Wi} (rt : x.q = eW.symm (RecursiveVerifier.WholeMessageStep.w4 (RecursiveVerifier.WholeMessageStep.ms r) 4))
  (ky : l = 0 → w.s.zk → ∀ j < w.s.R + 2 + w.s.ns, ((raw (x :: t)).getD (at8 (8 + j)) 0).toBitVec = e.getD j 0)
include n hd rt ky
theorem level {I : Finset (Fin ((lv w l).t * 2 ^ (lv w l).d))} (a : (lv w l).a ≤ #I) (i : ∀ q, q ∈ I ↔ ∃ c, Opa (Ac f C) (tdw w l) r q c ∧
      Fo w l e c (Rn (lv w l).R fun i => co z (coA w l + i)) (co z (coA w l + (lv w l).R)) = (cmb XP (lv w l).k (nx z l v)).eval (ptE q)) {T : Table} (s : T.length = rw w l * (lv w l).k)
    (g : ∀ q ∈ I, ∀ c, Opa (Ac f C) (tdw w l) r q c → ∀ δ : ℕ → U, (∀ j < rw w l, eu (δ j) = Dk w l e c j) → ∀ j < rw w l, (cmb XP (lv w l).k fun i => eu (T.getD (ixU w p l j i) 0)).eval (ptE q) = eu (δ j)) :
    let K := codeU w p l; ∃ h, Col f C d (K.route K.n) h ∧ let S := {x : ℕ × List U | x.1 < K.n ∧ ∃ s, Col f C d (K.route x.1) s ∧ passN z l v x.1 (h ++ s) ∧ x.2 = K.col h s}
      K.a ≤ S.encard ∧ ∀ v', v'.length = K.k ∧ (∀ x ∈ S, K.at v' x.1 = x.2) ↔ v' = T := by
  have b := lv_z h u; have L := hd.len; rw [List.length_replicate] at L; have hp := hd.mono fun _ _ => And.left; have W : (w.shU 0).w l = (tdw w l).2.2 := rfl
  have dc : ∀ {q y}, Pth (fun u e => u ∈ C ∧ (f u).1 = e) (toL (lv w l).t (lv w l).d (tdw w l).2.2 q) x.q y → ∀ j < rw w l, eu (decU w l j ((raw (x :: t ++ (y ++ x :: t))).getD · 0)) = Dk w l e (Rn (tdw w l).2.2 fun j => ((raw y).getD (at8 j) 0).toBitVec) j :=
    fun {q y} o => dec_eq h u (fun a g j m => by rw [← ky a g j m, raw_app, List.getD_append _ _ _ _ (by rw [raw_len, L, hb, if_pos ⟨a, g⟩, at8]; omega)]) fun j m => by
      have := o.len; rw [raw_app, List.getD_append_right _ _ _ _ (by rw [raw_len]; omega), raw_len, L, Nat.add_sub_cancel_left, raw_app, List.getD_append _ _ _ _ (by rw [raw_len, this, toL, at8]; simp; omega)]; simp [Rn, m]
  have op : ∀ q c, Opa (Ac f C) (tdw w l) r q c ↔ ∃ y, Pth (Ac f C) (toL (lv w l).t (lv w l).d (tdw w l).2.2 q) x.q y ∧ c = Rn (tdw w l).2.2 fun j => ((raw y).getD (at8 j) 0).toBitVec := fun q c => by rw [rt, Opa, tdw_eq h u]; rfl
  refine ⟨raw (x :: t), (col_pth n).2 ⟨_, by erw [if_neg (lt_irrefl _)]; exact hp, rfl⟩, rs_one b (ix_on h u) a (fun q m => ?_) s ?_⟩
  · obtain ⟨_, o, y⟩ := (i q).1 m; rw [op] at o; obtain ⟨c, o, rfl⟩ := o; have o' := o.mono fun _ _ => And.left
    refine ⟨_, q.2, _, (col_pth n).2 ⟨_, by rw [if_pos q.2]; exact hp.app o', rfl⟩, ?_, rfl⟩
    rw [← raw_app, pass_iff h u k (by omega) (dc o')]; have := fun u m => (hd.mem u m).elim fun _ => And.right
    exact ⟨List.forall_mem_append.2 ⟨this, List.forall_mem_append.2 ⟨fun u m => (o.mem u m).elim fun _ => And.right, this⟩⟩, y⟩
  rintro ⟨q, _⟩ ⟨m, _, o, y, rfl⟩; obtain ⟨_, o, rfl⟩ := (col_pth n).1 o; erw [if_pos m] at o; obtain ⟨_, _, c, o', o, rfl⟩ := o.cut; cases o'.one (fun _ _ _ a b => n a.1 b.1 (a.2.trans b.2.symm)) hp
  rw [← raw_app, pass_iff h u k (m.trans_le b.1) (dc o)] at y
  have o2 := (op q _).2 ⟨c, o.imp (N := fun _ => True) (fun u m _ _ a => ⟨⟨a, y.1 u (by simp [m])⟩, fun _ => trivial⟩) trivial, rfl⟩
  exact (at_iff b m).2 (g ⟨q, m⟩ ((i _).2 ⟨_, o2, y.2⟩) _ o2 _ (raw_app .. ▸ dc o))
end ReadStatement

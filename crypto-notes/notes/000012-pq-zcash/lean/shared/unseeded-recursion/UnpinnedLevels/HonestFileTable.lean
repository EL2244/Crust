import UnpinnedLevels.HonestVerifierOutput
import UnpinnedLevels.HonestColumns
import RecursiveGate.HonestLog
/-! THE HONEST LOG, unpinned shapes, narrow or wide: the table in the files is the named one. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits LedgerRules.ChainCircuits HonestCodewords List RecursiveVerifier.NodeText.WideChildren
variable {F : ℕ → Tr} {E : Array Cx} {find : UInt64 → ℕ} {R : Rg} {P : Pu} {τ d N : ℕ} {w : Shw} {n : Nm}
theorem Rg.named_ofU {B t L h m l3} (k : R.Ok) (e : Sx.un (R.sh n.id) = some w) (l : (w.s.R ≤ 2 ^ w.s.k0 ∧ (w.s.k0 = 7 → w.s.ns = 0)) ∧ 0 < w.s.k0 ∧ w.s.R + w.s.ns ≤ 118) (hc : ¬ sig.Col B) (np : ∀ e, B e → dg e ≠ R.key) (f : Hv.Un h m l3 w n.G)
    (c : ColsU h m l3 w t L) (p : ∀ j x, (w.l0 :: w.ls)[j]? = some x → Full B x.t x.d (L j) (h.rt j)) (r : RowsW (R.s n.id) (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x (tvU w t)) (a : R.Acc B n) : R.Named B n (tvU w t) := by
  obtain ⟨i, -, -, -, _, _, a⟩ := a
  have ly : R.ly n.id = w.shU 0 := by rw [Rg.ly, Sx.ly, e]; rfl
  have o : w.okU := by have := (k.2.2 _ i).2.1; rw [Sx.Ok, e] at this; exact this.1
  obtain ⟨y, a, g⟩ := Lay.Ex.unbind (·.1) (show R.lay.Ex _ _ ((R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos i, Sx.VN_eq]; exact a)
  obtain ⟨tr, u, v, -⟩ := acc2 (one_of _ (by simp only [ly, Shw.shU]; split_ifs <;> simp only [forall_mem_append, forall_mem_flatMap, forall_mem_cons, mem_replicate] <;> simp <;> omega)) np a [] [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1
  rw [Rg.VN, if_pos i, Sx.VN, e] at v; obtain ⟨q, z⟩ := vU_read o l.2.1 f v
  have g : y.1.1 = n.x := congrArg Prod.fst g
  refine ⟨_, y, ⟨.send u.1, u.2⟩, g, g ▸ r, ?_⟩
  have tb : ∀ j x, (w.l0 :: w.ls)[j]? = some x → ∀ X < x.t * 2 ^ x.d, (R.lay.fmt.tabs B n.id tr).getD j (fun _ => none) X = some ((L j X).take ((w.shU 0).w j)) := fun j x m X b => by
    obtain ⟨y, y1, y2⟩ := Option.map_eq_some_iff.1 (show (roots tr)[j]?.map (fun z => w4 (ms z) 4) = some (h.rt j) by rw [← getElem?_map]; exact q j (Nat.le_of_lt_succ (List.getElem?_eq_some_iff.1 m).1))
    rw [Fmt.tabs, getD_eq_getElem?_getD, getElem?_mapIdx, y1]
    exact (R.lay.fmt.tab_iff hc).2 ⟨_, by dsimp only; rw [ly, y2, show (w.shU 0).d j = x.d by simp only [Shw.shU, getD, getElem?_map, m]; rfl]; exact p j x m X b, by dsimp only; rw [ly]⟩
  rw [Sx.Tb, e]; exact tbU_of o l.1 c (tb 0 _ rfl) (fun j x m X b => by rw [add_comm, ← show (w.shU 0).w (j + 1) = 3 * 2 ^ x.R by simp only [Shw.shU, getElem?_cons_succ, getD, getElem?_map, m]; rfl]; exact tb (j + 1) x m X b) z
theorem tvU_eq (e : P.s = NodeText.sp (z0 w N) d) (r : w.l0.R = w.s.k0) {cap} (z : P.n ≤ 2 ^ (8 - w.s.k0) * w.s.R ∧ w.l0.k = 2 ^ (8 - w.s.k0) * (cap + w.s.zb) ∧ P.w.size / 8 ≤ P.n * cap) : (tvU w fun a i => (P.t a i).toBitVec) = asg P.n P.w := funext fun y => by
  have l := Nat.two_pow_pos (8 - w.s.k0); have v : 2 ^ (8 - w.s.k0) ∣ 256 := pow_dvd_pow 2 (show _ ≤ 8 by omega)
  simp only [tvU, tvW, tb0, r, Pu.t, e, asg, show (NodeText.sp (z0 w N) d).k0 = w.s.k0 from rfl, show (NodeText.sp (z0 w N) d).R = w.s.R from rfl, show (if (NodeText.sp (z0 w N) d).zk then 2 ^ w.s.k0 else 0) = w.s.zb from rfl, z.2.1]
  rw [← Nat.mod_mod_of_dvd _ v]; generalize 2 ^ (8 - w.s.k0) = L at *
  have m := Nat.mod_lt ((y + 256 * w.s.zb) % 256) l; have q := Nat.mod_add_div ((y + 256 * w.s.zb) % 256) L
  split
  · next h => rw [if_pos h.1, (dm m _).1, (dm m _).2, if_neg (by omega), q, Nat.mod_add_div, Nat.add_sub_cancel]
  · next h =>
    rw [wt]; split; swap; rfl
    rw [wu, if_neg]; rfl
    refine fun u => h ⟨Nat.div_lt_of_lt_mul (by omega), ?_⟩
    have : y / 256 < cap := Nat.lt_of_mul_lt_mul_left (a := P.n) (by omega)
    have := Nat.mul_le_mul_left L (show (y + 256 * w.s.zb) / 256 + 1 ≤ cap + w.s.zb by omega); rw [Nat.mul_succ] at this; omega
theorem hon_fileU (k : R.Ok) (e : Sx.un (R.sh n.id) = some w) {cap} (z : ((w.s.R ≤ 2 ^ w.s.k0 ∧ (w.s.k0 = 7 → w.s.ns = 0)) ∧ 0 < w.s.k0 ∧ w.s.R + w.s.ns ≤ 118) ∧ P.n ≤ 2 ^ (8 - w.s.k0) * w.s.R ∧ w.l0.k = 2 ^ (8 - w.s.k0) * (cap + w.s.zb) ∧ P.w.size / 8 ≤ P.n * cap)
    (p : (P.s = NodeText.sp (z0 w N) d ∧ P.r = w.ls.map lq ∧ P.q = (w.ls.getLastD w.l0).k) ∧ P.o = min w.s.gf 1 ∧ P.en = R.lay.en n.id) (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) (f : ∀ l ≤ w.ls.length, F (τ + l) = P.Y.1.getD l noT)
    (t : honU E find (uD R.key) τ P = true) (st : R.st n = cD (walkX E find (uD R.key) P.st).1) (r : rowsB P.n P.w (R.C n.id) R.k (R.sh n.id).isRight (R.s n.id).nb n.x = true) :
    let B := WB realC (Calls F E find); R.Acc B n → R.Named B n (asg P.n P.w) := fun a => by
  simp only [honU, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range, p.1.2.1, length_map] at t
  obtain ⟨⟨⟨u, l⟩, g⟩, t⟩ := t
  obtain ⟨_, _, y⟩ := a.2.2.2.2; obtain ⟨_, y⟩ := y.run [] .nil
  have y := run_eq np u (by rw [← st]; exact y); rw [← p.2.2, nil_append] at y
  have q : ∀ i ≤ P.c w.ls.length, (n.G.getD i default).1 = (P.g i).1 ∧ Is realC (P.g i).2 (n.G.getD i default).2 := fun i u => by
    have := y.length_eq; rw [Pu.g, getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)]; exact y.get _ _
  have o : w.okU := by have := (k.2.2 _ a.1).2.1; rw [Sx.Ok, e] at this; exact this.1
  have r := rowsB_ok R _ r; rw [← tvU_eq p.1.1 o.2.1.1 z.2] at r ⊢
  have mo : Monotone P.c := monotone_nat_of_le_succ fun i => by rw [Pu.c]; omega
  have c := colsU (rt := fun l => cD (P.rt l)) o p.1 noT g
  have co : ∀ a m, a + m ≤ P.c w.ls.length → Rn m (dE (bv (P.co a m))) = cnf n.G (min w.s.gf 1) a m := fun a m b => map_congr_left fun i u => by
    have u := mem_range.1 u; have x := fun j (v : j < 3) => cw_ok (j := min w.s.gf 1 + j) (q (a + i) (by omega)).2 (show _ < 4 by omega) (by omega)
    simp only [dE, Pu.co, bv_us, p.2.1, cn, el, ← x 1 (by omega), ← x 2 (by omega), ← show _ = cw _ (min w.s.gf 1) from x 0 (by omega)]
    rw [getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem (map _ _) _ (by simp; omega), getD_eq_getElem (map _ _) _ (by simp; omega)]
    simp only [getElem_map, getElem_range, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos]; rfl
  have a0 : P.a = aU w := by rw [Pu.a, p.1.1]; rfl
  have c0 : P.c 0 = aU w + w.s.k0 + w.s.zk.toNat := by rw [Pu.c, a0, p.1.1]; rfl
  have b0 := mo (Nat.zero_le w.ls.length); have : 1 ≤ aU w := by unfold aU; split <;> omega
  refine Rg.named_ofU k e z.1 hon_nc (hon_np (k := uD R.key) np) ⟨by rw [(q 1 (by omega)).1]; rfl, by rw [(q 1 (by omega)).1, Pu.hx, bv_us, p.1.1]; rfl, by rw [← co _ _ (by omega), ← a0]; simp only [Pu.rr, p.1.1]; rfl, ?_, ?_⟩ c.1
    (fun j x v => by have b := Nat.le_of_lt_succ (List.getElem?_eq_some_iff.1 v).1; have := tree_ok (f j b ▸ t j (by omega)); rwa [f j b, (c.2 j x v).1, (c.2 j x v).2] at this) r a
  · simp only [Pu.hx, a0, p.1.1]; show dE (bv (if w.s.zk then P.co (_ + w.s.k0) 1 else _)) 0 = _; split; swap; exact RowChecker.iF_one
    exact (cons.inj (co _ 1 (by have : w.s.zk.toNat = 1 := by rw [‹w.s.zk = true›]; rfl
                                omega))).1
  rw [← c0]
  suffices ∀ s (x : Ln) j, w.ls.drop j = s → j ≤ w.ls.length → s.getLastD x = w.ls.getLastD w.l0 → Hv.OfU _ n.G _ s x.k (j + 1) (P.c j) from this _ _ 0 rfl (by omega) rfl
  intro s; induction s with
  | nil => intro x j h v b; obtain rfl : j = w.ls.length := by have := congrArg length h; simp at this; omega
           rw [Hv.OfU, (q _ le_rfl).1, Pu.h, bv_us, p.1.2.1, length_map, p.1.2.2, ← b]; rfl
  | cons x s ih =>
    intro _ j h _ b; have v : j < w.ls.length := by have := congrArg length h; simp at this; omega
    have x1 : P.R j = x.R := by have := congrArg (·[0]?) h; simp only [getElem?_drop] at this; rw [Pu.R, p.1.2.1, map_map, getD, getElem?_map, show w.ls[j]? = some x from this]; rfl
    have m : P.c j + 2 + P.R j ≤ P.c w.ls.length := mo v
    rw [Hv.OfU, ← x1]; exact ⟨by rw [(q _ (by omega)).1]; rfl, co _ _ m, ih x (j + 1) (by rw [← tail_drop, h]; rfl) v (getLastD_cons.symm.trans b)⟩
#print axioms hon_fileU
end RecursiveGate

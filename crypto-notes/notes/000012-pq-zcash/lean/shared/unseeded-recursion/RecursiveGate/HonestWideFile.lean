import RecursiveGate.HonestWideProof
import RecursiveGate.HonestLog
import RecursiveGate.HonestWideTrees
import RecursiveGate.WideTreeColumns
/-! THE HONEST LOG, wide shapes: the table in the file is the named one. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits LedgerRules.ChainCircuits HonestCodewords List RecursiveVerifier.NodeText.WideChildren
variable {F : ℕ → Tr} {E : Array Cx} {find : UInt64 → ℕ} {R : Rg} {P : Pw} {τ d : ℕ} {w : Shw} {n : Nm}
theorem tvW_eq (e : P.u = lq w.l0) {cap} (z : 212 ≤ 2 ^ (8 - w.l0.R) * w.s.R ∧ w.l0.k = 2 ^ (8 - w.l0.R) * cap ∧ P.w.size / 8 ≤ 212 * cap) : (tvW w fun a i => (P.t a i).toBitVec) = asg 212 P.w := funext fun y => by
  have l := Nat.two_pow_pos (8 - w.l0.R); have v : 2 ^ (8 - w.l0.R) ∣ 256 := pow_dvd_pow 2 (show _ ≤ 8 by omega)
  simp only [tvW, tb0, Pw.t, e, asg, show (lq w.l0).R = w.l0.R from rfl, z.2.1]
  rw [← Nat.mod_mod_of_dvd _ v]; generalize 2 ^ (8 - w.l0.R) = L at *
  have m := Nat.mod_lt (y % 256) l
  split
  · rw [(dm m _).1, (dm m _).2, Nat.mod_add_div, Nat.mod_add_div]
  · next h =>
    rw [wt]; split; swap; rfl
    rw [wu, if_neg]; rfl
    refine fun u => h ⟨Nat.div_lt_of_lt_mul (by omega), ?_⟩
    have := Nat.mul_le_mul_left L (show y / 256 + 1 ≤ cap by omega); rw [Nat.mul_succ] at this; omega
theorem hon_fileW (k : R.Ok) (e : R.sh n.id = .inr w) (pn : w.s.lv = []) {cap} (z : w.s.R ≤ 2 ^ w.l0.R ∧ 212 ≤ 2 ^ (8 - w.l0.R) * w.s.R ∧ w.l0.k = 2 ^ (8 - w.l0.R) * cap ∧ P.w.size / 8 ≤ 212 * cap)
    (p : P.s = NodeText.sp w.s d ∧ P.As = w.s.As ∧ P.u = lq w.l0 ∧ P.r = w.ls.map lq ∧ P.en = R.lay.en n.id) (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) (f : ∀ l < w.ls.length + 2, F (τ + l) = P.Y.1.getD l noT)
    (t : honW E find (uD R.key) τ P = true) (st : R.st n = cD (walkX E find (uD R.key) P.st).1) (r : rowsB 212 P.w (R.C n.id) R.k (R.sh n.id).isRight (R.s n.id).nb n.x = true) :
    let B := WB realC (Calls F E find); R.Acc B n → R.Named B n (asg 212 P.w) := fun a => by
  simp only [honW, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range, p.2.2.2.1, length_map] at t
  obtain ⟨⟨⟨⟨u, l⟩, m⟩, g⟩, t⟩ := t
  obtain ⟨_, _, y⟩ := a.2.2.2.2; obtain ⟨_, y⟩ := y.run [] .nil
  have y := run_eq np u (by rw [← st]; exact y); rw [← p.2.2.2.2, nil_append] at y
  have q : ∀ i ≤ P.e + 1, (n.G.getD i default).1 = (P.g i).1 ∧ Is realC (P.g i).2 (n.G.getD i default).2 := fun i u => by
    have := y.length_eq; rw [Pw.g, getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)]; exact y.get _ _
  have o : w.ok := by have := (k.2.2 _ a.1).2.1; rwa [e, Sx.Ok, show Sx.un (.inr w) = none from Sx.pin pn] at this
  have r := rowsB_ok R _ r; rw [Rg.s, e] at r; rw [← tvW_eq p.2.2.1 z.2] at r ⊢
  have mo : Monotone P.c := monotone_nat_of_le_succ fun i => by rw [Pw.c]; omega
  have pe : P.e = P.c (w.ls.length + 1) := by rw [Pw.e, p.2.2.2.1, length_map]
  rw [Pw.Y, p.1, p.2.1, p.2.2.1, p.2.2.2.1] at g t f; rw [p.1] at m
  have c := colsW (rt := fun l => cD (P.rt l)) o z.1 noT g
  refine Rg.named_ofW k e pn z.1 hon_nc (hon_np (k := uD R.key) np) ⟨by rw [(q 1 (by omega)).1]; rfl, ?_⟩ c.1 (fun j v => by have := tree_ok (f j v ▸ t j v); rwa [f j v, (c.2 j v).1, (c.2 j v).2] at this) r a
  have e3 : ∀ i ≤ P.e, dE (cwX (P.g i).2 3) 0 = cn n.G i := fun i u => by simp only [dE, cn, el, cw_ok (q i (by omega)).2 _ (show 3 ≤ 2000 by omega), Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]
  rw [show 2 * w.s.nb + 21 = P.c 0 by rw [Pw.c, p.1]; rfl]
  suffices ∀ s j, (w.l0 :: w.ls).drop j = s → j ≤ w.ls.length + 1 → Hv.OfL _ w.s n.G s j (P.c j) from this _ 0 rfl (by omega)
  intro s; induction s with
  | nil =>
    intro j h v; obtain rfl : j = w.ls.length + 1 := by have := congrArg length h; simp at this; omega
    rw [← pe]; simp only [Hv.OfL, bv_us, (q _ le_rfl).1]
    exact ⟨fun i u => cw_ok (q _ (by omega)).2 u (by change w.s.r < 1000 at m; show 2 * (w.s.r + 1) ≤ _; omega), rfl⟩
  | cons x s ih =>
    intro j h _; have v : j < w.ls.length + 1 := by have := congrArg length h; simp at this; omega
    have x1 : P.R j = x.R := by have := congrArg (·[0]?) h; simp only [getElem?_drop] at this; rw [Pw.R, p.2.2.1, p.2.2.2.1, ← map_cons, map_map, getD, getElem?_map, show (w.l0 :: w.ls)[j]? = some x from this]; rfl
    have b : P.c j + 2 + P.R j ≤ P.e := pe ▸ mo v
    rw [Hv.OfL, ← x1]; refine ⟨map_congr_left fun i u => ?_, by rw [(q _ (by omega)).1]; rfl, ih (j + 1) (by rw [← tail_drop, h]; rfl) v⟩
    have u := mem_range.1 u
    rw [← e3 _ (by omega)]; simp only [dE, Pw.rr, bv_us]
    rw [getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem (map _ _) _ (by simp; omega), getD_eq_getElem (map _ _) _ (by simp; omega)]
    simp only [getElem_map, getElem_range, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos]; rfl
#print axioms hon_fileW
end RecursiveGate

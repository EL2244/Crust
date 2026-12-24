import RecursiveGate.HonestProofTest
import RecursiveGate.HonestTreeOpens
import RecursiveGate.HonestNamedTable
import RecursiveGate.HonestEncoder
import RecursiveVerifier.LateWindowFormats
import RecursiveGate.RowsTest
/-! THE HONEST LOG: on the real calls of honest provers, an accepted run that ends in the tested state has its committed table as the named one. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits LedgerRules.ChainCircuits HonestCodewords List
open ChildLayoutSteps (Cell)
variable {F : ℕ → Tr} {E : Array Cx} {find : UInt64 → ℕ} {N : WholeMessageStep.Lay} {c : Cf}
def Is (c : Cf) (z : Km) (y : Cell) : Prop := ∀ j, y j = ⟨cD (xof c z.1 z.2 j).1, cD (xof c z.1 z.2 j).2⟩
theorem is_of {B e} {z : Km} (h : WB c B e) (a : e.1.1 = cD z.1) (b : WholeMessageStep.ms e.1 = z.2) : Is c z e.2 := fun j => by rw [h.1, xo, a, b]; rfl
theorem walk_ok : ∀ l, (walkX E find (uD N.key) l).2 = true → ∃ u, N.Walk (WB realC (Calls F E find)) u (cD (walkX E find (uD N.key) l).1) ∧ Forall₂ (fun z e => WholeMessageStep.ms e.1 = z.2 ∧ Is realC z e.2) l u
  | [], _ => ⟨[], .nil, .nil⟩
  | z :: l, h => by
    simp only [walkX, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨u, a, b⟩ := walk_ok l h.1.1; obtain ⟨-, e, p, q, r, s⟩ := msg_ok (F := F) h.1.2
    exact ⟨e :: u, s ▸ .cons (by rw [r]; rw [← h.2] at a; exact a) p, .cons ⟨r, is_of p q r⟩ b⟩
theorem view_ok {en l u} (h : Forall₂ (fun z e => WholeMessageStep.ms e.1 = z.2 ∧ Is c z e.2) l u) : (view en u).2 = (viewX en l).2 ∧ Forall₂ (fun a y => y.1 = a.1 ∧ Is c a.2 y.2) (viewX en l).1 (view en u).1 := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | cons a h i => simp only [view, viewX, h.length_eq, i.1, a.1]; split; exacts [⟨rfl, rel_append i.2 (.cons ⟨rfl, a.2⟩ .nil)⟩, ⟨rfl, i.2⟩]
theorem cw_ok {z y n j} (h : Is realC z y) (l : j < n) (m : n ≤ 2000) : (cwX z n).getD j 0 = RecursiveVerifier.cw y j := by
  unfold cwX RecursiveVerifier.cw HiddenFolds.wd; generalize realC = c at *
  have : (if j < 4 then j else j + 4) ≤ j + 4 := by split <;> omega
  rw [getD_eq_getElem _ _ (by simpa), getElem_map, getElem_range, h]; generalize (if j < 4 then j else j + 4) = i at *
  dsimp only; rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos (by omega), Fin.val_ofNat, Nat.mod_eq_of_lt (show i / 8 < 257 by omega)]; rfl
theorem bv_us (l) : bv (us l) = l := by simp [bv, us, Function.comp_def]
variable {R : Rg} {A : ℕ → Pf} {P : Pf} {τ d : ℕ} {S : Shp} {n : Nm}
theorem trees_eq (j) : trees A (2 * j) = (A j).T0 ∧ trees A (2 * j + 1) = (A j).T1 := ⟨by rw [trees, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos], by rw [trees, if_neg (by omega), show (2 * j + 1) / 2 = j by omega]⟩
/-- the run is the tested one -/
theorem run_eq (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) {l i x G} (h : (walkX E find (uD R.key) l).2 = true) (r : R.lay.Run (WB realC (Calls F E find)) x i G (cD (walkX E find (uD R.key) l).1)) :
    Forall₂ (fun a y => y.1 = a.1 ∧ Is realC a.2 y.2) (viewX (R.lay.en x) l).1 G := by
  obtain ⟨u, a, b⟩ := walk_ok (N := R.lay) (F := F) l h; obtain ⟨v, p, -, q⟩ := r
  cases a.uniq hon_nc (hon_np (k := uD R.key) np) p rfl; have := (view_ok (en := R.lay.en x) b).2; rwa [q] at this
theorem hon_named (k : R.Ok) (e : R.sh n.id = .inl S) (pn : S.lv = []) (z : S.R ≤ 2 ^ S.k0 ∧ S.R + S.ns ≤ 118) (p : P.s = NodeText.sp S d ∧ P.As = S.As ∧ P.en = R.lay.en n.id) (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩)
    (f : F τ = P.T0 ∧ F (τ + 1) = P.T1) (t : honP E find (uD R.key) τ P = true) (st : R.st n = cD (walkX E find (uD R.key) P.st).1) : let B := WB realC (Calls F E find); let v := tbv S fun a i => (P.t a i).toBitVec
    RowsW S (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x v → R.Acc B n → R.Named B n v := fun r a => by
  simp only [honP, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨w, l⟩, m⟩, g⟩, t0⟩, t1⟩ := t
  obtain ⟨_, _, y⟩ := a.2.2.2.2; obtain ⟨_, y⟩ := y.run [] .nil
  have y := run_eq np w (by rw [← st]; exact y); rw [← p.2.2, nil_append] at y
  have q : ∀ i ≤ P.c + 1, (n.G.getD i default).1 = (P.g i).1 ∧ Is realC (P.g i).2 (n.G.getD i default).2 := fun i u => by
    have := y.length_eq; rw [Pf.g, getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)]; exact y.get _ _
  obtain ⟨e0, e1⟩ := f
  rw [← e0] at t0; rw [← e1] at t1; replace t0 := tree_ok t0; replace t1 := tree_ok t1; rw [e0] at t0; rw [e1] at t1
  simp only [Pf.T0, Pf.T1, p.1, p.2.1] at t0 t1 g m
  refine Rg.named_of k e pn z.1 (one1_sh z.2) hon_nc (hon_np (k := uD R.key) np) ?_ (cols (sl := rdS P.sl) _ _ g) t0 t1 r a
  have c : P.c = 21 + S.nb + 2 * S.zk.toNat + S.k0 + S.zk.toNat := by rw [Pf.c, Pf.a, p.1]; rfl
  have e3 : ∀ i ≤ P.c, dE (cwX (P.g i).2 3) 0 = cn n.G i := fun i u => by simp only [dE, cn, el, cw_ok (q i (by omega)).2 _ (show 3 ≤ 2000 by omega), Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]
  simp only [Hw.Of, Pf.hx, bv_us, ← c, (q 1 (by omega)).1, (q _ (Nat.le_succ _)).1, (q _ le_rfl).1, Pf.a, p.1]
  refine ⟨rfl, rfl, rfl, map_congr_left fun i u => ?_, ?_, fun i u => cw_ok (q _ (by omega)).2 u (by change S.r < 1000 at m; show 2 * (S.r + 1) ≤ _; omega), rfl⟩
  · have u : i < (NodeText.sp S d).k0 := mem_range.1 u
    rw [← e3 _ (by change i < S.k0 at u; omega)]; simp only [dE]
    rw [getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem (map _ _) _ (by simp; omega), getD_eq_getElem (map _ _) _ (by simp; omega)]
    simp only [getElem_map, getElem_range, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos]; rfl
  · show dE (if S.zk then _ else _) 0 = _; split; exacts [e3 _ (by show 21 + S.nb + 2 * S.zk.toNat + S.k0 ≤ _; omega), RowChecker.iF_one]
theorem tbv_eq {p : Pf} (e : p.s = NodeText.sp S d) {cap} (z : S.k0 ≤ 8 ∧ 208 ≤ 2 ^ (8 - S.k0) * S.R ∧ 2 ^ S.kk * (2 ^ S.mm * S.H) = 2 ^ (8 - S.k0) * (cap + S.zb) ∧ p.w.size / 8 ≤ 208 * cap) : (tbv S fun a i => (p.t a i).toBitVec) = asg 208 p.w := funext fun y => by
  have l := Nat.two_pow_pos (8 - S.k0); have v : 2 ^ (8 - S.k0) ∣ 256 := pow_dvd_pow 2 (show _ ≤ 8 by omega)
  simp only [tbv, Pf.t, e, asg, show (NodeText.sp S d).k0 = S.k0 from rfl, show (NodeText.sp S d).R = S.R from rfl, show (if (NodeText.sp S d).zk then 2 ^ S.k0 else 0) = S.zb from rfl, z.2.2.1]
  rw [← Nat.mod_mod_of_dvd _ v]; generalize 2 ^ (8 - S.k0) = L at *
  have m := Nat.mod_lt ((y + 256 * S.zb) % 256) l; have q := Nat.mod_add_div ((y + 256 * S.zb) % 256) L
  split
  · next h => rw [if_pos h.1, (dm m _).1, (dm m _).2, if_neg (by omega), q, Nat.mod_add_div, Nat.add_sub_cancel]
  · next h =>
    rw [wt]; split; swap; rfl
    rw [wu, if_neg]; rfl
    refine fun u => h ⟨Nat.div_lt_of_lt_mul (by omega), ?_⟩
    have := Nat.mul_le_mul_left L (show (y + 256 * S.zb) / 256 + 1 ≤ cap + S.zb by omega); rw [Nat.mul_succ] at this; omega
/-- with the test of the rows: the table in the file is the named one -/
theorem hon_file (k : R.Ok) (e : R.sh n.id = .inl S) (pn : S.lv = []) {cap} (z : (S.R ≤ 2 ^ S.k0 ∧ S.R + S.ns ≤ 118) ∧ S.k0 ≤ 8 ∧ 208 ≤ 2 ^ (8 - S.k0) * S.R ∧ 2 ^ S.kk * (2 ^ S.mm * S.H) = 2 ^ (8 - S.k0) * (cap + S.zb) ∧ P.w.size / 8 ≤ 208 * cap)
    (p : P.s = NodeText.sp S d ∧ P.As = S.As ∧ P.en = R.lay.en n.id) (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) (f : F τ = P.T0 ∧ F (τ + 1) = P.T1) (t : honP E find (uD R.key) τ P = true) (st : R.st n = cD (walkX E find (uD R.key) P.st).1)
    (r : rowsB 208 P.w (R.C n.id) R.k (R.sh n.id).isRight (R.s n.id).nb n.x = true) : let B := WB realC (Calls F E find); R.Acc B n → R.Named B n (asg 208 P.w) := by
  have := hon_named k e pn z.1 p np f t st; rw [tbv_eq p.1 z.2] at this
  exact this (by have := rowsB_ok R _ r; rwa [Rg.s, e] at this)
#print axioms hon_file
end RecursiveGate

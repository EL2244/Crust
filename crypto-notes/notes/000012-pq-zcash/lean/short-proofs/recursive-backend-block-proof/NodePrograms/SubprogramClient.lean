import NodePrograms.SlotFormChecker
import NodePrograms.RowPolynomials
import TowerProofs.ValidatorSoundLemmas
/-! sub = true: words that meet U give a client that meets L's rows, with true calls in all call places (the premises of clientL). -/
set_option linter.deprecated false
namespace NodeLayerPrograms
open TowerProofs.Q Leaf
open TowerProofs (Q SlotProgramsModel.Prog SlotProgramsModel.ap SlotProgramsModel.wd SlotProgramsModel.d2 SlotProgramsModel.ctq SlotProgramsModel.tsum SlotProgramsModel.q2)
variable {U V : Pg} {L : SlotProgramsModel.Prog} {X : Nat → Option Po} {h : Hs} {nt : Nat} {W : Nat → Q}
variable (V W) in
def pev (p : Po) : Q := (p.map fun a => a.2 * (a.1.map fun n => view V (n % 4096) (W (n / 4096))).prod).sum
theorem pev_app (p q) : pev V W (p ++ q) = pev V W p + pev V W q := by simp [pev]
theorem pev_cons (a p) : pev V W (a :: p) = a.2 * (a.1.map fun n => view V (n % 4096) (W (n / 4096))).prod + pev V W p := rfl
theorem pev_fm {α} (f : α → Po) : ∀ l : List α, pev V W (l.flatMap f) = (l.map fun a => pev V W (f a)).sum
  | [] => rfl
  | _ :: l => by rw [List.flatMap_cons, pev_app, pev_fm f l]; rfl
theorem pev_sc (c p) : pev V W (psc c p) = c * pev V W p := by simp [pev, psc, Function.comp_def, mul_assoc, List.sum_map_mul_left]
theorem pev_mul (p q) : pev V W (pmul p q) = pev V W p * pev V W q := by
  rw [pmul, pev_fm, pev.eq_1 V W p, ← List.sum_map_mul_right]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  rw [pev, pev, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp]
  rw [((List.merge_perm_append _).map _).prod_eq, List.map_append, List.prod_append]; ring
theorem pev_mrg : ∀ l e, pev V W (mrg e l) = pev V W (e :: l)
  | [], e => by unfold mrg; split <;> simp [pev, *]
  | f :: l, e => by
    unfold mrg; split
    · next y => rw [pev_mrg l]; simp only [pev_cons, y]; ring
    split
    · next y => rw [pev_mrg l, pev_cons e, y, zero_mul, zero_add]
    · rw [pev_cons, pev_mrg l]; rfl
theorem pev_nf (l) : pev V W (pnf l) = pev V W l := by
  have : pev V W (l.mergeSort fun a b => !b.1.lex a.1) = pev V W l := ((List.mergeSort_perm ..).map _).sum_eq
  rw [← this, pnf]; split <;> simp only [*, pev_mrg]
theorem pev_at {w v} (e : v < 4096) : pev V W [([4096 * w + v], 1)] = view V v (W w) := by
  simp [pev, Nat.mod_eq_of_lt e, Nat.mul_add_div, Nat.div_eq_of_lt e]
theorem pev_con : ∀ p : Po, p.all (·.1 = []) = true → pev V W p = con p
  | [], _ => rfl
  | a :: p, e => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at e
    rw [pev_cons, e.1, pev_con p e.2]; simp [con]
/-- V = U with its table views filled -/
structure Fill (U V : Pg) (nt : Nat) : Prop where
  (fo : V.fo = U.fo) (ro : V.ro = U.ro) (ca : V.ca = U.ca) (co : V.co = U.co) (ct : V.ct = U.ct)
  vw : ∀ v, v = 0 ∨ nt < v → V.vw[v]! = U.vw[v]!
section
variable {Lg} (F : Fill U V nt) (S : Sat V W Lg) (i0 : ∀ x, view V 0 x = x) (hv : U.fo.all (·.all (·.2.1 < 4096)) = true) (hX : ∀ u p, X u = some p → pev V W p = W u)
include S i0 hX
theorem xp_ok (u) : pev V W (xp X u) = W u := by
  unfold xp; split
  · next e => simp [pev, e, S.one]
  · cases e : X u
    exacts [(pev_at (v := 0) (by omega)).trans (i0 _), hX _ _ e]
include F hv
theorem rowU_ok (r) : pev V W (rowU U X r) = 0 := by
  have f : ∀ f, pev V W (fU U X f) = fv V W f := fun f => by
    rw [fU, pev_nf, pev_fm, fv, F.fo, F.co]
    refine congrArg _ (List.map_congr_left fun e m => ?_)
    rw [pev_sc]; split
    · next y => rw [xp_ok S i0 hX, y, i0]
    · rw [pev_at]
      by_cases y : f < U.fo.size
      · rw [getElem!_pos U.fo f y] at m
        exact of_decide_eq_true (List.all_eq_true.1 (Array.all_eq_true.1 hv f y) e m)
      · rw [getElem!_neg U.fo f y] at m; cases m
  unfold rowU
  cases e : U.ro[r]? with
  | none => rfl
  | some x => simpa only [Option.elim, pev_nf, pev_app, pev_fm, pev_mul, f] using S.rows x (F.ro ▸ Array.mem_of_getElem? e)
end
theorem def_ok {Lg A} (F : Fill U V nt) (S : Sat V W Lg) (i0 : ∀ x, view V 0 x = x) (a3 : U.fo.all (·.all (·.2.1 < 4096)) = true)
    (hA : (fun u => Array.getD A u none) = X) (a4 : (List.range A.size).all (defOk U X h) = true) : ∀ u p, X u = some p → pev V W p = W u := fun u => by
  induction u using Nat.strong_induction_on with | _ u ih =>
  intro p e
  have := List.all_eq_true.1 a4 u (List.mem_range.2 (by_contra fun y => by simp [← hA, Array.getElem?_eq_none (not_lt.1 y)] at e))
  rw [defOk, e, Option.all_some, decide_eq_true_eq] at this
  have z := rowU_ok F S i0 a3 (X := fun v => if v < u then X v else none) (fun v q y => by split at y; exacts [ih v ‹_› q y, nomatch y]) (h.dr u)
  rw [this, pev_nf, ← List.singleton_append, pev_app, show pev V W [([4096 * u], 1)] = _ from pev_at (v := 0) (by omega), i0] at z
  exact (CharTwo.add_eq_zero.1 z).symm
theorem g_len (s a b c d x y) : (BlakeCompression.g s a b c d x y).length = s.length := by
  unfold BlakeCompression.g; iterate 7 refine List.length_set.trans ?_
  exact List.length_set
theorem rounds_len : ∀ n s m, (BlakeCompression.rounds n s m).length = s.length
  | 0, _, _ => rfl
  | n + 1, s, m => by rw [BlakeCompression.rounds, rounds_len n]; simp only [BlakeCompression.round, g_len]
theorem fin16 {x : Nat → Q} : ∀ s : List BlakeCompression.W, s.length = 16 →
    dg (x 6 + x 8) (x 7 + x 9) = ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s i ^^^ BlakeCompression.rd s (i + 8))) →
    dg (x 8 + x 0) (x 9 + x 1) = ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s (i + 8) ^^^ BlakeCompression.rd (RowChecker.flat (dg (x 0) (x 1)).l) i)) →
    (⟨.of ((RowChecker.unflat s).getD · 0) 0, .of ((RowChecker.unflat s).getD · 0) 4⟩ : TowerProofs.Rows.Out) = ⟨SlotProgramsModel.d2 (x 6) (x 7), SlotProgramsModel.d2 (x 8) (x 9)⟩ := by
  have k : ∀ {a b : TowerField.K} {p q : BlakeCompression.W}, a ^^^ b = (p ^^^ b.extractLsb' 32 32) ++ (q ^^^ b.extractLsb' 0 32) → p ++ q = a := fun e => by
    rw [← BitVec.xor_append, RowChecker.join] at e; exact (BitVec.xor_left_inj _).1 e.symm
  have k' : ∀ {a b : TowerField.K} {p q u v : BlakeCompression.W}, u ++ v = b → a ^^^ b = (p ^^^ u) ++ (q ^^^ v) → p ++ q = a := fun y e => by
    rw [← BitVec.xor_append, y] at e; exact (BitVec.xor_left_inj _).1 e.symm
  intro s n r1 r2
  have e : s = (List.range 16).map (BlakeCompression.rd s) := List.ext_getElem (by simp [n]) fun i a b => by simp [BlakeCompression.rd, a]
  generalize BlakeCompression.rd s = f at e r1 r2
  subst e
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl, List.map_cons,
    List.map_nil, BlakeCompression.rd, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, RowChecker.unflat, ofL, RowChecker.flat, Leaf.D.l, List.flatMap_cons, List.cons_append,
    List.nil_append, Leaf.D.mk.injEq, TowerProofs.Rows.D.of, TowerProofs.SlotProgramsModel.d2, TowerProofs.Rows.Out.mk.injEq, TowerProofs.Rows.D.mk.injEq, Nat.zero_add, dg, hf_add] at r1 r2 ⊢
  simp only [hf, Nat.mul_zero, Nat.mul_one] at r1 r2
  obtain ⟨a0, a1, a2, a3⟩ := r1
  obtain ⟨b0, b1, b2, b3⟩ := r2
  exact ⟨⟨k' (k b0) a0, k' (k b1) a1, k' (k b2) a2, k' (k b3) a3⟩, k b0, k b1, k b2, k b3⟩
theorem real_call {x : Nat → Q} {t lf} (r : RealLg t lf (dg (x 0) (x 1)) (dg (x 2) (x 3)) (dg (x 4) (x 5)) (dg (x 6 + x 8) (x 7 + x 9)) (dg (x 8 + x 0) (x 9 + x 1))) :
    Call x ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩ := by
  have l0 : BitVec.ofNat 32 (lf.toNat % 2 ^ 32) = lf.extractLsb' 0 32 := BitVec.eq_of_toNat_eq (by simp)
  have l1 : BitVec.ofNat 32 (lf.toNat / 2 ^ 32) = lf.extractLsb' 32 32 := BitVec.eq_of_toNat_eq (by simp [Nat.shiftRight_eq_div_pow])
  have d : ∀ a b, (SlotProgramsModel.d2 a b).l = (dg a b).l := fun a b => by simp only [TowerProofs.SlotProgramsModel.d2, dg, hf, TowerProofs.Rows.D.l, Leaf.D.l, Nat.mul_zero, Nat.mul_one]
  have e : RowChecker.flat ((dg (x 0) (x 1)).l ++ TowerProofs.Rows.D.l ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩) =
      RowChecker.flat (dg (x 0) (x 1)).l ++ (BlakeCompression.IV.take 4 ++ RowChecker.flat [t, lf]) := by
    rw [← show RowChecker.flat [0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64] = BlakeCompression.IV.take 4 by decide +kernel]
    simp only [RowChecker.flat, TowerProofs.Rows.D.l, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have k : ∀ k p q lo hi, RealLg t lf k p q lo hi → ∀ s, BlakeCompression.rounds 7 (RowChecker.flat k.l ++ (BlakeCompression.IV.take 4 ++ RowChecker.flat [t, lf])) (RowChecker.flat (p.l ++ q.l)) = s →
      s.length = 16 ∧ lo = ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s i ^^^ BlakeCompression.rd s (i + 8))) ∧
      hi = ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s (i + 8) ^^^ BlakeCompression.rd (RowChecker.flat k.l) i)) := fun k p q lo hi r s y => by
    unfold RealLg Leaf.cmp Cell.cmpHi BlakeCompression.compress BlakeCompression.compressIV at r
    simp only [l0, l1, show (List.range 8).map ((p.l ++ q.l).getD · 0) = p.l ++ q.l from rfl] at r
    exact ⟨by rw [← y, rounds_len]; rfl, r.1.trans (congrArg (fun s => ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s i ^^^ BlakeCompression.rd s (i + 8)))) y),
      r.2.trans (congrArg (fun s => ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s (i + 8) ^^^ BlakeCompression.rd (RowChecker.flat k.l) i))) y)⟩
  obtain ⟨a, b, c⟩ := k _ _ _ _ _ r _ rfl
  simp only [Call, E, d, e]
  exact fin16 _ a b c
theorem mk_bit (f) {i} (e : i < 64) : (TowerProofs.Rows.mk 64 f).getLsbD i = f i := by simp [TowerProofs.Rows.mk, BitVec.getLsbD_ofBoolListLE, e, -BitVec.getLsbD_eq_getElem]
/-- any values of the places are those of a client -/
def client (w : Nat → Q) : TowerProofs.Rows.Client := ⟨fun c q k j => let l := if q < 10 then 1 else if q < 32 then 2 else if q < 42 then 0 else 3
  (w (cp c (q - TowerProofs.Rows.io l))).bit (32 * j + 4 * k + l), fun n => (w n).bit⟩
theorem word_cl (w c) {j} (e : j < 20) : TowerProofs.Rows.word ((client w).cal c) j = hf (j % 2) (w (cp c (j / 2))) := BitVec.eq_of_getLsbD_eq fun i y => by
  rw [TowerProofs.Rows.word, mk_bit _ y, hf_bit y]
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases this with z | z | z | z <;> simp (disch := omega) only [TowerProofs.Rows.wbit, client, z, TowerProofs.Rows.io, if_pos, if_neg, ite_true, Fin.val_ofNat, Nat.add_sub_cancel_left] <;>
    congr 1 <;> omega
theorem q2_hf (x : Q) : SlotProgramsModel.q2 (hf 0 x) (hf 1 x) = x := BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)
theorem wd_cl (w) {n} (e : n % 4096 < 52) : SlotProgramsModel.wd (client w) 0 n = w n := by
  unfold TowerProofs.SlotProgramsModel.wd; dsimp only; split
  · rw [word_cl _ _ (by omega), word_cl _ _ (by omega), show n % 4096 / 2 * 2 % 2 = 0 by omega, show (n % 4096 / 2 * 2 + 1) % 2 = 1 by omega,
      show (n % 4096 / 2 * 2 + 1) / 2 = n % 4096 / 2 * 2 / 2 by omega, q2_hf]
    congr 1; unfold cp; omega
  · rw [← q2_hf (w n)]
    congr 1 <;> refine BitVec.eq_of_getLsbD_eq fun i y => ?_ <;> rw [mk_bit _ y, hf_bit y] <;> simp [client]
theorem sub_ok {A} (k : sub U L h nt A = true) (F : Fill U V nt) (S : Sat V W RealLg) : ∃ C, L.Sat (SlotProgramsModel.wd C 0) ∧
    (∀ c d, L.ct[SlotProgramsModel.ctq L.inb c]? = some d → (TowerProofs.Rows.gate (C.cal c) d).2 = TowerProofs.Rows.E (TowerProofs.Rows.gate (C.cal c) d).1) ∧
    ∀ n, n % 4096 < 52 → h.al n ≠ 0 → SlotProgramsModel.wd C 0 n = W (h.al n) := by
  simp only [sub, Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := k
  have i0 : ∀ x, view V 0 x = x := fun x => by
    rw [view, F.vw 0 (.inl rfl)]; exact same_eq (fun _ _ => apl_add ..) (fun _ _ => rfl) a1 x
  have j0 := same_eq (fun _ _ => apl_add ..) (fun _ _ => rfl) a2
  generalize hA : (fun u => A.getD u none) = X at *
  have hX := def_ok F S i0 a3 hA a4
  have al : ∀ n, n % 4096 < 52 → h.al n ≠ 0 → pev V W (phi X h n) = W (h.al n) := fun n p q => by
    rw [phi, if_neg (by omega), if_pos q, xp_ok S i0 hX]
  have wd : SlotProgramsModel.wd (client fun n => pev V W (phi X h n)) 0 = fun n => pev V W (phi X h n) := funext fun n => by
    by_cases e : n % 4096 < 52
    · exact wd_cl _ e
    · unfold TowerProofs.SlotProgramsModel.wd phi; dsimp only
      rw [if_neg (by omega), if_neg e, if_pos (not_lt.1 e)]; split <;> simp [pev]
  refine ⟨client fun n => pev V W (phi X h n), fun r m => ?_, fun c d e => ?_, by rw [wd]; exact al⟩
  · rw [wd]
    have f : ∀ f, pev V W (fL L X h f) = SlotProgramsModel.tsum L.view (fun n => pev V W (phi X h n)) (L.form.getD f []) := fun f => by
      have : ∀ e ∈ L.form.getD f [], _ := fun e m => List.all_eq_true.1 (Array.all_eq_true'.1 a5 (L.form.getD f []) (by
        unfold Array.getD at m ⊢; split at m
        · rw [dif_pos ‹_›]; exact Array.getElem_mem _
        · cases m)) e m
      rw [fL, pev_nf, pev_fm]
      generalize L.form.getD f [] = l at this
      induction l with
      | nil => rfl
      | cons e l ih =>
        rw [List.map_cons, List.sum_cons, ih fun e m => this e (.tail _ m), TowerProofs.SlotProgramsModel.tsum, pev_sc]
        refine congrArg (_ * · + _) ?_
        split
        · next y => rw [y, j0]; rfl
        split
        · next y => rw [pev_con _ y]; simp [pev]
        next y z =>
        have := this e (.head _)
        simp only [y, z, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
        have v : vok U L h nt e.2.1 = true := by
          have := this.2
          unfold Array.getD at this; split at this
          · simpa using this
          · cases this
        simp only [vok, Bool.and_eq_true, decide_eq_true_eq] at v
        rw [pev_at v.1.2, al _ this.1.1 this.1.2, view, F.vw _ (.inr v.1.1)]
        exact apl_congr _ _ fun i y => of_decide_eq_true (List.all_eq_true.1 v.2 i (List.mem_range.2 y))
    have z : pev V W (rowL L X h r) = 0 := by
      have z := rowU_ok F S i0 a3 hX
      have rd : ∀ n p, pev V W (red U X h n p) = pev V W p := fun n => by
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih => intro p; rw [red]; split; rfl; simp [ih, pev_nf, pev_app, pev_fm, pev_mul, z]
      have := congrArg (pev V W) (of_decide_eq_true (List.all_eq_true.1 a6 r m))
      unfold rest at this; dsimp only at this; split at this
      · exact this
      · rwa [rd, pev_nf, pev_app, z, add_zero] at this
    rw [← z, rowL, pev_nf, pev_fm]
    clear z m
    induction r with
    | nil => rfl
    | cons p r ih => rw [TowerProofs.SlotProgramsModel.Prog.rowv, ih, List.map_cons, List.sum_cons, pev_app, pev_mul, f, f, f]; rfl
  · have b : c < 2 ^ L.inb * (L.ct.size / 128 + 1) * 2 := by
      have := (Array.getElem?_eq_some_iff.1 e).1
      unfold TowerProofs.SlotProgramsModel.ctq at this
      have : c / 2 < 2 ^ L.inb * (L.ct.size / 128 + 1) := mul_comm (2 ^ L.inb) _ ▸ (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by omega)
      omega
    have k := List.all_eq_true.1 a7 c (List.mem_range.2 b)
    rw [callOk, e, Option.all_some] at k
    have y : ∀ x : Nat → Q, (∀ g < 10, pev V W (phi X h (cp c g)) = x g) → Call x d → _ := fun x p q => show (TowerProofs.Rows.gate ((client fun n => pev V W (phi X h n)).cal c) d).2 =
        TowerProofs.Rows.E (TowerProofs.Rows.gate ((client fun n => pev V W (phi X h n)).cal c) d).1 by
      simp (disch := omega) only [TowerProofs.Rows.gate, TowerProofs.Rows.D.of, word_cl, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, p]
      simp only [hf, Nat.mul_zero, Nat.mul_one]
      exact q.symm.trans (congrFun (show E = TowerProofs.Rows.E from rfl) _)
    split at k <;> rw [Bool.and_eq_true, decide_eq_true_eq] at k
    · next x z =>
      refine y (fun g => W x[g]!) (fun g p => ?_) (k.2 ▸ real_call ?_)
      · have := of_decide_eq_true (List.all_eq_true.1 k.1 g (List.mem_range.2 p))
        rw [al _ (by unfold cp; omega) (this.1 ▸ this.2), this.1]
      · have := S.calls x (F.ca ▸ Array.mem_of_getElem? z)
        rwa [ctr, F.ct] at this
    · exact y _ (fun g p => pev_con _ (List.all_eq_true.1 k.1 g (List.mem_range.2 p))) k.2
end NodeLayerPrograms
#print axioms NodeLayerPrograms.sub_ok

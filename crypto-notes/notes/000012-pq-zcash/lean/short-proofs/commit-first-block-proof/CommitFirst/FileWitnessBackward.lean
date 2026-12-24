import CommitFirst.GlueHalfCheck
import CommitFirst.CensusSoundness
import CommitFirst.RelationTestCorrectness
import CommitFirst.AdmissionSeal
/-! Cells that meet the circuit's rows give a witness of the file (the carry half is the premise Car). -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.Back
open TowerField RowChecker LayoutChecks CounterCensusModel
open CompiledCircuits hiding rowAt
open Leaf (BK RealLg d4 rel_bk)
variable {h : Ad} {o n id rk : Nat} {row : Nat → RowChecker.Row} {Kn : Array Bool} {w y : Nat → K}
theorem kv (f) : lcv w (kl f) = kT (vl w f) := kl_kT w f
theorem nz {a b : Lc} (e : RowChecker.norm (a ++ b) = []) : lcv w a = lcv w b := by
  have := lcv_norm w (a ++ b); rw [e, lcv_append] at this; exact (fadd_eq _ _).1 this
theorem sub_eq {D} : ∀ l : Lc, (∀ e ∈ l, w e.1 = vl y (D e.1)) → lcv w l = lcv y (sub D l)
  | [], _ => rfl
  | e :: l, k => by rw [LayoutChecks.sub.eq_1, List.flatMap_cons, lcv_append, ← LayoutChecks.sub.eq_1, ← sub_eq l fun f m => k f (.tail _ m), lcv_scale, kv, ← k e (.head _), lcv_cons]
theorem vl_one (c a) : vl w [(c, a)] = kmul a (w c) := (vl_cons ..).trans BitVec.xor_zero
def Inv (h : Ad) (w y : Nat → K) (Kn : Array Bool) : Prop := ∀ c, kn Kn c = true → w c = vl y (h.D c)
theorem cols_congr {r : RowChecker.Row} (e : ∀ x ∈ cols r, w x = y x) (p : r.Holds y) : r.Holds w := by
  simp only [cols, List.forall_mem_map, List.forall_mem_append, List.forall_mem_flatMap] at e
  rw [Row.Holds, dotv_congr _ e.1, lcv_congr _ e.2]; exact p
theorem subR_ok (i : Inv h w y Kn) {r : RowChecker.Row} (e : (cols r).all (kn Kn) = true) (p : r.Holds w) : (subR h.D r).Holds y := by
  simp only [cols, List.all_eq_true, List.forall_mem_map, List.forall_mem_append, List.forall_mem_flatMap] at e
  rw [Row.Holds, subR, ← sub_eq _ fun x m => i _ (e.2 x m), ← p]
  have e := e.1
  generalize r.ps = l at e; induction l with
  | nil => rfl
  | cons q l j => rw [List.map_cons, dotv, dotv, j fun a m => e a (.tail _ m), ← sub_eq _ fun x m => i _ ((e q (.head _)).1 x m), ← sub_eq _ fun x m => i _ ((e q (.head _)).2 x m)]
theorem has_ok {ib l} (o1 : y o = 1#64) (hb : ∀ i, ib i = true → y i = 0#64 ∨ y i = 1#64) (k : ∀ r ∈ l, Row.Holds y r) (i) : ∀ r, hasB o ib (inK (tbl o ib l) i) r = true → r.Holds y :=
  hasB_ok o1 hb fun p e => by
    simp only [inK, Bool.and_eq_true, decide_eq_true_eq] at e
    refine of_canon e.1 ?_
    have m := Array.mem_of_getElem? e.2
    generalize canon p = s at m
    simp only [tbl, List.mem_toArray, List.mem_cons, List.mem_flatMap] at m
    obtain rfl | ⟨r, p, q⟩ := m; · rfl
    split at q; swap; · cases q
    have z : ∀ t, lcv (mv y) (CompiledCircuits.cp (co t) (pol o ib r)) = T.zero := fun t => by
      rw [cp_co, pol_ok o1 hb le_rfl ‹_›, k r p, fadd_self]; unfold co; split; rfl; split <;> rfl
    rcases List.mem_cons.1 q with rfl | q
    · exact canon_of (by rw [lcv_norm, lcv_append]; exact (congrArg₂ fadd (z 1) (z 2)).trans (fadd_zero _))
    obtain ⟨u, m, rfl⟩ := List.mem_map.1 q
    have m := (List.mem_filter.1 m).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl; exacts [canon_of (z 0), canon_of (z 1), canon_of (z 2)]
section
variable (one : w 168 = 1#64) (o1 : y o = 1#64) (hr : ∀ x, (row x).Holds w) (bk : ∀ I < n, BK RealLg (RowChecker.blk w I)) (pb : w 173 = .ofNat 64 id ∧ w 174 = .ofNat 64 rk ∧ w 175 = 0#64)
include o1
theorem cst_ok (i : Inv h w y Kn) {c a} (e : cst h o Kn c a = true) : w c = a := by
  simp only [cst, Bool.and_eq_true, decide_eq_true_eq] at e; rw [i c e.1, e.2, vl_one, o1, kmul_one]
include one hr bk pb
theorem zf_ok (i : Inv h w y Kn) (x) : lcv w (zf h o n id rk row Kn x) = T.zero := by
  have c : ∀ j a, w j = a → lcv w (var j ++ [(168, kT a)]) = T.zero := fun j a e => by rw [lcv_append, lcv_var, lcv_cons, one, kT_mul, kmul_one, lcv_nil, fadd_zero, e, fadd_self]
  unfold zf; dsimp only
  have := Nat.mod_lt x.1 (show 0 < 16 by omega)
  generalize (x.1 - 2 ^ 40) / 16 = I, x.1 % 16 = u at *
  split
  · split; swap; rfl
    next e => rw [cp_co, ← hr x.1, e, dotv]; unfold co; split_ifs <;> rfl
  split; rfl
  have b := bk I (by omega)
  split
  · split; swap; rfl
    next l e =>
      rw [Bool.and_eq_true] at e
      rw [lcv_append, lcv_var, lcv_var, show w _ = w _ from b.2.1 u l (by rw [RowChecker.blk, cst_ok o1 i e.1]; exact e.2)]; exact fadd_self _
  split
  · split; swap; rfl
    next e => rw [Bool.and_eq_true] at e; exact c _ _ (by rw [← cst_ok o1 i e.1, ← cst_ok o1 i e.2]; exact b.2.2.2.2.2)
  · obtain rfl | rfl | rfl : u = 13 ∨ u = 14 ∨ u = 15 := by omega
    exacts [c _ _ pb.1, c _ _ pb.2.1, c _ _ pb.2.2]
theorem known_ok : ∀ l Kn, Inv h w y Kn → Inv h w y (known h o n id rk row l Kn)
  | [], _, i => i
  | s :: l, Kn, i => known_ok l _ <| by
    dsimp only; split; swap; exact i
    next e =>
      intro j m
      by_cases c : s.1 = j; swap
      · exact i j (by simpa [kn, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne c] using m)
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
      have := nz (w := y) e.2
      rw [← sub_eq _ fun x m => i _ (e.1 x m), lcv_norm, lcv_append, lcv_var, kv, c, show lcv w (List.flatMap _ s.2) = T.zero by
        generalize s.2 = t; induction t with
        | nil => rfl
        | cons x t j => rw [List.flatMap_cons, lcv_append, j, lcv_scale, zf_ok one o1 hr bk pb i, fmul_zero, fadd_zero], fadd_zero] at this
      exact (kT_inj this).symm
end
/-- what the test of a block gives -/
structure Bl (h : Ad) (o n : Nat) (Kn : Array Bool) (w y Wk : Nat → K) (W : Nat → Lc) (I : Nat) : Prop where
  al : Block.AluRel (zOf Wk 0)
  off : h.on I = false → ∀ u, 44 ≤ u → u < 58 → W u = []
  on : h.on I = true → I < n ∧ (∀ j, j = 166 ∨ 168 ≤ j ∧ j < 180 → RowChecker.blk w I j = Wk (vwd (j - 122))) ∧ Wk 57 = h.l0 I &&& msk ∧ RowChecker.blk w I 167 &&& msk = h.l0 I &&& msk ∧ (h.l0 I).getLsbD 56 = true ∧
    ∀ t < 4, kn Kn (256 * I + (180 + t)) = true → (mux h o I t).Holds y
theorem blk_ok {ib W I} {Wk : Nat → K} (o1 : y o = 1#64) (hb : ∀ i, ib i = true → y i = 0#64 ∨ y i = 1#64) (bk : ∀ I < n, BK RealLg (RowChecker.blk w I)) (i : Inv h w y Kn)
    (k : blk h o n Kn ib W I = true) (e : ∀ u, 44 ≤ u → u < 63 → Wk u = (lcv y (W u)).c0) : Bl h o n Kn w y Wk W I := by
  have vw : ∀ j < 193, 166 ≤ j → j < 180 ∨ 188 ≤ j → 44 ≤ vwd (j - 122) ∧ vwd (j - 122) < 63 := by decide +kernel
  have rd : ∀ {j}, j < 193 → 166 ≤ j → j < 180 ∨ 188 ≤ j → kn Kn (256 * I + j) = true ∧ RowChecker.norm (kl (h.D (256 * I + j)) ++ W (vwd (j - 122))) = [] → RowChecker.blk w I j = Wk (vwd (j - 122)) := fun a b c p => by
    rw [e _ (vw _ a b c).1 (vw _ a b c).2, ← nz p.2]; exact i _ p.1
  simp only [blk, Bool.and_eq_true] at k
  obtain ⟨⟨-, k1⟩, k2⟩ := k
  refine ⟨?_, fun p u a b => ?_, fun p => ?_⟩
  · have z : ∀ j, 188 ≤ j → zOf Wk 0 j = Wk (vwd (j - 122)) := fun j p => if_neg (by omega)
    unfold Block.AluRel Block.cin; rw [z 188, z 189, z 190, z 191, z 192] <;> try omega
    split at k1 <;> simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range'_1] at k1
    · have r := fun j (a : 188 ≤ j) (b : j < 193) => rd b (by omega) (.inr a) (k1.2 j ⟨a, b⟩)
      rw [← r 188, ← r 189, ← r 190, ← r 191, ← r 192]; exact (bk I k1.1).2.2; all_goals omega
    · have r : ∀ u, 58 ≤ u → u < 63 → Wk u = 0#64 := fun u a b => by rw [e u (by omega) b, k1 u ⟨a, b⟩]; rfl
      rw [r _ (by decide) (by decide), r (vwd (189 - 122)) (by decide) (by decide), r (vwd (190 - 122)) (by decide) (by decide), r (vwd (191 - 122)) (by decide) (by decide), r (vwd (192 - 122)) (by decide) (by decide)]; simp
  · rw [if_neg (by simp [p])] at k2; exact of_decide_eq_true (List.all_eq_true.1 k2 u (List.mem_range'_1.2 ⟨a, b⟩))
  rw [if_pos p] at k2
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range'_1, List.mem_cons] at k2
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := k2
  have lf : RowChecker.blk w I 167 = h.l0 I ^^^ kmul (h.dl I) (y (h.be I)) := by
    have := nz (w := y) a4; rw [kv, kv, vl_cons, vl_one, o1, kmul_one] at this; exact (i _ a3).trans (kT_inj this)
  refine ⟨a1, fun j q => rd (by omega) (by omega) (by omega) (a2 j q), by rw [e 57 (by omega) (by omega), nz a5, kv, vl_one, o1, kmul_one]; rfl, ?_, a7, fun t l q => ?_⟩
  · rw [lf]; rcases hb _ a8 with z | z <;> rw [z]; simp
    rw [kmul_one, show ∀ a b : K, (a ^^^ b) &&& msk = a &&& msk ^^^ b &&& msk from fun a b => by ext i; simp [Bool.and_xor_distrib_right], a6]; simp
  have : ∀ u < 12, u % 4 = t → fmul (lcv y (lam h o I u)) (lcv y (kl (h.D (256 * I + (180 + t))) ++ kl (h.D (256 * I + inW u)))) = T.zero := fun u a b => by
    have s := (bk I a1).2.1 u a
    rw [lf, b] at s
    rw [lcv_append, kv, kv, ← i _ q, ← i _ (a2 _ (.inr (by unfold inW; split <;> omega))).1, lam, lcv_cons, lcv_cons, lcv_nil, fadd_zero, o1, kT_mul, kT_mul, kT_add, kmul_one,
      show bitK _ ^^^ kmul _ (y (h.be I)) = bitK ((h.l0 I ^^^ kmul (h.dl I) (y (h.be I))).getLsbD (57 + u / 2)) by
        rcases hb _ a8 with z | z <;> rw [z]; simp
        rw [kmul_one, kmul_one, BitVec.getLsbD_xor]; cases (h.l0 I).getLsbD _ <;> cases (h.dl I).getLsbD _ <;> rfl]
    cases c : BitVec.getLsbD _ (57 + u / 2)
    · exact (fmul_eq_zero _ _).2 (.inl rfl)
    · rw [show w _ = w _ from s c]; exact (fmul_eq_zero _ _).2 (.inr (fadd_self _))
  simp only [Row.Holds, mux, List.map, dotv, this t (by omega) (by omega), this (4 + t) (by omega) (by omega), this (8 + t) (by omega) (by omega), fadd_zero, lcv_nil]
/-- the outputs of a true call are the block's words -/
theorem out_eq {z Wk ou : Nat → K} {l : K} (b : BK RealLg z) (g : GateSpec false Wk ou) (m : ∀ j, j = 166 ∨ 168 ≤ j ∧ j < 180 → z j = Wk (vwd (j - 122))) (a : Wk 57 = l &&& msk) (c : z 167 &&& msk = l &&& msk)
    (d : l.getLsbD 56 = true) : ∀ t < 4, ou t = z (184 + t) ∧ (l.getLsbD 63 = true → ou (4 + t) = z (180 + t)) := by
  have e : ∀ j, j < 180 ∨ 184 ≤ j → zHi false Wk ou j = zOf Wk ou j := fun j p => if_neg (by omega)
  have f : zHi false Wk ou 167 = l &&& msk := a
  have k : ∀ i, i < 57 ∨ i = 63 → (l &&& msk).getLsbD i = l.getLsbD i := (lf_congr (by rw [BitVec.and_assoc, BitVec.and_self])).1
  have b' := rel_bk (hash_congr (e _ (by omega)) (by rw [e _ (by omega)]) (fun j _ _ => e j (by omega)) (fun j _ _ => e j (by omega)) g.1) (fun u p q => by
    rw [f, BitVec.getLsbD_and, (by decide +kernel : ∀ u < 12, msk.getLsbD (57 + u / 2) = false) u p] at q; simp at q) g.2.1 g.2.2.2
  obtain ⟨x, ⟨p1, p2⟩, p3⟩ := b.1 (((lf_congr c).1 56 (by omega)).trans d)
  obtain ⟨x', ⟨q1, q2⟩, q3⟩ := b'.1 (by rw [f, k 56 (by omega), d])
  have s : ∀ j, j = 166 ∨ 168 ≤ j ∧ j < 180 → zHi false Wk ou j = z j := fun j p => by rw [e j (by omega), zOf, if_neg (by omega), m j p]
  have r : ∀ j, 168 ≤ j → j ≤ 176 → d4 (zHi false Wk ou) j = d4 z j := fun j p q => by rw [d4, d4, s, s, s, s] <;> omega
  rw [s 166 (by omega), r 176 (by omega) (by omega), r 168 (by omega) (by omega), r 172 (by omega) (by omega), f, ← c, BitVec.and_assoc, show msk &&& 0xff000000ff = 0xff000000ff by decide +kernel] at q1 q2
  rw [← p1] at q1; rw [← p2] at q2
  intro t p
  refine ⟨?_, fun u => ?_⟩
  · interval_cases t; exacts [congrArg (·.a) q1, congrArg (·.b) q1, congrArg (·.c) q1, congrArg (·.d) q1]
  · have := (q3 (by rw [f, k 63 (by omega), u])).trans (q2.trans (p3 (((lf_congr c).1 63 (by omega)).trans u)).symm)
    rw [← BitVec.xor_zero (x := ou _)]
    interval_cases t; exacts [congrArg (·.a) this, congrArg (·.b) this, congrArg (·.c) this, congrArg (·.d) this]
theorem wb {B : DB} {Cn n} (I) (h : I < n) : WB { B with d := dI B.d (bkt n (· % 65536) B.d.RF) (bkt n (·.1 % 65536) B.d.CN) I, RB := (bkt n (·[0]!) B.RB).getD I [] } Cn I = WB B Cn I := funext fun u => by
  simp only [WB, Wl, dI, Array.getD_eq_getD_getElem?, bkt_get _ _ _ h, Option.getD_some, List.filter_filter]
  refine congrArg₂ _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_) <;> exact List.filter_congr fun x _ => by simp; tauto
/-- the carry half -/
def Car (b : ByteArray) (B : DB) (Cn : Nat) (car : Nat → Bool) : Prop := ∀ v0 : Nat → K, v0 (1024 * Cn) = 1#64 → (∀ I < 2 ^ B.d.NI, Block.AluRel (zOf (WF B Cn v0 I) 0)) →
  ∃ v : Nat → K, (∀ x, car x = false → v x = v0 x) ∧ ∀ I < 2 ^ B.d.NI, GatesF b B.d (WF B Cn v I) ∧ ((WF B Cn v I 57).getLsbD 63 = false → ∀ t < 4, outF b B.d (WF B Cn v I) (4 + t) = 0#64) ∧
    ((∀ u, 44 ≤ u → u < 58 → WB B Cn I u = []) → ∀ t < 8, outF b B.d (WF B Cn v I) t = 0#64)
/-- **cells that meet the circuit's rows give a witness of the file** -/
theorem back_ok {b B Cn c} (k : backOk h id rk b B Cn c = true) (g : gateF b B.d = true) (ca : Car b B Cn h.car) (one : w 168 = 1#64) (bk : ∀ I < wd c 2, BK RealLg (RowChecker.blk w I)) (sat : (glueC c).Sat w)
    (pb : w 173 = .ofNat 64 id ∧ w 174 = .ofNat 64 rk ∧ w 175 = 0#64) : ∃ v, RelF b B Cn v fun j => w (169 + j) := by
  simp only [backOk, backL, List.all_cons, List.all_nil, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at k
  obtain ⟨⟨k0, k1⟩, k2, k3, k4, k5, -⟩ := k
  obtain ⟨y, hy⟩ : ∃ y : Nat → K, ∀ x, y x = vl w (tau h x) := ⟨_, fun _ => rfl⟩
  have P : ∀ {x}, pl h x = true → x < 2 ^ 30 ∧ h.car x = false ∧ h.pk x = false := fun p => by simpa [pl, and_assoc] using p
  have o1 : y (1024 * Cn) = 1#64 := by rw [hy, tau, if_pos (P k0).1, k1, vl_one, one]; exact kmul_one _
  have i := known_ok (h := h) (row := rowAt c (offs c) (2 ^ min (wd c 4) 13)) one o1 (fun x => by
    unfold rowAt; dsimp only; split_ifs with _ a a
    exacts [(holds_mul ..).2 (sat.1 _ (List.mem_map_of_mem (List.mem_range.2 a))), rfl, (sat.2.1 _ (List.mem_map_of_mem (List.mem_range.2 a))).symm, rfl]) bk pb h.T
    ((Array.range (256 * wd c 2)).map fun x => RowChecker.norm (var x ++ sub (tau h) (kl (h.D x))) = []) fun x m => by
      simp only [kn, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range] at m
      split at m; swap; cases m
      have := nz (w := w) (of_decide_eq_true m)
      rw [← sub_eq _ fun e _ => hy e.1, lcv_var, kv] at this; exact kT_inj this
  generalize known .. = Kn at *
  have F : ∀ r ∈ ((rowsG (glueC c)).filter fun r => (cols r).all (kn Kn)).map (subR h.D), Row.Holds y r := List.forall_mem_map.2 fun r m =>
    subR_ok i (List.mem_filter.1 m).2 ((rowsG_iff _ _).2 sat r (List.mem_filter.1 m).1)
  have bt : ∀ q ∈ B.BT, y q[3]! = 0#64 ∨ y q[3]! = 1#64 := fun q m => by
    have := (holds_mul ..).1 (has_ok (ib := fun _ => false) o1 nofun F _ _ (k2 q m).2)
    rw [lcv_var, kT_mul] at this; exact (kmul_idem _).1 (kT_inj this)
  have hb : ∀ i, isBit B.BT.toArray h.f i = true → y i = 0#64 ∨ y i = 1#64 := fun i e => by
    simp only [isBit, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at e
    obtain ⟨-, q, m, rfl⟩ := e
    exact bt q (List.mem_toArray.1 (Array.mem_of_getElem? m))
  have bl : ∀ v : Nat → K, (∀ x, pl h x = true → v x = y x) → ∀ I < 2 ^ B.d.NI, Bl h (1024 * Cn) (wd c 2) Kn w y (WF B Cn v I) (WB B Cn I) I := fun v e I p => by
    have k := k4 I p; rw [wb I p] at k
    refine blk_ok o1 hb bk i k fun u a b => congrArg T.c0 (lcv_congr _ fun x m => e _ ?_)
    simp only [blk, Bool.and_eq_true, List.all_eq_true] at k
    exact k.1.1 u (List.mem_range'_1.2 ⟨a, b⟩) x m
  have hh := has_ok o1 hb (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨F, List.forall_mem_map.2 fun x (m : x ∈ (List.range' (2 ^ 30) (8 * 2 ^ B.d.NI)).filter fun x => (kl (tau h x)).all (kn Kn ·.1)) =>
    (RowChecker.holds_eq y (var x) (sub h.D (kl (tau h x)))).2 (by rw [← sub_eq _ fun e a => i _ (List.all_eq_true.1 (List.mem_filter.1 m).2 e a), lcv_var, kv, hy])⟩, List.forall_mem_map.2 fun x (m : x ∈ (List.range (4 * 2 ^ B.d.NI)).filter fun x => h.on (x / 4) && kn Kn (256 * (x / 4) + (180 + x % 4))) => by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at m
    exact ((bl y (fun _ _ => rfl) (x / 4) (by omega)).on m.2.1).2.2.2.2.2 (x % 4) (by omega) m.2.2⟩)
  let v0 : Nat → K := fun x => if h.pk x then (BitVec.ofBoolListLE ((List.range 64).map fun z => y (h.g x z) = 1#64)).cast (by simp) else y x
  have e0 : ∀ x, pl h x = true → v0 x = y x := fun x p => if_neg (by simp [(P p).2.2])
  obtain ⟨v, e1, G⟩ := ca v0 ((e0 _ k0).trans o1) fun I p => (bl v0 e0 I p).al
  have e : ∀ x, pl h x = true → v x = y x := fun x p => (e1 x (P p).2.1).trans (e0 x p)
  refine ⟨v, (e _ k0).trans o1, fun q m => ?_, fun I p => (G I p).1, fun I p r m => cols_congr (y := y) (fun x u => ?_) ?_, fun j p => ?_⟩
  · obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, -⟩ := k2 q m
    rw [e _ a1, e1 _ a3]
    simp only [v0, if_pos a2, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD, List.getElem?_map, List.getElem?_range a4, Option.map_some, Option.getD_some, a5]
    rcases bt q m with z | z <;> rw [z] <;> rfl
  rotate_left
  · rw [← instB_congr (G := fun k sl I => ((buckets B.d.kb (132 * 2 ^ B.d.NI) B.d.rows).getD (key B.d.kb k sl I) []).flatMap (atF B.d.kb k sl I)) (G' := LayoutChecks.G B.d) fun k a s q => lookF _ p a q] at m; exact hh _ _ (k5 I p r m).2
  · obtain ⟨⟨a1, a2⟩, a3⟩ := k3 j p
    rw [lcv_congr _ fun x m => e _ (a1 x m), ← nz a3, kv, i _ a2]
  rw [← instB_congr (G := fun k sl I => ((buckets B.d.kb (132 * 2 ^ B.d.NI) B.d.rows).getD (key B.d.kb k sl I) []).flatMap (atF B.d.kb k sl I)) (G' := LayoutChecks.G B.d) fun k a s q => lookF _ p a q] at m
  rcases (k5 I p r m).1 x u with a | a
  · exact (if_pos (P a).1).trans (e x a)
  rw [extF, hy, tau, if_neg (by omega), if_neg (by omega)]; dsimp only
  have l : (x - 2 ^ 30) / 8 < 2 ^ B.d.NI := by omega
  have := Nat.mod_lt (x - 2 ^ 30) (show 0 < 8 by omega)
  generalize (x - 2 ^ 30) / 8 = J, (x - 2 ^ 30) % 8 = t at *
  cases z : h.on J
  · exact (G J l).2.2 ((bl v e J l).off z) t this
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := (bl v e J l).on z
  have q := out_eq (bk J a1) (gateF_sound g (G J l).1) a2 a3 a4 a5
  rw [if_neg (by simp)]; split
  · rw [vl_one]; exact (q t ‹_›).1.trans (one_kmul _).symm
  obtain ⟨t, rfl⟩ : ∃ s, t = 4 + s := ⟨t - 4, by omega⟩
  split
  · rw [vl_one, show 176 + (4 + t) = 180 + t by omega]; exact ((q t (by omega)).2 ‹_›).trans (one_kmul _).symm
  · next n => exact (G J l).2.1 (by rw [a3, BitVec.getLsbD_and, Bool.eq_false_iff.2 n]; rfl) t (by omega)
end CommitFirst.Back
#print axioms CommitFirst.Back.back_ok

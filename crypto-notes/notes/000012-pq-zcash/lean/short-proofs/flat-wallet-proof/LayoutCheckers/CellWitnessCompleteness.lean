import LayoutCheckers.GateTableCompleteness
import LayoutCheckers.CellWitnessSoundness
import LedgerRules.CompletenessEnd
/-! Completeness side: a witness of the circuit gives cells that meet the rows of the proof system. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits
variable {w v : Nat → K}
theorem sb_ok {f} : ∀ l : Lc, (∀ e ∈ l, lcv w (f e.1) = kT (v e.1)) → lcv w (sb f l) = lcv v l
  | [], _ => rfl
  | e :: l, h => by rw [sb, List.flatMap_cons, lcv_append, lcv_scale, h e (by simp), lcv_cons, ← sb_ok l fun x m => h x (by simp [m])]; rfl
theorem sbR_ok {f} {r : RowChecker.Row} {P : Lc → Bool} (k : ∀ l, P l = true → lcv w (sb f l) = lcv v l) (a : r.ps.all (fun p => P p.1 && P p.2) = true) (c : P r.c = true) :
    (sbR f r).Holds w ↔ r.Holds v := by
  have : ∀ ps : List (Lc × Lc), ps.all (fun p => P p.1 && P p.2) = true → dotv w (ps.map fun p => (sb f p.1, sb f p.2)) = dotv v ps := fun ps h => by
    induction ps with
    | nil => rfl
    | cons p l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rw [List.map_cons, dotv, dotv, ih h.2, k _ h.1.1, k _ h.1.2]
  unfold Row.Holds sbR; rw [this _ a, k _ c]
theorem tbl_ok {l : List RowChecker.Row} (h : ∀ r ∈ l, r.Holds w) {i : Nat} {s} (e : (tbl l)[i]? = some s) : s.Holds w := by
  have := Array.mem_of_getElem? e
  simp only [tbl, List.mem_toArray, List.mem_cons, List.mem_flatMap] at this
  obtain rfl | ⟨r, a, c⟩ := this
  · rfl
  · exact (parts_iff w r).2 (h r a) s c
theorem has_tbl {l : List RowChecker.Row} (h : ∀ r ∈ l, r.Holds w) {i} (r) (e : hasR (tbl l) i r = true) : r.Holds w :=
  (parts_iff w r).1 fun s m => tbl_ok h (of_decide_eq_true (List.all_eq_true.1 e s m))
def DfOk (w : Nat → K) (A : Array (Option Lc)) : Prop := ∀ x l, A.getD x none = some l → lcv w l = kT (w x)
theorem rsv_ok {A} (h : DfOk w A) : ∀ n x, lcv w (rsv A n x) = kT (w x)
  | 0, _ => lcv_var ..
  | n + 1, x => by
    rw [rsv]; split
    · exact lcv_var ..
    · next l e => rw [sb_ok l fun y _ => rsv_ok h n y.1, h x l e]
theorem sigma_ok {d h B} (k : ∀ r ∈ B, Row.Holds w r) (x) : lcv w ((sigma d h B).getD x (var x)) = kT (w x) := by
  simp only [sigma, replay]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]; split
  swap
  · exact lcv_var ..
  rw [Option.map_some, Option.getD_some, lcv_norm]
  refine rsv_ok (foldl_inv _ _ (fun j l c => ?_) fun A s t _ => ?_) _ _
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at c; split at c <;> simp at c
  · split
    swap
    · exact s
    rename_i e; intro j l c
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at c
    split at c
    · subst j; split at c <;> simp only [Option.getD_some, Option.getD_none, Option.some.injEq, reduceCtorEq] at c
      rw [← c, lcv_norm, lcv_append, lcv_scale, lcv_norm, sb_ok _ fun y _ => rsv_ok s _ y.1, ← show T.zero = _ from has_tbl k _ e, lcv_var, fmul_zero, zero_fadd]
    · exact s j l (by rwa [Array.getD_eq_getD_getElem?])
theorem cst (h1 : w 168 = 1#64) (c l) : lcv w ((168, kT c) :: l) = fadd (kT c) (lcv w l) := by rw [lcv_cons, h1]; exact congrArg (fadd · _) (fmul_one _)
theorem ob_congr {z z' : Nat → K} (a : z 166 = z' 166) (l : z 167 &&& msk = z' 167 &&& msk) (m : ∀ j, 168 ≤ j → j < 180 → z j = z' j) : ob z = ob z' := by
  funext j i; unfold ob Vz BlockPlanes.st BlockPlanes.bt
  rw [halves_congr (a := 176) (n := 4) fun j p q => m j (by omega) q, halves_congr (a := 168) (n := 8) fun j p q => m j p (by omega), (lf_congr l).1 56 (by omega),
    show half z 334 &&& _ = half z' 334 &&& _ from (lf_congr l).2 0 (by omega), show half z 335 &&& _ = half z' 335 &&& _ from (lf_congr l).2 32 (by omega),
    show half z 332 = half z' 332 from congrArg (BitVec.extractLsb' _ 32) a, show half z 333 = half z' 333 from congrArg (BitVec.extractLsb' _ 32) a]
/-- the block meets the four plane layers on some wires -/
def Lay (z : Nat → K) : Prop := ∃ y U, (∀ j, 166 ≤ j → j < 256 → y j = z j) ∧ BlockPlanes.Rows y U
theorem sem {z} (k : BK RealLg z) (h : (z 167).getLsbD 56 = false → Lay z) : ∀ t < 4, ∀ i < 64, (z (184 + t)).getLsbD i = (ob z (2 * t) i ^^ ob z (2 * t + 8) i) ∧
    ((z 167).getLsbD 63 && ((z (180 + t)).getLsbD i ^^ (z (176 + t)).getLsbD i ^^ ob z (2 * t + 8) i)) = false := fun t c i l => by
  obtain ⟨y, U, e, R⟩ : Lay z := by
    cases o : (z 167).getLsbD 56
    · exact h o
    · exact ⟨_, _, fun j p _ => BlockPlanes.zK_hi p, Good.rows ⟨graph_real ▸ k, fun n => nomatch o.symm.trans n⟩⟩
  rw [← ob_congr (e _ (by omega) (by omega)) (by rw [e _ (by omega) (by omega)]) fun j p q => e j (by omega) (by omega), ← e _ (by omega) (by omega),
    ← e 167 (by omega) (by omega), ← e (180 + t) (by omega) (by omega), ← e (176 + t) (by omega) (by omega)]
  have v : Vz y = BlockPlanes.st y U 56 := BlockPlanes.st_rounds R 7 0 rfl
  have a := R.2 (20 + t) (by omega) i l
  have b := R.2 (12 + t) (by omega) i l
  simp (disch := omega) only [BlockPlanes.chk, if_neg, if_pos, BlockPlanes.ABC.T, show (20 + t) % 4 = t by omega, show (12 + t) % 4 = t by omega, Nat.zero_add, Nat.add_comm 8, BlockPlanes.bt] at a b
  rw [ob, ob, v]
  exact ⟨by simpa using a, by rwa [Bool.xor_false] at b⟩

theorem blkC_ok {b d h Cn sel I L D inv ix} {has : RowChecker.Row → Bool} {W0 : Nat → Lc} (g1 : gateOk b d sel = true) (g2 : gcOk b d sel (Ms b d) L D inv ix = true)
    (hh : ∀ r, has r = true → r.Holds w) (h1 : w 168 = 1#64) (bk : I < d.NB → BK RealLg (blk w I))
    (lay : I < d.NB → (h.H I).m = 1 → (blk w I 167).getLsbD 56 = false → Lay (blk w I))
    (k : blkC b d h Cn sel has ((h.P.map fun p => let k := prop ((facts b d (Ms b d) L).take p.2) p.1; (k, outZ b d k)).getD · (#[], false)) W0 I = true) :
    (∀ r ∈ muxR h I, r.Holds w) ∧ ∃ Y, Gates b d sel Y ∧ (∀ t < 8, lcv w (oF h I t) = kT (out b d sel Y t)) ∧ (∀ u, 44 ≤ u → Y u = (lcv w (mp h (W0 u))).c0) ∧
      ∀ u < 44, ∀ cell, cell (1024 * Cn) = 1#64 → (∀ c, h.S c = 2 ^ 40 + 64 * I + u → cell c = Y u) → (lcv cell (W0 u)).c0 = Y u := by
  have E : ∀ {a b}, has ⟨[], a ++ b⟩ = true → (lcv w a).c0 = (lcv w b).c0 := fun e => congrArg _ ((holds_eq w _ _).1 (hh _ e))
  have z1 : ∀ j, lcv w (var (256 * I + j)) = kT (blk w I j) := fun j => lcv_var ..
  obtain ⟨Z, hW⟩ : ∃ Z : Nat → K, ∀ u, (lcv w (mp h (W0 u))).c0 = Z u := ⟨_, fun _ => rfl⟩
  generalize blk w I = z at *
  have rd : ∀ {a n}, ((List.range' a n).all fun j => has ⟨[], var (256 * I + j) ++ mp h (W0 (vwd (j - 122)))⟩) = true → ∀ j, a ≤ j → j < a + n → zI Z j = z j := fun e j p q => by
    have := E (List.all_eq_true.1 e j (List.mem_range'_1.2 ⟨p, q⟩)); rw [z1, hW] at this; exact this.symm
  have E0 : ∀ {u}, has ⟨[], mp h (W0 u) ++ []⟩ = true → Z u = 0#64 := fun e => (hW _).symm.trans (E e)
  have Ec : ∀ {u c}, has ⟨[], mp h (W0 u) ++ [(168, kT c)]⟩ = true → Z u = c := fun e => (hW _).symm.trans ((E e).trans (by rw [cst h1]; exact BitVec.xor_zero))
  simp only [blkC, Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨pa, pb⟩, wi⟩, ad⟩, k⟩ := k
  have al : Block.AluRel (zI Z) := by
    unfold Block.AluRel Block.cin; split at ad
    · rw [Bool.and_eq_true] at ad
      rw [rd ad.2 188, rd ad.2 189, rd ad.2 190, rd ad.2 191, rd ad.2 192]; exact (bk (of_decide_eq_true ad.1)).2.2; all_goals omega
    · have := fun u m => E0 (List.all_eq_true.1 ad u m)
      rw [show zI Z 188 = 0#64 from this 58 (by decide), show zI Z 189 = 0#64 from this 59 (by decide), show zI Z 190 = 0#64 from this 60 (by decide),
        show zI Z 191 = 0#64 from this 61 (by decide), show zI Z 192 = 0#64 from this 62 (by decide)]; simp
  suffices (sel → Block.SelRel (zI Z)) ∧ (∀ r ∈ muxR h I, r.Holds w) ∧ ∀ Y, Wired b d sel (facts b d (Ms b d) L) Z Y → ((h.H I).m = 0 → ∀ t < 8, out b d sel Y t = 0#64) →
      ∀ t < 8, lcv w (oF h I t) = kT (out b d sel Y t) by
    obtain ⟨Y, y⟩ := gate_ex g1 g2 Z al this.1
    have pt : ∀ i, ((h.P.getD i ([], 0)).1.all fun e => decide (166 ≤ e.1 ∧ e.1 < 180) && has ⟨[], mp h (W0 (vwd (e.1 - 122))) ++ [(168, kT e.2)]⟩) = true → ∀ R,
        (h.P.map fun p => let k := prop ((facts b d (Ms b d) L).take p.2) p.1; (k, outZ b d k)).getD i (#[], false) = R →
        (∀ u < 44, ∀ c, dead b d R.1 u c = true → Y u = c) ∧ (R.2 = true → ∀ t < 8, out b d sel Y t = 0#64) := fun i p R e => by
      rw [Array.getD_eq_getD_getElem?] at p e; rw [Array.getElem?_map] at e
      cases q : h.P[i]? <;> rw [q] at p e <;> subst e
      · refine ⟨fun u c y e => ?_, nofun⟩
        have := List.all_eq_true.1 e 0 (by decide)
        rw [if_pos (by omega)] at this; simp at this
      · rename_i P; rw [Option.map_some, Option.getD_some]; rw [Option.getD_some] at p; dsimp only
        exact y.pat P.1 P.2 fun x m => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 p x m)).imp of_decide_eq_true Ec
    refine ⟨this.2.1, Y, y.gates, this.2.2 Y y fun m => (pt _ pa _ rfl).2 (by rw [if_pos m, Bool.and_eq_true] at k; exact k.2), fun u c => by rw [hW, y.io u c], fun u c cell o s => ?_⟩
    have q := List.all_eq_true.1 wi u (List.mem_range.2 c)
    have p := (pt (if u < 43 then h.pa I else h.pb I) (by split <;> assumption) _ rfl).1 u c
    split at q
    · next e => rw [e, p _ q]; rfl
    · next x e =>
      rw [e, lcv_cons]; split at q
      · next n => rw [n, o, p _ q]; exact congrArg T.c0 ((fadd_zero _).trans (fmul_one _))
      · rw [(of_decide_eq_true q).1, s _ (of_decide_eq_true q).2]; exact congrArg T.c0 ((fadd_zero _).trans (one_fmul _))
    · cases q
  clear pa pb wi ad
  split at k <;> rename_i m0 <;> simp only [Bool.and_eq_true] at k
  · exact ⟨fun _ u _ p => by simp [show zI Z 167 = 0#64 from E0 k.1] at p, by simp [muxR, m0], fun Y _ o t c => by rw [oF, if_pos m0, o m0 t c]; rfl⟩
  obtain ⟨⟨⟨nb, r1⟩, r2⟩, k⟩ := k
  have nb := of_decide_eq_true nb
  have bk := bk nb
  have m := rd r2
  have fin : zI Z 167 &&& msk = z 167 &&& msk → ((z 167).getLsbD 56 = false → Lay z) → (∀ t < 4, ∃ x, lcv w (oF h I (4 + t)) = kT x ∧ ∀ i < 64,
      x.getLsbD i = ((z 167).getLsbD 63 && ((sel && (zI Z (180 + t)).getLsbD i) ^^ (z (180 + t)).getLsbD i))) →
      ∀ Y, Wired b d sel (facts b d (Ms b d) L) Z Y → ((h.H I).m = 0 → ∀ t < 8, out b d sel Y t = 0#64) → ∀ t < 8, lcv w (oF h I t) = kT (out b d sel Y t) := fun l a c Y y _ t p => by
    have o := ob_congr (rd r1 166 (by omega) (by omega)) l m
    by_cases q : t < 4
    · rw [oF, if_neg m0, if_pos q, z1]
      exact congrArg kT (BitVec.eq_of_getLsbD_eq fun i s => by rw [y.lo t q i s, o, (sem bk a t q i s).1])
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
      obtain ⟨x, e, f⟩ := c t (by omega)
      refine e.trans (congrArg kT (BitVec.eq_of_getLsbD_eq fun i s => ?_))
      have := (sem bk a t (by omega) i s).2
      rw [f i s, y.hi t (by omega) i s, o, (lf_congr l).1 63 (by omega), m (176 + t) (by omega) (by omega)]; revert this
      generalize (sel && _) = u
      cases u <;> cases (z 167).getLsbD 63 <;> cases (z (180 + t)).getLsbD i <;> cases (z (176 + t)).getLsbD i <;> cases ob z (2 * t + 8) i <;> decide
  split at k <;> rename_i m1 <;> simp only [Bool.and_eq_true] at k
  · obtain ⟨⟨rfl, s1⟩, s2⟩ := k
    have l := rd s1 167 (by omega) (by omega)
    refine ⟨fun _ u p q => ?_, by simp [muxR, m1], fin (by rw [l]) (lay nb m1) fun t p => ⟨0#64, by rw [oF, if_neg m0, if_neg (by omega), if_neg (by simp [m1])]; rfl,
      fun i _ => by rw [rd s2 _ (by omega) (by omega)]; simp⟩⟩
    rw [rd s2 _ (by omega) (by omega), m _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact bk.2.1 u p (l ▸ q)
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := k
  obtain ⟨β, hb⟩ : ∃ β, lcv w (kl (h.H I).be) = kT β := ⟨_, kl_kT w _⟩
  have s1 := E s1
  rw [z1, cst h1, lcv_scale, hb, kT_mul, kT_add] at s1
  have s2 : zI Z 167 = _ := Ec s2
  have bb : β = 0#64 ∨ β = 1#64 := by
    have := (holds_mul w _ _ _).1 (hh _ s6)
    simp only [lcv_append, lcv_scale, hb, lcv_var, h1, apply_ite (lcv w), kT_mul, kT_add] at this
    have k : kmul (kmul (h.H I).al β) (kmul (h.H I).bt (β ^^^ 1#64)) = 0#64 := by
      split at this
      · rw [kT_add, kT_mul] at this
        have := kT_inj this
        rw [kmul_xor] at this; simpa using this
      · exact kT_inj ((kT_mul _ _).symm.trans ((congrArg _ (fadd_zero _).symm).trans this))
    simp only [kmul_eq_zero] at k
    simpa [of_decide_eq_true s4, of_decide_eq_true s5] using k
  have lf : β = 0#64 ∧ z 167 = (h.H I).l0 ∨ β = 1#64 ∧ z 167 = (h.H I).l0 ^^^ (h.H I).dl := bb.imp (fun e => ⟨e, by simpa [e, kT] using s1⟩) fun e => ⟨e, by simpa [e, kT] using s1⟩
  have l : z 167 &&& msk = (h.H I).l0 &&& msk := by
    rcases lf with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
    have := congrArg (·.getLsbD i) (of_decide_eq_true s3)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this ⊢
    rw [Bool.and_xor_distrib_right, this, Bool.xor_false]
  refine ⟨fun _ u p q => ?_, fun r q => ?_, fin (by rw [l, s2, BitVec.and_assoc, BitVec.and_self]) (fun o => by rw [(lf_congr l).1 56 (by omega), s7] at o; cases o) fun t p => ?_⟩
  · rw [s2, BitVec.getLsbD_and, (by decide +kernel : ∀ u < 12, msk.getLsbD (57 + u / 2) = false) u p] at q; simp at q
  · rw [muxR] at q; dsimp only at q; split at q
    · cases q
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at q
    obtain ⟨p, p1, q, ⟨q1, e, b0, b1⟩, rfl⟩ := q
    refine (holds_mul w _ _ _).2 ?_
    rw [lcv_append, lcv_append, hb, z1, z1, z1, kT_add, kT_add, kT_mul]
    rcases lf with ⟨rfl, f⟩ | ⟨rfl, f⟩
    · rw [show z (180 + p % 4) = z (inW p) from bk.2.1 p p1 (f ▸ b0)]; simp
    · rw [e, show z (180 + q % 4) = z (inW q) from bk.2.1 q q1 (f ▸ b1)]; simp
  · have c : ∀ i, (sel && (zI Z (180 + t)).getLsbD i) = false := fun i => by
      cases sel
      · rfl
      · rw [zI, (by decide : ∀ t < 4, vwd (180 + t - 122) = 64 + t) t p, E0 (List.all_eq_true.1 s8 t (List.mem_range.2 p))]; simp
    simp only [c, (lf_congr l).1 63 (by omega), Bool.false_xor]
    rw [oF, if_neg m0, if_neg (by omega)]
    cases (h.H I).l0.getLsbD 63
    · exact ⟨0#64, by rw [if_neg (by simp)]; rfl, by simp⟩
    · exact ⟨_, by rw [if_pos ⟨m1, rfl⟩, z1], fun i _ => by rw [← Nat.add_assoc]; rfl⟩

theorem Wl_dI' (d : Dp) (Cn) {I n} (h : I < n) (u) : Wl (dI d (bkt n (· % 65536) d.RF) (bkt n (·.1 % 65536) d.CN) I) Cn I u = Wl d Cn I u := by
  simp only [Wl, dI, Array.getD_eq_getD_getElem?, bkt_get _ _ _ h, Option.getD_some, List.filter_filter]
  congr 2 <;> exact List.filter_congr fun x _ => by simp; tauto
variable {h : HC} {c b : ByteArray} {Cn id : Nat} {sel : Bool} (g : gateOk b (parse b) sel = true) (k : cpOk b h Cn c sel id = true)
include g k
/-- **Completeness of the loader and of the gate tables.**  A cell that is no wire holds the word S of w. -/
theorem le_complete (h1 : w 168 = 1#64) (bk : ∀ I, wd c 1 + I < wd c 2 → BK RealLg (blk w I)) (sat : (glueC c).Sat w)
    (h2 : w 173 = .ofNat 64 id) (h3 : w 174 = 0#64) (h4 : w 175 = 0#64)
    (lay : ∀ I, wd c 1 + I < wd c 2 → (h.H I).m = 1 → (w (256 * I + 167)).getLsbD 56 = false → Lay (blk w I)) :
    ∃ cell, Rel b (parse b) sel Cn cell (fun i => w (169 + i)) ∧ ∀ j, h.S j < 2 ^ 40 → cell j = w (h.S j) := by
  simp only [cpOk, cpL, rowsOk, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at k
  obtain ⟨g2, k1, k2, k3, k4, k5⟩ := k
  obtain ⟨o1, nb⟩ := of_decide_eq_true k1
  generalize parse b = d at *
  have F := (rowsG_iff _ _).2 sat
  have B : ∀ r ∈ baseR d h c id, r.Holds w := by
    simp only [baseR, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨(holds_eq w _ _).2 (by rw [lcv_var, cst h1, h2]; exact (fadd_zero _).symm), by rw [Row.Holds, lcv_var, h3]; rfl, by rw [Row.Holds, lcv_var, h4]; rfl, fun q _ r m => ?_, F⟩
    rw [selR] at m; split at m
    swap
    · cases m
    rename_i e
    simp only [List.mem_map, List.mem_filter, List.mem_range] at m
    obtain ⟨u, ⟨p, s⟩, rfl⟩ := m
    have := (holds_eq w _ _).1 (has_tbl F _ e.2)
    rw [lcv_var, cst h1] at this
    rw [← kT_inj (this.trans (fadd_zero _))] at s
    exact (holds_eq w _ _).2 (by rw [lcv_var, lcv_var]; exact congrArg kT ((bk q.1 (by omega)).2.1 u p s))
  have σ : ∀ r, (sbR (fun x => (sigma d h (baseR d h c id)).getD x (var x)) r).Holds w ↔ r.Holds w := fun r =>
    sbR_ok (P := fun _ => true) (fun l _ => sb_ok l fun e _ => sigma_ok B _) (by simp) rfl
  generalize (fun x => (sigma d h (baseR d h c id)).getD x (var x)) = s at *
  have B1 := List.forall_mem_map.2 fun r m => (σ r).2 (B r m)
  have H := fun I (p : I < 2 ^ d.NI) => blkC_ok g g2 (fun r e => (σ r).1 (has_tbl B1 _ e)) h1 (fun q => bk I (by omega)) (fun q => lay I (by omega)) (List.all_eq_true.1 k4 I (List.mem_range.2 p))
  have B2 := List.forall_mem_map.2 fun r m => (σ r).2 (List.forall_mem_flatMap.2 (fun I p => (H I (List.mem_range.1 p)).1) r m)
  choose! Y y1 y2 y3 y4 using fun I p => (H I p).2
  obtain ⟨cell, c1, c2⟩ : ∃ cell : Nat → K, (∀ j, h.S j < 2 ^ 40 → cell j = w (h.S j)) ∧ ∀ j I, ∀ u < 44, h.S j = 2 ^ 40 + 64 * I + u → cell j = Y I u :=
    ⟨fun j => if h.S j < 2 ^ 40 then w (h.S j) else Y ((h.S j - 2 ^ 40) / 64) ((h.S j - 2 ^ 40) % 64), fun j p => if_pos p, fun j I u p e => by
      dsimp only; rw [if_neg (by omega), show (h.S j - 2 ^ 40) / 64 = I by omega, show (h.S j - 2 ^ 40) % 64 = u by omega]⟩
  have one : cell (1024 * Cn) = 1#64 := by rw [c1 _ (by omega), o1, h1]
  have M : ∀ l : Lc, (∀ e ∈ l, h.S e.1 < 2 ^ 40) → lcv w (mp h l) = lcv cell l := fun l p => sb_ok l fun e m => by rw [lcv_var, c1 _ (p e m)]
  have W : ∀ I < 2 ^ d.NI, Wv d Cn cell I = Y I := fun I p => funext fun u => by
    by_cases q : u < 44
    · rw [← y4 I p u q cell one fun j => c2 j I u q, Wl_dI' _ _ p]; rfl
    · rw [y3 I p u (by omega), Wl_dI' _ _ p, M _ fun e m => ?_]; rfl
      simp only [Wl, List.mem_append, List.mem_map, List.mem_filter] at m
      rcases m with ⟨y, ⟨a, t⟩, rfl⟩ | ⟨y, -, rfl⟩
      · exact (of_decide_eq_true (List.all_eq_true.1 k2 y a)).resolve_left (by rw [(of_decide_eq_true t).2]; exact q)
      · dsimp only; omega
  refine ⟨cell, ⟨one, fun I p => W I p ▸ y1 I p, fun I p r m => ?_, fun i p => ?_⟩, c1⟩
  · have := List.all_eq_true.1 k5 I (List.mem_range.2 p)
    rw [instF_congr (G' := G d) fun k a s q => lookF _ p a q] at this
    have := List.all_eq_true.1 this r m
    simp only [Bool.and_eq_true] at this
    refine (sbR_ok (w := w) (f := tau h) (fun l a => sb_ok l fun e m => ?_) this.1.1 this.1.2).1 ((σ _).1 ((parts_iff w _).1 fun s m =>
      (of_decide_eq_true (List.all_eq_true.1 this.2 s m)).elim (tbl_ok B1) (tbl_ok B2)))
    have := List.all_eq_true.1 a e m
    rw [tau, ext]; split at this <;> rename_i q <;> have := of_decide_eq_true this
    · rw [if_pos q, if_pos q, lcv_var, c1 _ this]
    · rw [if_neg q, if_neg q, W _ (by omega), y2 _ (by omega) _ (by omega)]
  · have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 k3 i (List.mem_range.2 p))
    rw [← M _ fun e m => of_decide_eq_true (List.all_eq_true.1 this.1 e m), (holds_eq w _ _).1 ((σ _).1 (has_tbl B1 _ this.2)), lcv_var]
/-- the join with the completeness side -/
theorem fl_fills {ex n y} (l : loads c (CompiledCircuits.parse ex) n = true) (f : Fills ex n id y (fun _ => 0#64) w) :
    ∃ cell x, d4 x 0 = y ∧ Rel b (parse b) sel Cn cell x := by
  have : wd c 2 = wd c 1 + (CompiledCircuits.parse ex).NB := by simp only [loads, Bool.and_eq_true, decide_eq_true_eq] at l; exact l.1.1.2
  obtain ⟨cell, r, -⟩ := le_complete g k f.1.one (fun I e => f.1.bk I (by omega)) ((loads_iff l _).2 f.1.rows) f.1.id f.2.1 f.2.2.1
    fun I _ _ _ => let ⟨z, U, a, r⟩ := f.2.2.2 I; ⟨z, U, fun j _ q => a j q, r⟩
  exact ⟨cell, _, f.1.pub, r⟩
end LayoutChecks
#print axioms LayoutChecks.le_complete
#print axioms LayoutChecks.fl_fills

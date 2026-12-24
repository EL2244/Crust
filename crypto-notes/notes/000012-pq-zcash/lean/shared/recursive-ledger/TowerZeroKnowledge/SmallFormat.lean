import TowerProofs.Blake3GateCompleteness
import TowerProofs.FormatKinds
import TowerProofs.RegistryMaskedNoSeal
import TowerZeroKnowledge.BuiltNodeHiding
import TowerZeroKnowledge.BuiltShapes
/-! The hypotheses of safeQ, safeMX and hides can be met by a small lane program at built levels, and the conditions on shapes of the leaf's hiding theorems by a built shape. -/
namespace TowerProofs.SmallFormat
open ReferenceVerifier SlotProgramsModel SliceQuantum CellTableRel Finset
open Rgs (dK0)
/-- hint word k -/
def hint (k : ℕ) : ℕ := (512 + k / 32) * 4096 + 20 + k % 32
/-- the slot of pad i, counted from the first pad slot; the four layer products and the product of the claim take a slot each -/
def pad (i : ℕ) : ℕ := i + [47, 126, 201, 276].countP (· ≤ i)
def prd (i : ℕ) : ℕ := if i = 285 then 293 else pad i + 3
def leaves : List ℕ := [44, 123, 198, 273, 285]
/-- Form k + 1 is hint word k, and form 303 is an output word of the call plus public word 1. Slots 1 to 5 multiply pads, slot 6 is a free product, slot 7 ties the call to the statement;
slot 8 holds a value of table 0 at the factors in slots 16 to 19; the pads start at slot 2048. -/
def prog : Prog where
  inb := 9
  ns := 4096
  cls := #[]
  view := #[(Array.range 128).map fun i => Q.of (2 ^ i)]
  form := ([] :: (List.range 302).map (fun k => [(hint k, 0, (1 : Q))]) ++ [[(12, 0, 1), (2 * 512 * 4096 + 53, 0, 1)]]).toArray
  sa := (0 :: leaves.map (pad · + 1) ++ [295]).toArray
  sb := (0 :: leaves.map (fun i => pad (i + 1) + 1) ++ [296]).toArray
  sc := (0 :: leaves.map (prd · + 1) ++ [297, 303]).toArray
  sx := ((List.range 20).map (fun s => if s = 8 then 298 else if 16 ≤ s then 283 + s else 0) ++ List.replicate 2028 0 ++ List.range' 1 294).toArray
  ct := #[⟨0, 1, 2, 3⟩]
  clm := [(0, 8, [some [16, 17], none, some [18, 19], none, none, none, none, none])]
def fmt (mf : ℕ) (lv : List ReferenceVerifier.Lv) : ReferenceVerifier.Fmt := TL.nP prog ⟨0, 4, 4, 8, 1, 11, mf, 1, 11, true, lv, 0, 0, 0, 1, 2, 3, 12, 4096, 8, 1, 0, 0, fun i => if i = 0 ∨ i = 2 then 1 else 0, 0,
  [(0, [some 0, none, some 1])], [(0, 16, 2), (2, 18, 2)], []⟩
def fmtP : ReferenceVerifier.Fmt := fmt 320 (lvF [[1, 128, 13, 29, 22, 13, 13], [4, 512, 9, 23, 22, 13, 7]])
def q0 : ReferenceVerifier.Lv := ⟨1, 256, 13, 24, 24, 13, 14⟩
def q1 : ReferenceVerifier.Lv := ⟨4, 1024, 9, 20, 24, 13, 7⟩
def fmtM : ReferenceVerifier.Fmt := fmt 240 [q0, q1]
def pads : Pads := ⟨(2048 + pad ·), fun i _ => 2048 + prd i, 0, lg 12, []⟩
theorem sides_ok (mf lv) : (sides (fmt mf lv) prog).all id = true := by
  show (sides (fmt 0 []) prog).all id = true
  decide +kernel
/-- true values: the fixed tables below 11, the program's own table above -/
noncomputable def tv (t : ℕ) (v : List (List Q)) : Q := let y := WeightExact.vx v; if t < 11 then tabN t y else tabP prog y (inner prog.view y)
theorem tabs (mf lv) : ∃ TB, Tabs (fmt mf lv) prog TB tv :=
  tabs_ex (fun t y => if t < 11 then tabN t y else tabP prog y (inner prog.view y))
    (fun t => by split; exacts [ProgramTables.tabN_ml ‹_›, ProgramTables.tabP_ml _ _]) (fun _ l => funext fun _ => if_pos l) (funext fun _ => if_neg (show ¬ 11 < 11 by omega))
/-- all hypotheses of safeQ -/
theorem plain_met : ∃ TB q r p s, ReferenceVerifier.Good fmtP prog TB q r p s ∧ 4096 ≤ (coin0 1024).n ∧ Tabs fmtP prog TB tv :=
  have ⟨TB, t⟩ := tabs 320 _; have ⟨p, s, b⟩ := bot_fmt2 fmtP rfl rfl rfl rfl
  ⟨TB, _, _, p, s, good_of_sides TB (sides_ok ..) rfl rfl ⟨rfl, rfl, b⟩ ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, by show 4096 ≤ 1 + 4 * 1024; omega, t⟩
theorem masks_ok : (MaskedSides.sides0 fmtM prog 2048 pads.lw pads.lp 0 [] fun i _ => leaves.idxOf i + 1).all id = true := by decide +kernel
theorem masked (TB) : GoodM fmtM prog TB pads q0 q1 [] lvlP[12] lvlP[13] [] ∧ GoodX fmtM prog ∧ GoodH fmtM prog 2048 q0 ∧ GoodR0 fmtM TB pads 2048 (pass0 fmtM 2048) :=
  goodV0 TB (sides_ok ..) rfl rfl rfl (bot_V fmtM rfl rfl rfl) masks_ok
/-- all hypotheses of safeMX and of runM0 -/
theorem masked_met : ∃ TB, GoodM fmtM prog TB pads q0 q1 [] lvlP[12] lvlP[13] [] ∧ GoodX fmtM prog ∧ 4096 ≤ (coin0 1024).n ∧ Tabs fmtM prog TB tv ∧
    GoodH fmtM prog 2048 q0 ∧ fmtM.lv = [q0, q1] ∧ GoodR0 fmtM TB pads 2048 (pass0 fmtM 2048) :=
  have ⟨TB, t⟩ := tabs 240 _; have g := masked TB; ⟨TB, g.1, g.2.1, by show 4096 ≤ 1 + 4 * 1024; omega, t, g.2.2.1, rfl, g.2.2.2⟩
theorem codec (w) : dK0 (fl w) = (w.getD · 0) := by have := toQ_fl w []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [toQ]
/-- the side conditions of hiding for the masked verifier of this format, with its error bounds; the free product is in slot 6 -/
theorem tz_met (TB) (un : List TowerField.K → ℕ → Q) : let Z := mkV (coin0 1024) fmtM prog TB pads
    let N := (coin0 1024).core 4 dK0 (shY ((kl fmtM).sys prog)) 18 (lvM (coin0 1024) un fmtM q0 lvlP[12]) []
    Z.g.TZ N (Z.Y N) (fix Q 32) (· < 1024) (fun a => 2560 ≤ a ∧ a < 2752) (fun a => 2752 ≤ a ∧ a < 2816) (Ico 352256 360448) (IndexMaps.brev 12 6) ∧
      Z.OK N (1 / 2 ^ (128 + 4)) ∧ Z.YOK N fl ∧ ∀ m, N.dK (fl m) = (m.getD · 0) :=
  have m : 4096 ≤ (coin0 1024).n := by show 4096 ≤ 1 + 4 * 1024; omega
  have a := mkV_ok dK0 (masked TB).1 m (lvM (coin0 1024) un fmtM q0 lvlP[12])
  ⟨mz dK0 un (masked TB).1 m (by decide +kernel), a, Mk.yok a (mrp (masked TB).1 (fun i => i.elim0) nofun) codec, codec⟩
/-- the number of a hint word; words below 297 are free: pads, their products, and the three words of slot 6 -/
def num (n : ℕ) : ℕ := (n / 4096 - 512) * 32 + (n % 4096 - 20)
def free (n : ℕ) : Bool := num n < 297
def role (n : ℕ) : ℕ := if num n = 294 then 1 else if num n = 295 then 2 else num n - [47, 127, 203, 279].countP (· < num n) + 3
def prodOf (n : ℕ) : Option (ℕ × ℕ) := if num n = 296 then some (hint 294, hint 295) else (leaves.find? (prd · = num n)).map fun i => (hint (pad i), hint (pad (i + 1)))
theorem run_at (A : List ℕ) (n m s) (h : A.length ≤ s) : (A ++ List.replicate n 0 ++ List.range' 1 m).toArray.getD s 0 = if A.length + n ≤ s ∧ s < A.length + n + m then s - (A.length + n) + 1 else 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_append, List.length_append, List.length_replicate, List.getElem?_replicate, List.getElem?_range', if_neg (not_lt.2 h)]
  split_ifs <;> first | omega | rfl | (rw [List.getElem?_range' (by omega)]; simp [add_comm]) | (rw [List.getElem?_eq_none (by simp; omega)]; rfl)
theorem form0 : prog.form.getD 0 [] = [] := by decide +kernel
theorem form_x {s} (h : 20 ≤ s) : PadCensus.fm prog 3 s = if 2048 ≤ s ∧ s < 2342 then [(hint (s - 2048), 0, 1)] else [] := by
  have f : ∀ j < 294, prog.form.getD (j + 1) [] = [(hint j, 0, 1)] := by decide +kernel
  have e : prog.sx.getD s 0 = if 2048 ≤ s ∧ s < 2342 then s - 2048 + 1 else 0 := run_at _ 2028 294 s h
  show prog.form.getD (prog.sx.getD s 0) [] = _
  rw [e]; split; exacts [f _ (by omega), form0]
theorem census : PadCensus.cenB prog 1 2 free role prodOf 12 6 2048 ((List.range 289).map pads.lw) = true := by
  have v : ((List.range 128).all fun i => decide ((prog.view.getD 0 #[]).getD i 0 = Q.of (2 ^ i))) = true := by decide +kernel
  have w : ∀ k < 294, PadCensus.fw 1 2 free (hint k) = true := by decide +kernel
  simp only [PadCensus.cenB, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨by rw [form0]; rfl, fun s _ => ?_⟩, fun x m => ?_⟩
  · by_cases a : s < 20; · exact (by decide +kernel : ∀ s < 20, PadCensus.slot prog 1 2 free role prodOf 6 2048 s = true) s a
    have z : ∀ k < 3, PadCensus.fm prog k s = [] := fun k h => by
      have : ([prog.sa, prog.sb, prog.sc, prog.sx].getD k #[]).size ≤ 20 := (by decide +kernel : ∀ k < 3, ([prog.sa, prog.sb, prog.sc, prog.sx].getD k #[]).size ≤ 20) k h
      rw [PadCensus.fm, show Array.getD _ s 0 = 0 from dif_neg (by omega), form0]
    have f := form_x (not_lt.1 a)
    simp only [PadCensus.slot, PadCensus.rd, show List.range 4 = [0, 1, 2, 3] from rfl, List.all_cons, List.all_nil, z 0 (by omega), z 1 (by omega), z 2 (by omega), f]
    have n : s ≠ 6 := by omega
    by_cases b : 2048 ≤ s ∧ s < 2342
    · simp only [if_pos b, List.find?, w (s - 2048) (by omega), v]; simp [n, b.1]
    · simp [if_neg b, n]
  · obtain ⟨s, i⟩ := x
    have l := List.mem_zipIdx_iff_getElem?.mp m
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at l
    obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := l
    have k := (by decide +kernel : ∀ i < 289, pad i < 294 ∧ prodOf (hint (pad i)) = none ∧ role (hint (pad i)) = i + 3) i l
    have f : PadCensus.fm prog 3 (2048 + pad i) = [(hint (pad i), 0, 1)] := by rw [form_x (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    show decide (2048 + pad i < _) = true ∧ (PadCensus.rd prog 1 2 free 3 (2048 + pad i)).any _ = true
    simp only [PadCensus.rd, f, List.find?, w _ k.1]; simp [k]; omega
/-- hides applies to the masked verifier of this format -/
theorem hides_met (TB) (un : List TowerField.K → ℕ → Q) (pub) : Hides (coin0 1024) dK0 un fl pub fmtM prog TB pads q0 lvlP[12] free 6 :=
  have e : iM fmtM pads = List.range 289 := by decide +kernel
  hides (nx := 2048) dK0 un pub (masked TB).1 (by show 4096 ≤ 1 + 4 * 1024; omega) codec (by decide) (by decide +kernel) (fun i => i.elim0) nofun (by decide +kernel) (e ▸ census)
theorem view_id (y) : SlotProgramsModel.ap prog.view 0 y = y := (Q.apl_congr y 128 fun i l => (by decide +kernel : ∀ i < 128, (prog.view.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) i l).trans (Q.apl_id y)
/-- the rows are a real constraint: an output word of call 0 is public word 1 -/
theorem tied {W pub} (h : prog.Sat (SlotProgramsModel.wd W pub)) : SlotProgramsModel.wd W pub 12 = pub 1 := by
  have e := h [7] (by decide +kernel)
  have f : prog.form.getD (prog.sa.getD 7 0) [] = [] ∧ prog.form.getD (prog.sc.getD 7 0) [] = [(12, 0, 1), (2 * 512 * 4096 + 53, 0, 1)] := by decide +kernel
  simp only [Prog.rowv, Prog.fv, f.1, f.2, SlotProgramsModel.tsum, view_id, zero_mul, one_mul, zero_add, add_zero] at e
  exact (CharTwo.add_eq_zero.1 e).trans (by simp [SlotProgramsModel.wd])
theorem wd_twice (W : Rows.Client) : let u := SlotProgramsModel.wd W fun _ => SlotProgramsModel.wd W 0 12; u (2 * 512 * 4096 + 53) = u 12 := by
  simp only [SlotProgramsModel.wd, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false]
theorem rows_at {t y} (e : t 0 [[0, 0], [1], [0, 0], [1], [1], [1], [1], [1]] = y) : ∃ pub W, prog.Rows t pub W := by
  obtain ⟨c, n, -⟩ := Rows.GateComplete.n4_full (fun _ => 0) ⟨0, 1, 2, 3⟩
  let W : Rows.Client := ⟨fun _ => c, fun n i => n = hint 297 && BitVec.getLsbD (w := 128) y i⟩
  let u := SlotProgramsModel.wd W fun _ => SlotProgramsModel.wd W 0 12
  have h : ∀ k < 302, u (hint k) = if k = 297 then y else 0 := fun k l => by
    have a : ¬ hint k % 4096 < 20 ∧ hint k % 4096 < 52 ∧ (hint k = hint 297 ↔ k = 297) := by unfold hint; omega
    simp only [u, W, SlotProgramsModel.wd, a, if_true, if_false]
    split
    · refine Eq.trans ?_ (q2_eta y); congr 1 <;> (ext i b; rw [decide_eq_true ‹k = 297›, ← BitVec.getLsbD_eq_getElem, Rows.mk_get]; exact ((BitVec.getLsbD_extractLsb' ..).trans (by first | rfl | (rw [Nat.zero_add]; rfl))).symm)
    · rw [decide_eq_false ‹¬ k = 297›]; exact (by decide +kernel : SlotProgramsModel.q2 (Rows.mk 64 fun _ => false) (Rows.mk 64 fun _ => false) = 0)
  have f : ∀ k < 302, SlotProgramsModel.tsum prog.view u (prog.form.getD (k + 1) []) = if k = 297 then y else 0 := fun k l => by
    rw [(by decide +kernel : ∀ k < 302, prog.form.getD (k + 1) [] = [(hint k, 0, 1)]) k l]; simp only [SlotProgramsModel.tsum, view_id, one_mul, add_zero, h k l]
  have g : ∀ j ≤ 297, SlotProgramsModel.tsum prog.view u (prog.form.getD j []) = 0 := fun j l => by
    cases j; exacts [by rw [form0]; rfl, by rw [f _ (by omega), if_neg (by omega)]]
  refine ⟨fun _ => SlotProgramsModel.wd W 0 12, W, fun _ d m => ?_, fun r m => ?_, fun x m => ?_⟩
  · obtain rfl : d = ⟨0, 1, 2, 3⟩ := List.mem_singleton.1 (Array.mem_toList_iff.2 (Array.mem_of_getElem? m)); exact n
  · obtain ⟨s, rfl⟩ : ∃ s, r = [s] := by
      obtain ⟨t, -, m⟩ := List.mem_flatMap.1 m; obtain ⟨i, l, rfl⟩ := List.mem_map.1 m
      cases t; exacts [⟨_, rfl⟩, by simp [show prog.cls = #[] from rfl] at l]
    have b : ∀ A : Array ℕ, (∀ x ∈ A.toList, x ≤ 297) → A.getD s 0 ≤ 297 := fun A z => by unfold Array.getD; split; exacts [z _ (Array.getElem_mem_toList _), by omega]
    show prog.fv u prog.sa s * prog.fv u prog.sb s + prog.fv u prog.sc s + 0 = 0
    rw [Prog.fv, g _ (b _ (by decide +kernel)), zero_mul, zero_add, add_zero, Prog.fv]
    by_cases k : s = 7
    · rw [k, show prog.form.getD (prog.sc.getD 7 0) [] = [(12, 0, 1), (2 * 512 * 4096 + 53, 0, 1)] by decide +kernel]
      simp only [SlotProgramsModel.tsum, view_id, one_mul, add_zero]; exact (congrArg _ (wd_twice W)).trans (CharTwo.add_self_eq_zero _)
    · refine g _ ?_
      by_cases j : s < 8; exacts [(by decide +kernel : ∀ s < 8, s ≠ 7 → prog.sc.getD s 0 ≤ 297) s j k, by rw [show prog.sc.getD s 0 = 0 from dif_neg (show ¬ s < prog.sc.size by rwa [show prog.sc.size = 8 by decide +kernel])]; omega]
  · obtain rfl := List.mem_singleton.1 m
    have a : prog.sx.getD 8 0 = 297 + 1 ∧ prog.sx.getD 16 0 = 298 + 1 ∧ prog.sx.getD 17 0 = 299 + 1 ∧ prog.sx.getD 18 0 = 300 + 1 ∧ prog.sx.getD 19 0 = 301 + 1 := by decide +kernel
    show prog.fv u prog.sx 8 = t 0 _
    change _ = t 0 (List.map (fun f : Option (List ℕ) => (f.map (List.map (prog.fv u prog.sx))).getD [1]) _)
    simp only [List.map, Option.map, Option.getD, Prog.fv, a, f 297 (by omega), f 298 (by omega), f 299 (by omega), f 300 (by omega), f 301 (by omega)]
    simp only [Nat.reduceEqDiff, if_true, if_false, e]
/-- the relation can be met: a true call, the value of the claim in its word, all other hint words 0 -/
theorem rows_met : ∃ pub W, prog.Rows tv pub W := rows_at rfl
/-- one glue row: word 168 times word 169 is word 170, in block 1 -/
def glue (k s I : ℕ) : TowerField.Lc := if k < 3 ∧ s = 32 ∧ I = 0 then [(256 + 168 + k, ⟨1, 0, 0⟩)] else []
/-- the leaf shape with 26 · 2^11 columns and public words from word 168 of block 0, with the least and with the built mask set -/
theorem shp_met : Shp (coin0 1024) (coin0 1024) 0 11 32 98 39 glue 168 26 11 192 2347 15 0 24 (mkMin 24 (np 0 11) 32 26 (8 * (39 * 2 ^ 0))) ∧
    Shp (coin0 1024) (coin0 1024) 0 11 32 98 39 glue 168 26 11 192 2347 15 0 24 (mkAll 32 (8 * (39 * 2 ^ 0))) :=
  have k := menu (0, 11, 98, 39, 26, 192, 2347, 15) (.head _)
  shp (nb := 11) (ZN := 32) (by dsimp only at k; exact k) le_rfl (by show 8 ≤ 1 + 4 * 1024 ∧ 192 < 1 + 4 * 1024; omega) (by omega) (by
    rintro c (⟨_, _, _, m⟩ | m); exacts [by unfold glue at m; split at m; exacts [by rw [List.mem_singleton.1 m]; dsimp only; omega, by cases m], by omega])
/-- at that shape: the side conditions of hiding, with the error bounds of both parts of the verifier -/
theorem hz_met {Msg S : Type} (dK : Msg → ℕ → Q) (dG dF) (dU : S → ℕ → F16) (d0 inst xq) :
    let N := nlQ (coin0 1024) 0 11 32 98 39 inst glue 168 xq 0; let P := shp_met.2.P dK dG dF dU d0
    P.OK (1 / 2 ^ (132 + 0)) ∧ N.kd = 16 * P.H ∧ N.OK (1 / 2 ^ (132 + 0)) ∧ N.HZ P.w P.t (mkAll 32 (8 * (39 * 2 ^ 0))) (J1 0 39) (range 24) :=
  ⟨shp_met.2.sp .., rfl, shp_met.2.nl inst, hz shp_met.2.z le_rfl shp_met.2.lo⟩
#print axioms plain_met
#print axioms masked_met
#print axioms tz_met
#print axioms hides_met
#print axioms tied
#print axioms rows_met
#print axioms shp_met
#print axioms hz_met
end TowerProofs.SmallFormat

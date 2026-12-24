import TowerProofs.Blake3GateCompleteness
import TowerProofs.ReferenceAssembled
import TowerProofs.RegistryFormats
import TowerProofs.SidesFormats
import TowerZeroKnowledge.BuiltNodeHiding
import TowerZeroKnowledge.HonestProverMeaning
/-! The hypotheses of safeMX, hides and live hold together, for a small program under the two levels of bot_V. -/
set_option maxRecDepth 100000
namespace TowerProofs.ReferenceVerifier.MaskedInstance
open SlotProgramsModel.Rgs (dK0)

/-- word j of the first hint block, for pads and their products -/
def word (j : ℕ) : ℕ := (512 + j) * 4096 + 20
/-- products of pads as (a, b, a·b): one in each layer, two in the claim, and the free product -/
def prods : List (ℕ × ℕ × ℕ) := [(44, 45, 47), (124, 125, 127), (200, 201, 203), (276, 277, 279), (291, 292, 296), (297, 293, 298), (299, 300, 301)]
/-- the forms: none, the first word of call 0, two public words, six hint words, and the pads -/
def term (i : ℕ) : List (ℕ × ℕ × Q) := if i = 0 then [] else [(if i = 1 then 0 else if i < 4 then 1024 * 4096 + 51 + i else if i < 10 then 16 + i else word (i - 10), 0, 1)]
def xslot (s : ℕ) : ℕ := if s < 6 then 4 + s else if s = 6 then 3 else if s < 2048 then 0 else s - 2038
/-- One tile of calls. The square of the first word of call 0 is public word 1, and table 0 on three pairs of hint words is public word 2.
The pads lie in the x-slots from 2048. -/
def prog : SlotProgramsModel.Prog where
  inb := 9
  ns := 2347
  cls := #[]
  view := #[⟨(List.range 128).map fun i => Q.of (2 ^ i)⟩]
  form := ⟨(List.range 312).map term⟩
  sa := ⟨1 :: prods.map (10 + ·.1)⟩
  sb := ⟨1 :: prods.map (10 + ·.2.1)⟩
  sc := ⟨2 :: prods.map (10 + ·.2.2)⟩
  sx := ⟨(List.range 2347).map xslot⟩
  ct := #[⟨0, 0, 0, 0⟩]
  clm := [(0, 6, [some [0, 1], none, some [2, 3], none, none, some [4, 5], none, none])]
def fmt : Fmt :=
  { gg := 0, X := 4, NE := 4, LN := 8, neu := 1, nU := 15, mf := 240, ns := 2, tab := 11, pl := true, lv := [⟨1, 256, 13, 24, 24, 13, 14⟩, ⟨4, 1024, 9, 20, 24, 13, 7⟩]
    CB := cbQ, v := 0, th := 0, C := 1, H := 2, nu := 3, sp := 12, pns := 2347, voff := 6, nm := 0, np := 2
    cls := (prog.cls.getD · 0), gb := fun j => if j = 0 ∨ j = 2 ∨ j = 5 then 1 else 0, ct := ctOf prog
    clm := [(0, [some 0, none, some 1, none, none, some 2, none, none])], fac := [(0, 0, 2), (2, 2, 2), (5, 4, 2)], al := [] }
/-- the word of pad i -/
def place (i : ℕ) : ℕ := i + [47, 126, 201, 276, 292].countP (· ≤ i)
def row (i _ : ℕ) : ℕ := 1 + (prods.map (·.1)).idxOf (place i)
def pads : Pads := ⟨(2048 + place ·), fun i j => 2048 + (prods.getD (row i j - 1) 0).2.2, fun _ => 5, 4, [(5, 0, 1)]⟩
def role (n : ℕ) : ℕ := let j := n / 4096 - 512; if 299 ≤ j then j - 298 else j + 3 - (prods.map (·.2.2)).countP (· < j)
def factors (n : ℕ) : Option (ℕ × ℕ) := (prods.find? fun t => word t.2.2 = n).map fun t => (word t.1, word t.2.1)

theorem sides_pass : (sides fmt prog).all id = true := by decide +kernel
theorem masks_pass : (MaskedSides.sides fmt prog 2048 pads.lw pads.lp pads.ui pads.rl row).all id = true := by decide +kernel
theorem get_map {α} (f : ℕ → α) (n i d) : (⟨(List.range n).map f⟩ : Array α).getD i d = if i < n then f i else d := by
  split <;> simp [*]
theorem census : PadCensus.cenB prog 1 2 (fun _ => true) role factors 12 7 2048 ((iM fmt pads).map pads.lw) = true := by
  have a : ∀ k s, PadCensus.fm prog k s = let i := if k = 3 then (if s < 2347 then xslot s else 0) else ([prog.sa, prog.sb, prog.sc].getD k #[]).getD s 0
      if i < 312 then term i else [] := fun k s => by
    refine (get_map ..).trans ?_
    obtain _ | _ | _ | _ | k := k
    iterate 3 rfl
    · exact congrArg (fun i => if i < 312 then term i else []) (get_map ..)
    · rfl
  have b : ∀ v, ((List.range 128).all fun i => decide ((prog.view.getD v #[]).getD i 0 = Q.of (2 ^ i))) = decide (v = 0)
    | 0 => by decide +kernel
    | n + 1 => by rw [show prog.view.getD (n + 1) #[] = #[] by simp [prog], decide_eq_false n.succ_ne_zero]; decide +kernel
  delta PadCensus.cenB PadCensus.slot PadCensus.rd
  simp only [a, b]
  decide +kernel

/-- true values for all tables -/
noncomputable def tables (t : ℕ) (y : ℕ → ℕ → Q) : Q := if t < 11 then SlotProgramsModel.tabN t y else SlotProgramsModel.tabP prog y (SlotProgramsModel.inner prog.view y)
abbrev q0 : Lv := ⟨1, 256, 13, 24, 24, 13, 14⟩
abbrev q1 : Lv := ⟨4, 1024, 9, 20, 24, 13, 7⟩
/-- The side conditions, for any tables. -/
theorem good (TB) : GoodM fmt prog TB pads q0 q1 [] lvlP[12] lvlP[13] [] ∧ GoodX fmt prog ∧ GoodH fmt prog 2048 q0 :=
  have g := goodV TB sides_pass rfl rfl rfl (bot_V fmt rfl rfl rfl) masks_pass; ⟨g.1, g.2.1, g.2.2.1⟩
/-- The side condition of runM, for any tables. -/
theorem goodR (TB) : GoodR fmt TB pads 2048 (pass1 fmt 2048) := (goodV TB sides_pass rfl rfl rfl (bot_V fmt rfl rfl rfl) masks_pass).2.2.2
/-- The hypotheses of safeMX, and its conclusion at 2^-132 a round. -/
theorem sound : ∃ TB, ∃ t : Tabs fmt prog TB fun t v => tables t (WeightExact.vx v),
    type_of% (safeMX (c := coin0 1024) dK0 (unK dK0) (good TB).1 (good TB).2.1 (by show 4096 ≤ 1 + 4 * 1024; omega) t) :=
  have ⟨TB, t⟩ := tabs_ex (f := fmt) (P := prog) tables (fun t => by unfold tables; split; exacts [ProgramTables.tabN_ml ‹_›, ProgramTables.tabP_ml _ _]) (fun _ l => funext fun _ => if_pos l) rfl
  ⟨TB, t, safeMX _ _ (good TB).1 (good TB).2.1 (by show 4096 ≤ 1 + 4 * 1024; omega) t⟩
/-- hides applies. -/
theorem hidden (TB ky) : Hides (coin0 1024) dK0 (unK dK0 ky) SlotProgramsModel.fl (fun y => WeightExact.pubV fmt (words dK0 fmt y)) fmt prog TB pads q0 lvlP[12] (fun _ => true) 7 :=
  hides _ _ _ (good TB).1 (by show 4096 ≤ 1 + 4 * 1024; omega)
    (fun w => by have := SlotProgramsModel.toQ_fl w []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [SlotProgramsModel.toQ])
    (by decide) (by decide +kernel) (by decide +kernel) (fun t m => leaf_of (row := row) (by revert t; decide +kernel)) (nx := 2048) (by decide +kernel) census

section
open SlotProgramsModel
theorem tsum_form (u : ℕ → Q) (i) : SlotProgramsModel.tsum prog.view u (prog.form.getD i []) = if 0 < i ∧ i < 312 then u ((term i).headD 0).1 else 0 := by
  have v : ∀ y, SlotProgramsModel.ap prog.view 0 y = y := fun y => (Q.apl_congr y 128 fun i l => by simp [prog, l]).trans (Q.apl_id y)
  rw [show prog.form.getD i [] = _ from get_map ..]
  by_cases a : i < 312 <;> by_cases b : i = 0 <;> simp [a, b, term, SlotProgramsModel.tsum, v, Nat.pos_iff_ne_zero]
/-- The relation has content: public word 1 is the square of the first word of call 0. -/
theorem square {tv pub W} (h : prog.Rows tv pub W) : wd W pub 0 * wd W pub 0 = pub 1 := by
  have := h.2.1 [0] (by decide +kernel)
  simp only [Prog.rowv, Prog.fv, tsum_form, add_zero] at this
  exact CharTwo.add_eq_zero.1 this
/-- It can hold. -/
theorem witness (tv) : ∃ pub W, prog.Rows tv pub W := by
  obtain ⟨w, a, b⟩ := Rows.GateComplete.n4_full (fun _ => 0) ⟨0, 0, 0, 0⟩
  let pub : ℕ → Q := fun k => if k = 2 then tv 0 [[0, 0], [1], [0, 0], [1], [1], [0, 0], [1], [1]] else 0
  have z : ∀ (s : Array ℕ) p, s.getD p 0 ≠ 3 → prog.fv (wd ⟨fun _ => w, fun _ _ => false⟩ pub) s p = 0 := fun s p n => by
    rw [Prog.fv, tsum_form]; generalize s.getD p 0 = i at n
    split; swap; rfl
    have q : SlotProgramsModel.q2 (Rows.mk 64 fun _ => false) (Rows.mk 64 fun _ => false) = 0 ∧ SlotProgramsModel.q2 0 0 = 0 := by decide +kernel
    rw [term, if_neg (by omega), List.headD_cons]; dsimp only
    split
    · exact (congrArg₂ SlotProgramsModel.q2 (b 0 (by omega)) (b 1 (by omega))).trans q.2
    split
    · obtain rfl : i = 2 := by omega
      rfl
    exact (if_neg (by unfold word; split <;> omega)).trans ((if_pos (by unfold word; split <;> omega)).trans q.1)
  have k : ∀ s ∈ [prog.sa, prog.sc], ∀ p, s.getD p 0 ≠ 3 := fun s m p => by
    have : ∀ s ∈ [prog.sa, prog.sc], 3 ∉ s.toList := by decide +kernel
    rw [Array.getD]; split; exacts [fun e => this s m (e ▸ Array.mem_toList_iff.2 (Array.getElem_mem _)), by decide]
  refine ⟨pub, ⟨fun _ => w, fun _ _ => false⟩, fun c d e => ?_, fun r m => ?_, List.forall_mem_singleton.2 ?_⟩
  · obtain rfl : d = ⟨0, 0, 0, 0⟩ := by simpa [prog] using Array.mem_of_getElem? e
    exact a
  · clear m
    induction r with
    | nil => rfl
    | cons p l i => rw [Prog.rowv, z _ p (k _ (.head _) p), z _ p (k _ (.tail _ (.head _)) p), zero_mul, add_zero, zero_add]; exact i
  · have x : ∀ p < 6, prog.sx.getD p 0 ≠ 3 := by decide +kernel
    have y := fun p l => z _ p (x p l)
    show prog.fv _ prog.sx 6 = tv 0 [[_, _], [1], [_, _], [1], [1], [_, _], [1], [1]]
    rw [y 0 (by omega), y 1 (by omega), y 2 (by omega), y 3 (by omega), y 4 (by omega), y 5 (by omega), Prog.fv, show prog.sx.getD 6 0 = 3 from get_map .., tsum_form]; rfl
/-- With the table 0 and public words 0, every form is 0. -/
theorem val_zero (TB : T2 Q) (k p) (l : p < 2 ^ 12) : ((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x 0) (kl fmt).nJ 0 0) k p = 0 := by
  have := KL.val_eq (W := 0) 0 (good TB).1.ok.2.1 (fun _ _ => .inl rfl) (al := 0) (by decide) k (brev_lt 12 p)
  rw [show IndexMaps.brev (kl fmt).n (IndexMaps.brev 12 p) = p from brev_brev l] at this
  refine this.trans ?_
  have r : ∀ o u, rd (kl fmt).nJ (0 : T2 Q) o u = 0 := fun o u => by cases o <;> simp [rd]
  have q : SlotProgramsModel.q2 (Rows.mk 64 fun _ => false) (Rows.mk 64 fun _ => false) = 0 := by decide +kernel
  have c : (kl fmt).cl 0 0 = ⟨fun _ _ _ _ => false, fun _ _ => false⟩ := by
    simp only [KL.cl, r]; congr 1; funext _ _ _ _; simp [calB, r]
  rw [Prog.fv, tsum_form, c]; generalize (KL.sel prog k).getD _ 0 = i
  split; swap; rfl
  rw [term, if_neg (by omega), List.headD_cons]; dsimp only
  split
  · exact q
  split
  · obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
    all_goals rfl
  exact (if_neg (by unfold word; split <;> omega)).trans ((if_pos (by unfold word; split <;> omega)).trans q)
theorem low_zero : ∀ l, ((kl fmt).sys prog).low (kl fmt).nJ 0 l = 0
  | 0 => rfl
  | l + 1 => by
    have r : ∀ o u, rd (kl fmt).nJ (0 : T2 Q) o u = 0 := fun o u => by cases o <;> simp [rd]
    have t : ∀ n, prog.ct.getD n ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := fun n => by cases n <;> simp [prog]
    have c : ∀ i d e y, ((kl fmt).sys prog).ct l i d e y = 0 := fun i d e y => by
      simp only [KL.sys, n4, t]; split <;> simp [Rows.plane, toK]
    funext i d e x; simp [Sys.low, Sys.form, Sys.wv, low_zero l, TowerProofs.ip, r, c]
/-- The table 0 is honest for the statement 0. -/
theorem honest (TB un) : let Z := mkV (coin0 1024) fmt prog TB pads
    let N := (coin0 1024).core fmt.X dK0 (shY ((kl fmt).sys prog)) (fmt.LN + 10) (lvM (coin0 1024) un fmt q0 lvlP[12]) ([] : List (LvX Q _ (List TowerField.K)))
    Z.g.Hon N (fun x => (kl fmt).x (WeightExact.pubV fmt (words dK0 fmt x))) Z.Rel (Z.Y N) [] 0 := by
  intro Z N
  have d : ∀ c < 32, Coin.cdQ 0 c = 0 := fun c l => by_contra fun n => by
    obtain ⟨j, -, e⟩ := moore tfQ_indep ⟨c, l, n⟩
    simp only [(Coin.cdQ_ok.1 _ _).pow] at e; exact e (Coin.cdQ_ok.2 0 (by simp)).symm
  have b : N.bits 0 = 0 := by funext J u; exact d (IndexMaps.uc u) (by have := brev_lt 3 (u / 256); have := brev_lt 2 (u / 8 % 4); unfold IndexMaps.uc; omega)
  have w : shW (fmt.LN + 10) (0 : T2 Q) = 0 := by funext J u; simp [shW, rd]
  have p : WeightExact.pubV fmt (words dK0 fmt []) = 0 := by
    have : ∀ i, (words dK0 fmt []).getD i 0 = 0 := fun i => by rcases i with _ | _ | i <;> rfl
    funext a k; simp only [WeightExact.pubV, this, ite_self]; rfl
  refine honM dK0 un (good TB).1 _ [] 0 (by simp) ?_
  change N.Y.Rows N.nJ (N.bits 0) 3 ∧ (shS _).Rows _ N.nJ (N.bits 0) ∧ ∀ j < 1, Clms.Holds _ _ ((shS _).val ((shS _).env _ N.nJ (N.bits 0) j) 3)
  rw [b, p]
  have v : ∀ k, ∀ q < 2 ^ 12, (shS ((kl fmt).slot prog)).val ((shS ((kl fmt).slot prog)).env ((kl fmt).x 0) N.nJ 0 0) k q = 0 := fun k q l =>
    (congrFun₂ (val_sh ..) k q).trans (by rw [show shW N.nJ 0 = 0 from w]; exact val_zero TB k q l)
  have y : ∀ l, N.Y.low N.nJ 0 l = 0 := fun l => (low_sh ..).trans (by rw [show shW N.nJ 0 = 0 from w]; exact low_zero l)
  refine ⟨⟨by simp [y, Sys.Nz], fun l _ => by simp [y, Sys.Nz, Sys.outs]⟩, fun j (l : j < 1) q _ => ?_, fun j l c (m : c < 1) => ?_⟩ <;> obtain rfl : j = 0 := by omega
  · exact Finset.sum_eq_zero fun s m => by rw [v 0 s (Finset.mem_range.1 m), v 2 s (Finset.mem_range.1 m)]; simp
  · obtain rfl : c = 0 := by omega
    generalize (shS _).val _ = V at v
    have r : ∀ o, rd1 12 (V 3) o = 0 := fun o => by cases o; rfl; simp only [rd1, rd]; split; exacts [v 3 _ ‹_›, rfl]
    refine (r _).trans (Finset.sum_eq_zero fun i _ => ?_).symm
    have : ∀ t, (WeightExact.clms fmt TB).vec 12 (V 3) 0 0 t = 0 := fun t => r _
    refine mul_eq_zero_of_right _ (?_ : Clms.tens _ (Clms.vec _ 12 (V 3) 0) 8 i = 0)
    simp only [Clms.tens, this, mul_zero, zero_mul]
/-- So the padded tables that hides compares exist. -/
theorem padded (TB ky) : let Z := mkV (coin0 1024) fmt prog TB pads
    let N := (coin0 1024).core fmt.X dK0 (shY ((kl fmt).sys prog)) (fmt.LN + 10) (lvM (coin0 1024) (unK dK0 ky) fmt q0 lvlP[12]) ([] : List (LvX Q _ (List TowerField.K)))
    ∃ W, Z.g.Bd N (fun x => (kl fmt).x (WeightExact.pubV fmt (words dK0 fmt x))) Z.Rel (Z.Y N) [] (fix Q 32) (IndexMaps.brev fmt.sp 7) W :=
  have ⟨W, h, _⟩ := (hidden TB ky).1 [] 0 (honest TB _) fun _ _ => rfl; ⟨W, h⟩
end
#print axioms goodR
#print axioms padded
#print axioms witness
#print axioms sound
#print axioms hidden
end TowerProofs.ReferenceVerifier.MaskedInstance

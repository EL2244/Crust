import LightWallet.SendList
/-! Instances at the page's parameters, rules with one clause removed, and labels. -/
namespace LightWalletModel
/-- E = 4096, lag = 511, depth 100, numbers below 2^16 -/
def pR : Par := ⟨4096, 511, 100, fun _ => 0, fun _ => none⟩
def PR : Prim := { P0 with M := 65536 }
theorem anc_congr {p C C' l} (h : ∀ j, j < l → blk C j = blk C' j) : ancAt p C l = ancAt p C' l := by
  simp only [ancAt, Anc.mk.injEq]
  refine ⟨List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)], List.map_congr_left fun e he => ?_⟩
  simp only [Tf, List.flatMap]; congr 1
  refine List.map_congr_left fun k hk => ?_
  have h1 := Nat.mul_le_of_le_div p.E (e+1) _ (List.mem_range.1 he)
  have h2 := List.mem_range.1 hk
  rw [Nat.succ_mul] at h1
  rw [h _ (by omega)]
/-- three mints, n empty blocks -/
def idle (n : Nat) : Chain := B0 :: List.replicate n nb
theorem idle_blk (n j : Nat) (B : Blk) : blk (idle n ++ [B]) j = if j = 0 then B0 else if j = n + 1 then B else nb := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [blk, idle, List.cons_append, List.getD_cons_succ, Nat.succ_ne_zero, if_false, Nat.add_right_cancel_iff]
    rcases Nat.lt_trichotomy j n with h | rfl | h
    · simp [List.getD, List.getElem?_append_left, h, Nat.ne_of_lt h]
    · simp [List.getD]
    · simp [List.getD, List.getElem?_eq_none, Nat.ne_of_gt h, show n + 1 ≤ j by omega, nb]
theorem idle_blk' (n j : Nat) : blk (idle n) j = if j = 0 then B0 else nb := by
  cases j with
  | zero => rfl
  | succ j => by_cases h : j < n <;> simp [blk, idle, List.getD, h, nb]
/-- the retry r3 in epoch e, on the anchor after n + 1 blocks -/
def late (n e : Nat) : Form := ⟨build PR y r3, 1, e, ancAt pR (idle n) (n + 1)⟩
def CL (n e : Nat) : Chain := idle n ++ [bk (late n e)]
theorem CL_mined {n e i f} : Mined (CL n e) i f ↔ i = n + 1 ∧ f = late n e := by
  unfold Mined CL; rw [idle_blk]
  by_cases a : i = 0
  · simp [a, B0]
  · by_cases b : i = n + 1 <;> simp [a, b, bk, nb]
theorem CL_anc (n e) : ancAt pR (idle n) (n + 1) = ancAt pR (CL n e) (n + 1) :=
  anc_congr fun j h => by unfold CL; rw [idle_blk, idle_blk', if_neg (Nat.ne_of_lt h)]
theorem CL_leaves (n e i) : (blk (CL n e) i).leaves =
    if i = 0 then B0.leaves else if i = n + 1 then (bk ⟨build PR y r3, 1, e, ⟨[], []⟩⟩).leaves else [] := by
  unfold CL; rw [idle_blk]; split
  · rfl
  · split <;> rfl
theorem CL_led (n : Nat) (h : 3 * 4096 ≤ n + 1 ∧ n + 1 < 5 * 4096) : Led PR pR y (· ∈ [re, r3]) (CL n 3) := by
  refine ⟨⟨fun i f m => ?_, fun i f m w hw => ?_, fun i f m => ?_, fun i f j g a b _ _ => ?_, fun i f j g a b => ?_,
    fun i f m => ?_, fun i => ?_, fun i j k k' psi v v' a b => ?_⟩, fun i f m _ _ _ => ?_, fun _ _ _ _ _ => Nat.zero_le _, nofun⟩
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 m; exact ⟨_, Nat.le_refl _, CL_anc n 3⟩
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 m
    refine ⟨B0.leaves, List.mem_map.2 ⟨0, by simp, rfl⟩, ?_⟩
    have : ∀ w ∈ (build PR y r3).ins, w ∈ B0.leaves := by decide +kernel
    exact this w hw
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 m; exact .inl (show (build PR y r3).ins ≠ [] by decide +kernel)
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 a; obtain ⟨rfl, rfl⟩ := CL_mined.1 b; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 a; obtain ⟨rfl, rfl⟩ := CL_mined.1 b
    have : ∀ x ∈ Form.made ⟨build PR y r3, 1, 3, ⟨[], []⟩⟩, ∀ z ∈ Form.made ⟨build PR y r3, 1, 3, ⟨[], []⟩⟩, x.1 = z.1 → x = z := by
      decide +kernel
    exact fun x hx z hz e => ⟨rfl, rfl, this x hx z hz e⟩
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 m; exact ⟨(by decide : 3 ≤ 9), h.1, h.2⟩
  · rw [CL_leaves]; split
    · decide +kernel
    · split
      · decide +kernel
      · exact .nil
  · have two : ∀ i ∈ [0, 1], ∀ j ∈ [0, 1],
        ∀ a ∈ (if i = 0 then B0.leaves else (bk ⟨build PR y r3, 1, 3, ⟨[], []⟩⟩).leaves).flatMap pv,
        ∀ b ∈ (if j = 0 then B0.leaves else (bk ⟨build PR y r3, 1, 3, ⟨[], []⟩⟩).leaves).flatMap pv, a.1 = b.1 → i = j ∧ a.2 = b.2 := by
      decide +kernel
    have cs : ∀ {i w}, w ∈ (blk (CL n 3) i).leaves → ∃ c ∈ [0, 1], i = c * (n + 1) ∧
        w ∈ (if c = 0 then B0.leaves else (bk ⟨build PR y r3, 1, 3, ⟨[], []⟩⟩).leaves) := fun {i w} hw => by
      rw [CL_leaves] at hw; split at hw
      · exact ⟨0, by simp, by omega, hw⟩
      · split at hw
        · exact ⟨1, by simp, by omega, hw⟩
        · cases hw
    obtain ⟨c, hc, rfl, a'⟩ := cs a
    obtain ⟨d, hd, rfl, b'⟩ := cs b
    have := two c hc d hd (psi, .n v) (List.mem_flatMap.2 ⟨CM k psi v, a', .head _⟩) (psi, .n v') (List.mem_flatMap.2 ⟨CM k' psi v', b', .head _⟩) rfl
    exact ⟨by rw [this.1], by simpa using this.2⟩
  · obtain ⟨rfl, rfl⟩ := CL_mined.1 m; exact ⟨r3, by simp, rfl⟩
theorem idle_Tf (n e) : Tf pR (idle n) e = [] := by
  simp only [Tf, List.flatMap_eq_nil_iff]
  intro i _ f hf; rw [idle_blk'] at hf; split at hf <;> cases hf
/-- the test of the retry: its own anchor, after 12,800 blocks, with the trees 0, 1 and 2 closed -/
def tL : Test := ⟨idle 12799, 12800, false, false⟩
theorem tL_env : Env pR tL (CL 12799 3) 12800 (late 12799 3) := ⟨fun _ => ⟨12800, Nat.le_refl _, CL_anc _ _⟩, nofun⟩
theorem tL_len : (tL.anc pR).hist.length = 3 := by simp [tL, Test.anc, ancAt, pR]
theorem tL_gap (w e) (h : e < 3) : w ∉ (tL.anc pR).hist.getD e [] := by
  show w ∉ (ancAt pR (idle 12799) 12800).hist.getD e []
  rw [hist_get (by have := tL_len; simp only [tL, Test.anc] at this; omega), idle_Tf]; exact List.not_mem_nil
theorem tL_ruleW : RuleW PR pR y tL (build PR y r3) (fun _ => False) True 0 (nt 1) :=
  .inr (.inr ⟨rfl, trivial, by rw [tL_len]; decide, 0, by
    show _ ∈ (ancAt pR (idle 12799) 12800).lv.getD 0 []
    have : (ancAt pR (idle 12799) 12800).lv.getD 0 [] = B0.leaves := by simp [ancAt, List.getD, idle_blk']
    rw [this]; decide +kernel, fun e _ he => tL_gap _ e (by omega)⟩)
/-- short chains at the same parameters -/
def LR (Pr : List Req) (C : Chain) : Prop := VB pR C ∧
  ∀ x ∈ occ C, (∀ g ∈ x.2.b.grps, g.avk ≠ y.avk) ∨ ∃ r ∈ Pr, build PR y r = x.2.b
instance : Decidable (LR b C) := by unfold LR; infer_instance
theorem LR.led {Pr C} (v : LR Pr C) : Led PR pR y (· ∈ Pr) C := by
  refine ⟨v.1.valid, fun i f hm g hg e => ?_, fun _ _ _ _ _ => Nat.zero_le _, nofun⟩
  rcases v.2 _ (occ_mem hm) with h | ⟨r, a, b⟩
  · exact absurd e (h g hg)
  · exact ⟨r, a, by rw [b]⟩
def C1' := [B0, bk f0, nb, bk f1]
theorem short_led : Led PR pR y (· ∈ [r0, r1]) C1 ∧ Led PR pR y (· ∈ [r0, r1]) C1' ∧ Led PR pR y (· ∈ [r0, vo, r3]) CVoid :=
  ⟨LR.led (by decide +kernel), LR.led (by decide +kernel), LR.led (by decide +kernel)⟩
theorem void_env : Mined CVoid 2 (fm r3 VVoid) ∧ Env pR tVoid CVoid 2 (fm r3 VVoid) :=
  ⟨by decide +kernel, fun _ => ⟨2, by decide +kernel⟩, nofun⟩
/-- the lost try re and the retry r3 are both mined, each on the anchor after the mints -/
def CRe := [B0, bk (fm re [B0]), bk (fm r3 [B0])]
theorem re_twice : Led PR pR y (· ∈ [re, r3]) CRe ∧ Mined CRe 1 (fm re [B0]) ∧ Mined CRe 2 (fm r3 [B0]) :=
  ⟨LR.led (by decide +kernel), by decide +kernel, by decide +kernel⟩
theorem list_twice : Led PR pR y (· ∈ [r0, vo, r3]) CList ∧ Mined CList 1 f0 ∧ Mined CList 2 (fm r3 [B0]) :=
  ⟨LR.led (by decide +kernel), by decide +kernel, by decide +kernel⟩
theorem tL_absent : tL.lent = false ∧ re.emax + 1 < (tL.anc pR).hist.length ∧ (y.avk, Act.spend (nt 1)) ∈ (build PR y re).acts ∧
    ∀ e, e ≤ re.emax + 1 → (nt 1).nf y.avk e ∉ (tL.anc pR).hist.getD e [] :=
  ⟨rfl, by rw [tL_len]; decide, by decide +kernel, fun e he => tL_gap _ e (by have : re.emax = 0 := rfl; omega)⟩
theorem re_unlinked (i) : ¬ Link pR tL CRe i := fun h =>
  dead_trigger (a := y.avk) (x := nt 1) (e0 := 0) (f' := fm re [B0]) re_twice.1.valid rfl h
    tL_absent.2.1 (fun e _ he => tL_absent.2.2.2 e he) tL_absent.2.2.1 (.inl (Nat.le_refl _)) re_twice.2.1
/-- barred_unmined by absence: its hypotheses, with those of the clause absent, and its conclusion;
    then a chain with the same ledger facts and no Link, which mines both plans -/
theorem real_absent :
    (Led PR pR y (· ∈ [re, r3]) (CL 12799 3) ∧ Mined (CL 12799 3) 12800 (late 12799 3) ∧ tL.bel = false ∧
      Link pR tL (CL 12799 3) 12800 ∧ Dead PR pR y tL (late 12799 3).b re ∧
      tL.lent = false ∧ re.emax + 1 < (tL.anc pR).hist.length ∧ (y.avk, Act.spend (nt 1)) ∈ (build PR y re).acts ∧
      ∀ e, e ≤ re.emax + 1 → (nt 1).nf y.avk e ∉ (tL.anc pR).hist.getD e []) ∧
    (∀ j f', Mined (CL 12799 3) j f' → f'.b ≠ build PR y re) ∧
    Led PR pR y (· ∈ [re, r3]) CRe ∧ (∀ i, ¬ Link pR tL CRe i) ∧ Paid PR y CRe re ∧ Paid PR y CRe r3 :=
  have D : Dead PR pR y tL (build PR y r3) re := .absent tL_absent.1 tL_absent.2.1 tL_absent.2.2.1 fun e _ he => tL_absent.2.2.2 e he
  have m : Mined (CL 12799 3) 12800 (late 12799 3) := CL_mined.2 ⟨rfl, rfl⟩
  ⟨⟨CL_led 12799 (by decide), m, rfl, tL_env.link, D, tL_absent⟩,
    fun _ _ hm => barred_unmined PR (CL_led 12799 (by decide)) m rfl tL_env.link D hm,
    re_twice.1, re_unlinked,
    ⟨_, _, re_twice.2.1, rfl⟩, _, _, re_twice.2.2, rfl⟩
/-- dead_trigger with e0 = 0, for the forms of re in epoch 0 on any anchor; then a valid chain with no Link that mines one -/
theorem real_trigger :
    (Valid pR (CL 12799 3) ∧ tL.lent = false ∧ Link pR tL (CL 12799 3) 12800 ∧
      (build PR y re).emax + 1 < (tL.anc pR).hist.length ∧ (y.avk, Act.spend (nt 1)) ∈ (build PR y re).acts ∧
      ∀ e, e ≤ (build PR y re).emax + 1 → (nt 1).nf y.avk e ∉ (tL.anc pR).hist.getD e []) ∧
    (∀ j A, ¬ Mined (CL 12799 3) j ⟨build PR y re, 1, 0, A⟩) ∧
    Valid pR CRe ∧ (∀ i, ¬ Link pR tL CRe i) ∧ ∃ A, Mined CRe 1 ⟨build PR y re, 1, 0, A⟩ :=
  ⟨⟨(CL_led 12799 (by decide)).valid, rfl, tL_env.link, tL_absent.2.1, tL_absent.2.2⟩,
    fun _ A => dead_trigger (a := y.avk) (x := nt 1) (e0 := 0) (f' := ⟨build PR y re, 1, 0, A⟩) (CL_led 12799 (by decide)).valid rfl tL_env.link
      tL_absent.2.1 (fun e _ he => tL_absent.2.2.2 e he) tL_absent.2.2.1 (.inl (Nat.le_refl _)),
    re_twice.1.valid, re_unlinked, _, re_twice.2.1⟩
/-- plan 0 is the lost try re, plan 1 the retry r3 -/
def plW (k : Nat) : Req := if k = 0 then re else r3
/-- once_doubted: its hypotheses, the retry doubted and paid, and its conclusion; then a chain with the same ledger facts that pays both -/
theorem real_wipe :
    (Led PR pR y (· ∈ [re, r3]) (CL 12799 3) ∧
      AfterWipe PR pR (CL 12799 3) (fun _ => y) plW (· < 2) 1 0 (· = 1) (Doubted (· = 1) fun _ _ => False) (fun _ _ => False)
        (fun _ _ => False) (fun _ a x => a = y ∧ x = nt 1)) ∧
    Doubted (· = 1) (fun _ _ => False) 1 ∧ Paid PR y (CL 12799 3) (plW 1) ∧
    (∀ S : List Nat, S.Pairwise (· > ·) → (∀ k ∈ S, k < 2 ∧ Paid PR y (CL 12799 3) (plW k)) → S.length ≤ 1) ∧
    Led PR pR y (· ∈ [re, r3]) CRe ∧ Paid PR y CRe (plW 0) ∧ Paid PR y CRe (plW 1) := by
  have H : AfterWipe PR pR (CL 12799 3) (fun _ => y) plW (· < 2) 1 0 (· = 1) (Doubted (· = 1) fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ a x => a = y ∧ x = nt 1) := by
    refine ⟨nofun, fun k i f _ _ hm _ => ?_, fun _ _ _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ _ _ _ _ _ => id,
      fun k k' _ _ _ _ => ?_, fun k k' _ _ _ _ => ⟨nt 1, ⟨rfl, rfl⟩, ?_⟩, fun k' _ _ => .inl ?_⟩
    · obtain ⟨rfl, rfl⟩ := CL_mined.1 hm
      exact ⟨tL, tL_env, by rintro _ _ ⟨rfl, rfl⟩; exact tL_ruleW⟩
    · obtain ⟨rfl, rfl⟩ : k = 1 ∧ k' = 0 := by omega
      exact show build PR y r3 ≠ build PR y re by decide +kernel
    · obtain rfl : k' = 0 := by omega
      exact show _ ∈ (build PR y re).ins by decide +kernel
    · obtain rfl : k' = 0 := by omega
      decide
  exact ⟨⟨CL_led 12799 (by decide), H⟩, .mark rfl, ⟨_, _, CL_mined.2 ⟨rfl, rfl⟩, rfl⟩,
    once_doubted PR (fun _ => CL_led 12799 (by decide)) H, re_twice.1, real_absent.2.2.2.2⟩
/-- a row that a holder of vr planted with its opening, then 100 empty blocks, then a repeat that reads number 0 from the row -/
def VDeep : Chain := [B0, bk (fp true)] ++ List.replicate 100 nb
def fDeep : Form := ⟨build PR y r2, 1, 0, ancAt pR VDeep 102⟩
def CDeep : Chain := VDeep ++ [bk fDeep]
def tDeep : Test := ⟨VDeep, 102, false, true⟩
theorem deep_led : Led PR pR y (· ∈ [r2]) CDeep := LR.led (by decide +kernel)
theorem deep_env : tDeep.bel = true ∧ Mined CDeep 102 fDeep ∧ Link pR tDeep CDeep 102 ∧ Depth pR tDeep CDeep 102 := by
  refine ⟨rfl, by decide +kernel, fun _ => ⟨102, by decide +kernel⟩, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 := by simp [pR, tDeep, VDeep] at hj; omega
  rcases this with rfl | rfl <;> exact ⟨by decide, rfl⟩
/-- find_pay under (V) at depth 100: its hypotheses and its conclusion -/
theorem real_deep :
    (Led PR pR y (· ∈ [r2]) CDeep ∧ Mined CDeep 102 fDeep ∧ fDeep.b = build PR y r2 ∧ pa y.avk (nt 2) 1 22 ∈ r2.acts ∧
      s0 = addr PR q 0 ∧ 1 < PR.M ∧ Link pR tDeep CDeep 102 ∧ tDeep.bel = true ∧ Depth pR tDeep CDeep 102 ∧ Have PR pR y tDeep r2 false s0 1 0) ∧
    Rec PR q CDeep 102 (payNote PR y q 0 1 1 (pad ((nt 2).cm y.avk) (.n 22)) 10 (.n 7)) :=
  have hf : Fits PR y s0 1 0 (fp true) ((nt 3).cm (.n 9)) (.n 5) 10 (.n 7) := by unfold Fits; decide +kernel
  have H : Have PR pR y tDeep r2 false s0 1 0 :=
    .inr ⟨.row 1 (fp true), ⟨.inl ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, .inr (.inr rfl)⟩,
      ⟨_, _, _, _, hf⟩, fun _ => ⟨by decide +kernel, _, _, _, _, hf⟩⟩
  ⟨⟨deep_led, deep_env.2.1, rfl, .tail _ (.head _), rfl, by decide, deep_env.2.2.1, rfl, deep_env.2.2.2, H⟩,
    find_pay PR (t := tDeep) (r := r2) (b := false) deep_led.valid deep_led.auth (f := fDeep) deep_env.2.1 rfl
      (.tail _ (.head _)) rfl (by decide) (by decide) deep_env.2.2.1 (fun _ => deep_env.2.2.2) H⟩
/-- find_late: number 1 is mined with no opening and is not found; a number 0 of value 0, mined above it, opens the channel -/
def rLate : Req := ⟨[], ⟨[.spend (nt 1) (.n 20), .pay s0 1 0 ((nt 1).cm y.avk) (.n 20) 0 .nil], .n 20⟩, 100, 9, [], .nil⟩
theorem real_late : let C := [B0, bk (fm r2 [B0])]; let C' := C ++ [bk (fm rLate C)]
    let x := payNote PR y q 0 1 1 (pad ((nt 2).cm y.avk) (.n 22)) 10 (.n 7)
    (Led PR pR y (· ∈ [r2, rLate]) C' ∧ Mined C' 1 (fm r2 [B0]) ∧ (fm r2 [B0]).b = build PR y r2 ∧ pa y.avk (nt 2) 1 22 ∈ r2.acts ∧
      s0 = addr PR q 0 ∧ 1 < PR.M ∧ Mined C' 2 (fm rLate C) ∧ (fm rLate C).b = build PR y rLate ∧
      RA.pay s0 1 0 ((nt 1).cm y.avk) (.n 20) 0 .nil ∈ rLate.acts) ∧ ¬ Rec PR q C 1 x ∧ Rec PR q C' 1 x := by
  intro C C' x
  exact ⟨⟨LR.led (by decide +kernel), by decide +kernel, rfl, .tail _ (.head _), rfl, by decide, by decide +kernel, rfl, .tail _ (.head _)⟩,
    by decide +kernel, find_late PR (r := r2) (r0 := rLate) (f := fm r2 [B0]) (f0 := fm rLate C) (j0 := 2) (by decide +kernel) rfl (.tail _ (.head _)) rfl
      (by decide) (by decide) (by decide +kernel) rfl (.tail _ (.head _))⟩
/-- the test of a loan on the change of r0 -/
def tLoan : Test := ⟨[B0, bk f0], 2, true, false⟩
/-- find_pay for a loan: its hypotheses and its conclusion -/
theorem real_find :
    (Led PR pR y (· ∈ [r0, r1]) C1 ∧ Mined C1 2 f1 ∧ f1.b = build PR y r1 ∧ pa y.avk (chgNote y f0) 1 21 ∈ r1.acts ∧
      s0 = addr PR q 0 ∧ 1 < PR.M ∧ Env pR tLoan C1 2 f1 ∧ Have PR pR y tLoan r1 false s0 1 0) ∧
    Rec PR q C1 2 (payNote PR y q 0 1 1 (pad ((chgNote y f0).cm y.avk) (.n 21)) 10 (.n 7)) :=
  have H : Have PR pR y tLoan r1 false s0 1 0 :=
    .inr ⟨.filed r0 1, ⟨trivial, by decide +kernel, .inl (.base (by decide +kernel))⟩, _, _, _, _, .tail _ (.head _)⟩
  have m : Mined C1 2 f1 := by decide +kernel
  ⟨⟨short_led.1, m, rfl, .tail _ (.head _), rfl, by decide, ⟨nofun, nofun⟩, H⟩,
    find_pay PR (t := tLoan) (r := r1) (b := false) short_led.1.valid short_led.1.auth (f := f1) m rfl
      (.tail _ (.head _)) rfl (by decide) (by decide) nofun nofun H⟩
theorem void_rival : Safe PR pR y tVoid (build PR y r3) true (.filed vo 1) ∧ (build PR y vo).D ≠ (build PR y r0).D ∧
    (nt 1).cm y.avk ∈ (build PR y r0).ins ∧ (nt 1).cm y.avk ∈ (build PR y vo).ins :=
  ⟨⟨trivial, by decide +kernel, .inr (.inr rfl)⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem void_dead : Dead PR pR y tVoid (build PR y r3) r0 :=
  .rival void_rival.1 void_rival.2.1 void_rival.2.2.1 void_rival.2.2.2
theorem list_unlinked (i) : ¬ Link pR tVoid CList i := fun h => by
  obtain ⟨l, _, e⟩ := h rfl
  have : 2 = l := by simpa [Test.anc, tVoid, ancAt] using congrArg (·.lv.length) e
  subst this
  exact barred_unmined PR list_twice.1 list_twice.2.2 rfl (fun _ => ⟨2, Nat.le_refl _, e⟩) void_dead list_twice.2.1 rfl
/-- barred_unmined by a safe rival: its hypotheses, with those of the clause rival, and its conclusion;
    then a chain with the same ledger facts and no Link, which mines both plans -/
theorem real_rival :
    (Led PR pR y (· ∈ [r0, vo, r3]) CVoid ∧ Mined CVoid 2 (fm r3 VVoid) ∧ tVoid.bel = false ∧ Link pR tVoid CVoid 2 ∧
      Dead PR pR y tVoid (fm r3 VVoid).b r0 ∧
      Safe PR pR y tVoid (fm r3 VVoid).b true (.filed vo 1) ∧ (build PR y vo).D ≠ (build PR y r0).D ∧
      (nt 1).cm y.avk ∈ (build PR y r0).ins ∧ (nt 1).cm y.avk ∈ (build PR y vo).ins) ∧
    (∀ j f', Mined CVoid j f' → f'.b ≠ build PR y r0) ∧
    Led PR pR y (· ∈ [r0, vo, r3]) CList ∧ (∀ i, ¬ Link pR tVoid CList i) ∧ Paid PR y CList r0 ∧ Paid PR y CList r3 :=
  ⟨⟨short_led.2.2, void_env.1, rfl, void_env.2.link, void_dead, void_rival⟩,
    fun _ _ hm => barred_unmined PR short_led.2.2 void_env.1 rfl void_env.2.link void_dead hm,
    list_twice.1, list_unlinked,
    ⟨_, _, list_twice.2.1, rfl⟩, _, _, list_twice.2.2, rfl⟩
def sO : LS := retry fullList
/-- once_all: its hypotheses, r0 listed at the retry and the retry paid, and its conclusion;
    then a chain with the same ledger facts that pays both -/
theorem real_once :
    (Led PR pR y (· ∈ [r0, vo, r3]) CVoid ∧ LRun fullList (· = 0) sO ∧
      (∀ k, decide (k < 2) = true → k < sO.n ∧ (sO.sc k).pay = true) ∧
      (∀ k i f k', Mined CVoid i f → f.b = build PR y (plO k) → (sO.sc k).l k' = true → (k == 1 && k' == 0) = true →
        ∃ t, Env pR t CVoid i f ∧ Dead PR pR y t f.b (plO k')) ∧
      ∀ k, decide (k < 2) = true → (sO.sc k).ans = true → Paid PR y CVoid (plO k) →
        ((List.range k).filter fun k' => decide (k' < 2) && (sO.sc k).l k' && !(k == 1 && k' == 0)).length < 1) ∧
    (sO.sc 1).l 0 = true ∧ (sO.sc 1).ans = true ∧ Paid PR y CVoid (plO 1) ∧
    (∀ S : List Nat, S.Pairwise (· > ·) → (∀ k ∈ S, decide (k < 2) = true ∧ Paid PR y CVoid (plO k)) → S.length ≤ 1) ∧
    Led PR pR y (· ∈ [r0, vo, r3]) CList ∧ Paid PR y CList (plO 0) ∧ Paid PR y CList (plO 1) := by
  have r : Ends fullList [nw 0, .answer 0, .file 0, .view fun _ => .stopped, .shrink 0, nw 1, .answer 1, .file 1] [0] := by play
  have two : ∀ k, decide (k < 2) = true → k = 0 ∨ k = 1 := fun k h => by simp at h; omega
  have a : ∀ k, decide (k < 2) = true → k < sO.n ∧ (sO.sc k).pay = true := fun k h => by
    rcases two k h with rfl | rfl <;> decide
  have b : ∀ k i f k', Mined CVoid i f → f.b = build PR y (plO k) → (sO.sc k).l k' = true → (k == 1 && k' == 0) = true →
      ∃ t, Env pR t CVoid i f ∧ Dead PR pR y t f.b (plO k') := fun k i f k' hm hb _ hn => by
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ k' = 0 := by simpa using hn
    obtain ⟨rfl, rfl⟩ := one_effect short_led.2.2.valid hm void_env.1 (by rw [hb]; rfl)
    exact ⟨tVoid, void_env.2, void_dead⟩
  have c : ∀ k, decide (k < 2) = true → (sO.sc k).ans = true → Paid PR y CVoid (plO k) →
      ((List.range k).filter fun k' => decide (k' < 2) && (sO.sc k).l k' && !(k == 1 && k' == 0)).length < 1 := fun k h _ _ => by
    rcases two k h with rfl | rfl <;> decide
  exact ⟨⟨short_led.2.2, r.1, a, b, c⟩, by decide, by decide, ⟨2, _, void_env.1, rfl⟩,
    once_all PR (fun _ => short_led.2.2) plO r.1 (· < 2) (fun k k' => k == 1 && k' == 0) 1 a b c,
    list_twice.1, real_rival.2.2.2.2⟩

/-! Each test below is a clause of Dead or Safe with one condition removed; the soundness statement is false for it. -/
def Unsound (D : Par → Test → Req → Prop) : Prop := ∃ p Pr C i t f r j f',
  Led P0 p y Pr C ∧ Mined C i f ∧ Env p t C i f ∧ D p t r ∧ Mined C j f' ∧ f'.b = build P0 y r
/-- position test without the second path -/
theorem mut_place : Unsound fun p t r => t.lent = false ∧ ∃ x e, (y.avk, Act.spend x) ∈ (build P0 y r).acts ∧ (t.anc p).has (x.nf y.avk e) :=
  ⟨p0, _, _, 2, ⟨[B0, bk f0], 2, false, false⟩, fm r3 [B0, bk f0], r0, 1, f0, no_place.1.led, by decide +kernel,
    ⟨fun _ => ⟨2, by decide +kernel⟩, nofun⟩, ⟨rfl, nt 1, 0, by decide +kernel, no_place.2⟩, by decide +kernel, rfl⟩
/-- gaps up to emax and not emax + 1 -/
theorem mut_absent : Unsound fun p t r => t.lent = false ∧ r.emax < (t.anc p).hist.length ∧ ∃ x, (y.avk, Act.spend x) ∈ (build P0 y r).acts ∧
    ∀ e, p.lo r ≤ e → e ≤ r.emax → x.nf y.avk e ∉ (t.anc p).hist.getD e [] :=
  ⟨p0, _, _, 4, ⟨[B0, nb, nb, bk (fm re [B0])], 4, false, false⟩, fm r3 [B0, nb, nb, bk (fm re [B0])] 1, re, 3, fm re [B0],
    short_files.1.led, by decide +kernel, ⟨fun _ => ⟨4, by decide +kernel⟩, nofun⟩,
    ⟨rfl, by decide +kernel, nt 1, by decide +kernel, fun e _ he => by
      obtain rfl : e = 0 := Nat.le_zero.1 he
      decide +kernel⟩, by decide +kernel, rfl⟩
/-- anchors off each other without a nonzero root of each at or above the height -/
theorem mut_off : Unsound fun p t r => ∃ As, p.ancs r = some As ∧ t.lent = false ∧ ∀ A ∈ As, ∃ b, A.lv.getD b [] ≠ (t.anc p).lv.getD b [] := by
  refine ⟨p1, (· ∈ [r0, r3]), [B0, B1, bk (fm r0 [B0, B1]), bk (fm r3 [B0])], 3, ⟨[B0], 1, false, false⟩, fm r3 [B0], r0, 2, fm r0 [B0, B1],
    ⟨VB.valid (by decide +kernel), no_length.1.led.auth, fun _ _ _ _ _ => Nat.zero_le _, fun r As j f h _ _ => ?_⟩, by decide +kernel,
    ⟨fun _ => ⟨1, by decide +kernel⟩, nofun⟩, ⟨[ancAt p0 [B0, B1] 2], by decide +kernel, rfl, fun A h => ?_⟩, by decide +kernel, rfl⟩
  · simp only [p1] at h; split at h
    · cases h; exact ⟨_, .head _, 2, by decide +kernel⟩
    · cases h
  · cases List.mem_singleton.1 h; exact ⟨1, no_length.2⟩
/-- a safe rival at a loan, by a path under the anchor alone (no descent) -/
theorem mut_loan : Unsound fun p t r => ∃ r' φ w, (t.anc p).has ((build P0 y r').feeCm φ) ∧ (build P0 y r').D ≠ (build P0 y r).D ∧
    w ∈ (build P0 y r).ins ∧ w ∈ (build P0 y r').ins :=
  ⟨p0, _, _, 2, ⟨VVoid, 2, true, false⟩, fm r3 [B0], r0, 1, f0, twice.1.led, twice.2.2.1, ⟨nofun, nofun⟩,
    ⟨vo, 1, (nt 1).cm y.avk, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, twice.2.1, rfl⟩
/-- a rival with the plan's own D -/
theorem mut_other : Unsound fun p t r => ∃ ev w, Safe P0 p y t (build P0 y r3) true ev ∧ w ∈ (build P0 y r).ins ∧ w ∈ (ev.b P0 y).ins :=
  ⟨p0, _, _, 2, ⟨[B0, bk f0], 2, false, false⟩, fm r3 [B0, bk f0], r0, 1, f0, no_place.1.led, by decide +kernel,
    ⟨fun _ => ⟨2, by decide +kernel⟩, nofun⟩, ⟨.filed r0 1, _, no_other.1, no_other.2, no_other.2⟩, by decide +kernel, rfl⟩

/-! Labels, sessions and doubt. -/
def ra := pay (nt 2) 0 25 9 5
def plA (k : Nat) : Req := if k = 0 then r0 else if k = 1 then ra else vo
def CA := [B0, bk f0, bk (fm ra [B0])]
theorem num_plA {k i m} (hn : Num (plA k) s0 i m) : m = 0 ∧ k < 2 ∧ i = 1 + 4 * k := by
  obtain ⟨g, bl, v, txt, hn⟩ := hn
  unfold plA at hn; split at hn
  · simp [r0, pay, pa, Req.acts] at hn; omega
  · split at hn
    · simp [ra, pay, pa, Req.acts] at hn; omega
    · simp [vo, void, Req.acts] at hn
/-- a sender that opens a second channel on a label that it has shown obeys RuleP -/
theorem label_reuse_passes : LB [r0, ra] CA ∧ RuleP P0 p0 y plA s0 2 CA ∧
    f0.b.ops.map (·.u) = (fm ra [B0]).b.ops.map (·.u) ∧ f0.b.ops ≠ [] ∧ chan P0 y s0 1 ≠ chan P0 y s0 5 := by
  refine ⟨by decide +kernel, ⟨fun k j f i m _ _ hn => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨rfl, _, _⟩ := num_plA hn
  exact ⟨.zero, fun _ _ _ _ _ => by omega, fun k' m' _ h _ => by have := num_plA h; omega⟩
/-- but its chain is not Good for a reader that sees each label once, whatever sg -/
theorem label_reuse_fails (sg) : ¬ Good rootL (enL sg 2) killN (HitL P0 y plA s0 CA) := fun G => by
  have := G.uniq (1, none) 1 2
    (by simp only [HitL, if_true]; exact ⟨1, rfl, 0, f0, by decide +kernel, rfl, _, _, _, _, .tail _ (.head _)⟩)
    (by simp only [HitL, if_true]; exact ⟨5, rfl, 1, fm ra [B0], by decide +kernel, rfl, _, _, _, _, .tail _ (.head _)⟩)
  omega
/-- the rule Wipe holds for every note under the anchor after 12,800 blocks: note 2 is swept, and note 1 is absent from the trees -/
theorem real_gaps (x : Note) (b) (hx : x.cm y.avk ∈ (tL.anc pR).lv.getD b []) :
    RuleW PR pR y tL (late 12799 3).b (fun _ => False) True 0 x := by
  have e : (tL.anc pR).lv.getD b [] = (blk (idle 12799) b).leaves := (lv_get hx).1
  rw [e, idle_blk'] at hx
  split at hx
  · have c : x.cm y.avk = (nt 1).cm y.avk ∨ x.cm y.avk = (nt 2).cm y.avk ∨ x.cm y.avk = (nt 3).cm (.n 9) := by
      simpa [B0, Blk.leaves, mint, Note.cm, nt] using hx
    rcases c with c | c | c
    · obtain ⟨_, rfl⟩ := cm_inj c
      exact tL_ruleW
    · obtain ⟨_, rfl⟩ := cm_inj c; exact .inl (show _ ∈ (build PR y r3).ins by decide +kernel)
    · exact absurd (cm_inj c).1 (by decide)
  · cases hx
/-- sweep_doubted: its hypotheses and its conclusion; note 2 is swept, note 1 was spent by a listed bundle, and both bundles are mined -/
theorem real_sweep :
    (Led PR pR y (· ∈ [r0, vo, r3]) CVoid ∧ Mined CVoid 2 (fm r3 VVoid) ∧ Env pR tVoid CVoid 2 (fm r3 VVoid) ∧ tVoid.lent = false ∧
      1 ≤ (tVoid.anc pR).lv.length ∧ ∀ x : Note, x = nt 1 ∨ x = nt 2 →
        RuleW PR pR y tVoid (fm r3 VVoid).b (· = (build PR y vo).D) False 0 x) ∧
    (∀ j f' (x : Note), Mined CVoid j f' → x.cm y.avk ∈ f'.b.ins → Leaf CVoid 1 (x.cm y.avk) →
      (∃ b, b < 1 ∧ x.cm y.avk ∈ (tVoid.anc pR).lv.getD b []) ∧ (x = nt 1 ∨ x = nt 2 → f' = fm r3 VVoid ∨ f'.b.D = (build PR y vo).D)) ∧
    Mined CVoid 1 fvo ∧ (nt 1).cm y.avk ∈ fvo.b.ins ∧ Leaf CVoid 1 ((nt 1).cm y.avk) := by
  have W : ∀ x : Note, x = nt 1 ∨ x = nt 2 → RuleW PR pR y tVoid (fm r3 VVoid).b (· = (build PR y vo).D) False 0 x := by
    rintro x (rfl | rfl)
    · exact .inr (.inl ⟨.filed vo 1, void_rival.1, rfl, void_rival.2.2.2⟩)
    · exact .inl (by decide +kernel)
  have T : 1 ≤ (tVoid.anc pR).lv.length := by decide +kernel
  exact ⟨⟨short_led.2.2, void_env.1, void_env.2, rfl, T, W⟩,
    fun j f' x hm hw h0 => sweep_doubted PR (listed := (· = (build PR y vo).D)) (nofar := False) (X := 0) (T := 1)
      short_led.2.2.valid short_led.2.2.auth void_env.1 void_env.2 rfl T W hm hw nofun (.inr h0),
    by decide +kernel, by decide +kernel, 0, by decide, by decide +kernel⟩
/-- a stranger (account 9) pays 40,000 to y's address 0, with no memo -/
def xP : Note := ⟨y.sec (aidx 0), .n 77, pad ((nt 3).cm (.n 9)) (.n 5), 40000⟩
def fP : Form :=
  ⟨⟨[], ⟨.n 9, [.spend (nt 3), .out (kk xP.rcm (addr PR y 0).pk) ((nt 3).cm (.n 9)) (.n 5) 40000], .n 1⟩, .n 6, 1, 9, [], [], []⟩,
    1, 0, ancAt pR [B0] 1⟩
def VP : Chain := [B0, bk fP]
/-- the wiped host sweeps both notes that it read -/
def rP : Req :=
  ⟨[], ⟨[.spend (nt 1) (.n 40), .spend (nt 2) (.n 41), .pay s0 1 0 ((nt 2).cm y.avk) (.n 42) 10 (.n 7)], .n 43⟩, 190, 9, [], .nil⟩
def gP : Form := ⟨build PR y rP, 1, 0, ancAt pR VP 2⟩
def CP : Chain := VP ++ [bk gP]
def tP : Test := ⟨VP, 2, false, false⟩
/-- before the epoch trees exist, Wipe can be asked only of the notes that were read: it holds for both notes that the host
    sweeps, and fails, whatever is listed, for a large note under the same anchor that the rows of its block do not credit -/
theorem real_unread : Led PR pR y (· ∈ [rP]) CP ∧ Mined CP 2 gP ∧ Env pR tP CP 2 gP ∧ xP.cm y.avk ∈ (tP.anc pR).lv.getD 1 [] ∧
    xP.v = 40000 ∧ (∀ x, ¬ Rec PR y CP 1 x) ∧ ∀ l n X, RuleW PR pR y tP gP.b l n X (nt 1) ∧ RuleW PR pR y tP gP.b l n X (nt 2) ∧ ¬ RuleW PR pR y tP gP.b l n X xP := by
  have lr : LR [rP] CP := by decide +kernel
  have m : Mined CP 2 gP := by decide +kernel
  have E : Env pR tP CP 2 gP := ⟨fun _ => ⟨2, Nat.le_refl _, by decide +kernel⟩, nofun⟩
  have un : ∀ z ∈ occ CP, xP.cm y.avk ∉ z.2.b.ins := by decide +kernel
  have nr : ∀ x, ¬ Rec PR y CP 1 x := fun x ⟨f, hf, hx⟩ => by
    obtain rfl : f = fP := List.mem_singleton.1 hf
    simp [creds, fits, Form.row, fP] at hx
  refine ⟨lr.led, m, E, by decide +kernel, rfl, nr, fun l n X => ⟨.inl (by decide +kernel), .inl (by decide +kernel), ?_⟩⟩
  rintro (h | ⟨ev, hs, _, h⟩ | ⟨_, _, hx, _⟩)
  · exact un _ (occ_mem m) h
  · obtain ⟨j2, f2, _, hm2, hr⟩ := safe_mined PR lr.led.valid lr.led.auth m E.link E.depth hs
    exact un _ (occ_mem hm2) (hr.1.ins ▸ h)
  · simp [tP, Test.anc, ancAt, pR] at hx
/-- the reader has a step in which a seen fit falls, the name is mined again higher, and its height is lowered -/
theorem play_fork : ∃ s s' : St Nat, Step (· = 0) (fun a b => b ≤ a + 2) (fun t n => n + 8 ≤ t) s s' ∧
    s.seen 1 3 ∧ ¬ s'.M 1 3 ∧ s'.M 1 5 ∧ s'.need 1 ∧ s'.up 1 = 2 := by
  refine ⟨⟨fun n j => n = 0 ∧ j = 1 ∨ n = 1 ∧ j = 3, fun n j => n = 0 ∧ j = 1 ∨ n = 1 ∧ j = 3, fun _ => True, fun _ => False, fun _ => 9⟩, _,
    .move (k := 2) (M' := fun n j => n = 0 ∧ j = 1 ∨ n = 1 ∧ j = 5) (intro' := fun _ => True) (gone' := fun _ => False)
      (by simp) (by simp) (by simp) ⟨?_, by omega, by omega⟩ (by omega) (by simp), by simp, by simp, by simp, by simp [St.need], by simp⟩
  rintro n j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .root rfl
  · exact .via (a := 0) (j' := 1) (by simp) (by decide) (.root rfl) (by decide)
/-- two entries under one pad have one point; on a valid chain the point is the nonce of one note (Valid.psi) -/
theorem mask_point {k k' pt pt' t t' v v' x x' a m m'} (e : (ent P0 k pt t v x).fld = .c a m) (e' : (ent P0 k' pt' t' v' x').fld = .c a m') :
    k = k' ∧ pt = pt' ∧ t = t' := by
  simp only [ent, P0, W.c.injEq] at e e'
  simpa using e.1.trans e'.1.symm
theorem rule_pl (C) : RuleP PR pR y pl s0 2 C := ⟨fun k j f i m hm hb hn => by
  obtain ⟨rfl, rfl, hk⟩ := num_pl hn
  refine ⟨?_, fun k' m' _ h _ => by omega, fun k' m' _ h _ => by have := num_pl h; omega⟩
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl
  · exact .zero
  · refine .safe (k' := 0) (m' := 0) ⟨⟨[B0, bk f0], 2, true, false⟩, 1, ⟨nofun, nofun⟩, ?_⟩
      ⟨_, _, _, _, .tail _ (.head _)⟩ (by decide)
    rw [hb]; exact ⟨trivial, by decide +kernel, .inl (.base (by decide +kernel))⟩⟩
theorem one_pl (k i m) (h : Num (pl k) s0 i m) : i = i % 4 + 4 * 0 := by have := num_pl h; omega
theorem hits_pl {C b} (L : LR [r0, r1] C) (m0 : Mined C 1 f0) (m1 : Mined C b f1) (n j) (h : HitL PR y pl s0 C n j) :
    (n, j) ∈ [((1, none), 1), ((1, some 0), 1), ((1, some 1), b)] := by
  have G := ruleP_good_label PR (sg := fun _ => 0) L.led (rule_pl C) one_pl
  have a0 : ∀ o : Option Nat, o.getD 0 = 0 → Hit PR y pl s0 C (1, o) 1 := fun o e =>
    ⟨0, f0, m0, rfl, by simp only [e]; exact ⟨_, _, _, _, .tail _ (.head _)⟩⟩
  have a1 : Hit PR y pl s0 C (1, some 1) b := ⟨1, f1, m1, rfl, _, _, _, _, .tail _ (.head _)⟩
  obtain ⟨i, _ | m⟩ := n
  · have h' := h
    simp only [HitL, if_true] at h'
    obtain ⟨i', rfl, _, _, _, _, hn⟩ := h'
    obtain ⟨rfl, _⟩ := num_pl hn
    simp [G.uniq _ _ _ h (show HitL PR y pl s0 C (1, none) 1 by simp only [HitL, if_true]; exact ⟨1, rfl, a0 none rfl⟩)]
  · have h' := h
    simp only [HitL, reduceCtorEq, if_false] at h'
    obtain ⟨_, _, _, _, hn⟩ := h'
    obtain ⟨rfl, h2, h3⟩ := num_pl hn
    have : m = 0 ∨ m = 1 := by simp at h2; omega
    rcases this with rfl | rfl
    · simp [G.uniq _ _ _ h (show HitL PR y pl s0 C (1, some 0) 1 by simpa [HitL] using a0 (some 0) rfl)]
    · simp [G.uniq _ _ _ h (show HitL PR y pl s0 C (1, some 1) b by simpa [HitL] using a1)]
/-- The reader's theorems applied at the page's parameters: a session on C1, a fork that moves the repeat up one block, a rewind,
    and a second session, which sees the repeat; the rows of C1' credit it. -/
theorem real_session : (Led PR pR y (· ∈ [r0, r1]) C1 ∧ Led PR pR y (· ∈ [r0, r1]) C1' ∧ RuleP PR pR y pl s0 2 C1 ∧
      RuleP PR pR y pl s0 2 C1' ∧ (∀ k i m, Num (pl k) s0 i m → i = i % 4 + 4 * 0) ∧
      (∀ j, j < 2 → blk C1' j = blk C1 j) ∧ Mined C1 2 f1 ∧ Mined C1' 3 f1) ∧ ∃ n st n' st',
    Sess (enL (fun _ => 0) 2) 3 ⟨HitL PR y pl s0 C1, fun _ _ => False, rootL, fun _ => False, fun _ => 0⟩ n st ∧ n ≤ 3 ∧
    Sess (enL (fun _ => 0) 2) 4 (st.rewind rootL (enL (fun _ => 0) 2) killN 2 (HitL PR y pl s0 C1')) n' st' ∧ st'.seen (1, some 1) 3 ∧
    payNote PR y q 0 1 1 (pad ((chgNote y f0).cm y.avk) (.n 21)) 10 (.n 7) ∈ creds PR q (opened PR q (rows C1')) f1.row := by
  have L : LR [r0, r1] C1 := by decide +kernel
  have L' : LR [r0, r1] C1' := by decide +kernel
  have I := Inv.init (c0 := 0) (ruleP_good_label PR (sg := fun _ => 0) L.led (rule_pl C1) one_pl) (by simp)
  have E := session_ends (en := enL (fun _ => 0) 2) (t := 3)
    (s := ⟨HitL PR y pl s0 C1, fun _ _ => False, rootL, fun _ => False, fun _ => 0⟩)
    fun n j h _ => hits_pl (b := 2) L (by decide +kernel) (by decide +kernel) n j h
  obtain ⟨n, st, h⟩ := E.1
  obtain ⟨r, hM, _⟩ := sess_run (root := rootL) (kills := killN) h .nil
  have r' := Run.cons r (compare_step PR (k := 2) (I.run r) hM L'.led (rule_pl C1') one_pl fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> rfl)
  obtain ⟨n', st', h'⟩ := (session_ends (en := enL (fun _ => 0) 2) (t := 4)
    (s := st.rewind rootL (enL (fun _ => 0) 2) killN 2 (HitL PR y pl s0 C1'))
    fun n j h _ => hits_pl (b := 3) L' (by decide +kernel) (by decide +kernel) n j h).1
  obtain ⟨r2, hM2, c⟩ := sess_run h' r'
  refine ⟨⟨L.led, L'.led, rule_pl _, rule_pl _, one_pl, by decide +kernel, by decide +kernel, by decide +kernel⟩, n, st, n', st', h, E.2 n st h, h', (sync_complete I r2 c ?_ (by decide)).1,
    (session_finds PR (a := 0) (k := 1) (f := f1) (j := 3) L'.led (rule_pl C1') I r' rfl h'
      (fun _ _ _ _ _ _ m _ _ _ => mined_rows m) (by decide +kernel) rfl (.tail _ (.head _)) (by decide) (by decide) (by decide)).2⟩
  rw [hM2]
  show HitL PR y pl s0 C1' (1, some 1) 3
  simp only [HitL, reduceCtorEq, if_false]
  exact ⟨1, f1, by decide +kernel, rfl, _, _, _, _, .tail _ (.head _)⟩
/-- The reader's invariant on C1: at the start, and after a session that has seen the repeat in block 2. -/
theorem real_inv : Inv rootL (enL (fun _ => 0) 2) killN ⟨HitL PR y pl s0 C1, fun _ _ => False, rootL, fun _ => False, fun _ => 0⟩ ∧
    ∃ n st, Sess (enL (fun _ => 0) 2) 3 ⟨HitL PR y pl s0 C1, fun _ _ => False, rootL, fun _ => False, fun _ => 0⟩ n st ∧
      Inv rootL (enL (fun _ => 0) 2) killN st ∧ st.M = HitL PR y pl s0 C1 ∧ st.seen (1, some 1) 2 := by
  have L : LR [r0, r1] C1 := by decide +kernel
  have I := Inv.init (c0 := 0) (ruleP_good_label PR (sg := fun _ => 0) L.led (rule_pl C1) one_pl) (by simp)
  obtain ⟨n, st, h⟩ := (session_ends (en := enL (fun _ => 0) 2) (t := 3)
    (s := ⟨HitL PR y pl s0 C1, fun _ _ => False, rootL, fun _ => False, fun _ => 0⟩)
    fun n j h _ => hits_pl (b := 2) L (by decide +kernel) (by decide +kernel) n j h).1
  obtain ⟨r, hM, c⟩ := sess_run (root := rootL) (kills := killN) h .nil
  refine ⟨I, n, st, h, I.run r, hM, (sync_complete I r c ?_ (by decide)).1⟩
  rw [hM]
  show HitL PR y pl s0 C1 (1, some 1) 2
  simp only [HitL, reduceCtorEq, if_false]
  exact ⟨1, f1, by decide +kernel, rfl, _, _, _, _, .tail _ (.head _)⟩
/-- If doubt is not passed on: r0 is lost and mined, the marked request rc is canceled and erased unsent, and r3 names it. -/
def rc := pay (nt 2) 0 26 9 3
def p2 : Par := {p0 with ancs := fun r => if r = rc then some [] else none}
def plD (k : Nat) : Req := if k = 0 then r0 else if k = 1 then rc else r3
theorem mut_doubt : Led P0 p2 y (· ∈ [r0, vo, r3]) CList ∧
    AfterWipe P0 p2 CList (fun _ => y) plD (· < 3) 1 8 (· = 1) (· = 1) (fun k k' => k = 2 ∧ k' = 1) (fun _ _ => False)
      (fun _ _ x => x = nt 1) ∧ Paid P0 y CList (plD 0) ∧ Paid P0 y CList (plD 2) := by
  have no : ∀ x ∈ occ CList, (build P0 y rc).D ≠ x.2.b.D := by decide +kernel
  refine ⟨⟨VB.valid (by decide +kernel), twice.1.led.auth, fun _ _ _ _ _ => Nat.zero_le _, fun r As j f h hm tw => ?_⟩,
    ⟨?_, ?_, fun _ _ _ _ _ _ => by omega, fun k a b c => ?_, fun _ _ _ _ _ _ _ => id, fun k k' _ _ _ _ => ?_,
     fun k k' _ _ _ _ => ⟨nt 1, rfl, ?_⟩, fun k' _ _ => .inl ?_⟩, ⟨1, f0, twice.2.1, rfl⟩, 2, _, twice.2.2.1, rfl⟩
  · simp only [p2] at h; split at h
    · subst r; exact absurd tw.2 (no _ (occ_mem hm))
    · cases h
  · rintro _ i f _ _ _ ⟨rfl, rfl⟩
    exact ⟨⟨[], 0, false, false⟩, ⟨fun _ => ⟨0, Nat.zero_le _, rfl⟩, nofun⟩, .off (As := []) (by decide +kernel) nofun⟩
  · rintro _ i f _ rfl hm hb
    exact absurd (congrArg Bun.D hb).symm (no _ (occ_mem hm))
  · exact Classical.byContradiction fun n => c 1 (by omega) (by omega) (by omega)
  · obtain rfl : k' = 0 := by omega
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> decide +kernel
  · obtain rfl : k' = 0 := by omega
    decide +kernel
  · obtain rfl : k' = 0 := by omega
    decide
end LightWalletModel

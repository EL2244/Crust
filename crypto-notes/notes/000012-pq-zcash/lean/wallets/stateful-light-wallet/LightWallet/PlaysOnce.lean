import LightWallet.PlaysFind
namespace LightWalletModel
/-! Plays for paying once. r0 pays on note 1; vo voids it; r3 retries on note 2, new label -/
def vo := void (nt 1) 30 31
def fvo := fm vo [B0]
def r3 := pay (nt 2) 0 23 9 2
def VVoid := [B0, bk fvo]
def tVoid : Test := ⟨VVoid, 2, false, false⟩
theorem deadVoid : Dead P0 p0 y tVoid (build P0 y r3) r0 :=
  .rival (ev := .filed vo 1) (w := (nt 1).cm y.avk) ⟨trivial, by decide +kernel, .inr (.inr rfl)⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def CVoid := VVoid ++ [bk (fm r3 VVoid)]
theorem ledVoidRetry : LB [r0, vo, r3] CVoid := by decide +kernel
theorem envVoid : Mined CVoid 2 (fm r3 VVoid) ∧ Env p0 tVoid CVoid 2 (fm r3 VVoid) :=
  ⟨by decide +kernel, fun _ => ⟨2, by decide +kernel⟩, nofun⟩
/-- play: all hypotheses of barred_unmined hold -/
theorem play_once : (Led P0 p0 y (· ∈ [r0, vo, r3]) CVoid ∧ Mined CVoid 2 (fm r3 VVoid) ∧ tVoid.bel = false ∧ Link p0 tVoid CVoid 2 ∧
      Dead P0 p0 y tVoid (fm r3 VVoid).b r0) ∧ ∀ j f', Mined CVoid j f' → f'.b ≠ build P0 y r0 :=
  ⟨⟨ledVoidRetry.led, envVoid.1, rfl, envVoid.2.link, deadVoid⟩,
    fun _ _ => barred_unmined P0 ledVoidRetry.led envVoid.1 rfl envVoid.2.link deadVoid⟩
def CList := [B0, bk f0, bk (fm r3 [B0])]
/-- without the list rule, or tested at the request only, or a loan without descent, or RuleW blind to a shallow rival:
    r0 read dead at tVoid, the form has another anchor, a valid chain pays both -/
theorem twice : LB [r0, vo, r3] CList ∧ Mined CList 1 f0 ∧ Mined CList 2 (fm r3 [B0]) ∧
    Dead P0 p0 y tVoid (build P0 y r3) r0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, deadVoid⟩
/-- without the test that the rival's D differs: a mined plan is its own safe rival -/
theorem no_other : Safe P0 p0 y ⟨[B0, bk f0], 2, false, false⟩ (build P0 y r3) true (.filed r0 1) ∧
    (nt 1).cm y.avk ∈ (build P0 y r0).ins := ⟨⟨trivial, by decide +kernel, .inr (.inr rfl)⟩, by decide +kernel⟩
def re := pay (nt 1) 0 20 0
/-- RuleW's 'absent' one file short: the last file is file 0, closed without the word, plan mined in epoch 1 -/
theorem short_files : let V := [B0, nb, nb, bk (fm re [B0])]; let C := V ++ [bk (fm r3 V 1)]
    LB [re, r3] C ∧ (ancAt p0 V 4).hist = [[]] := by decide +kernel
/-- RuleW's 'absent' not from birth: files from 1 on, the plan was mined in epoch 0 -/
theorem late_files : let r := pay (nt 1) 0 20 1; let V := [B0, bk (fm r [B0]), nb, nb, nb, nb, nb, nb]
    LB [r, r3] (V ++ [bk (fm r3 V 3)]) ∧ (ancAt p0 V 8).hist.drop 1 = [[], []] := by decide +kernel
/-- anchor not past T = 2: lost plan on a note (a mint here) outside the restore view [B0]; s sweeps all of that view -/
theorem orphan : let B1 : Blk := ⟨[], [mint y.avk 5]⟩; let r := pay (nt 5) 0 20
    let s : Req := ⟨[], ⟨[.spend (nt 1) (.n 5), .spend (nt 2) (.n 6), pa y.avk (nt 1) 0 7 2], .n 5⟩, 190, 9, [], .nil⟩
    LB [r, s] [B0, B1, bk (fm r [B0, B1]), bk (fm s [B0])] := by decide +kernel
/-! RuleP play -/
def pl (k : Nat) : Req := if k = 0 then r0 else if k = 1 then r1 else vo
theorem ledVoidLast : LB [r0, r1, vo] C1 := by decide +kernel
theorem num_pl {k i m} (hn : Num (pl k) s0 i m) : i = 1 ∧ m = k ∧ k < 2 := by
  obtain ⟨g, bl, v, txt, hn⟩ := hn
  unfold pl at hn; split at hn
  · simp [r0, pay, pa, Req.acts] at hn; omega
  · split at hn
    · simp [r1, pay, pa, Req.acts] at hn; omega
    · simp [vo, void, Req.acts] at hn
theorem play_P : (Led P0 p0 y (· ∈ [r0, r1, vo]) C1 ∧ RuleP P0 p0 y pl s0 2 C1) ∧
    Good rootN (enN 2) killN (Hit P0 y pl s0 C1) ∧ Hit P0 y pl s0 C1 (1, some 1) 2 := by
  have R : RuleP P0 p0 y pl s0 2 C1 := ⟨fun k j f i m hm hb hn => by
    obtain ⟨rfl, rfl, hk⟩ := num_pl hn
    refine ⟨?_, fun k' m' _ h _ => by omega, fun k' m' _ h _ => by have := num_pl h; omega⟩
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact .zero
    · refine .safe (k' := 0) (m' := 0) ⟨⟨[B0, bk f0], 2, true, false⟩, 1, ⟨nofun, nofun⟩, ?_⟩
        ⟨_, _, _, _, .tail _ (.head _)⟩ (by decide)
      rw [hb]; exact ⟨trivial, by decide +kernel, .inl (.base (by decide +kernel))⟩⟩
  exact ⟨⟨ledVoidLast.led, R⟩, ruleP_good P0 ledVoidLast.led R, 1, f1, by decide +kernel, rfl, _, _, _, _, .tail _ (.head _)⟩
/-! window counter-plays: names are numbers, 0 the root -/
def st0 (M : Nat → Nat → Prop) : St Nat := ⟨M, fun _ _ => False, (· = 0), fun _ => False, fun _ => 0⟩
def Miss (g : Nat) (M : Nat → Nat → Prop) : Prop := ∃ s n j,
  Run (root := (· = 0)) (en := fun a b => b ≤ a + g) (kills := fun t n => n + 8 ≤ t) (st0 M) s ∧
  (∀ a, s.need a → 9 ≤ s.up a) ∧ s.M n j ∧ j < 9 ∧ ¬ s.seen n j
/-- no parent within g -/
theorem miss_gap : Miss 2 fun n j => n = 5 ∧ j = 1 :=
  ⟨_, 5, 1, .cons .nil (.ask (up' := fun n => if n = 0 then 9 else 0) (by simp [st0]) (by simp [st0])),
    by simp [St.need, st0], by simp [st0], by decide, by simp [st0]⟩
/-- a number mined twice -/
theorem miss_reuse : Miss 2 fun n j => n = 0 ∧ (j = 1 ∨ j = 2) :=
  ⟨_, 0, 2, .cons (.cons .nil (.read (n := 0) (j := 1) (c := 0) (intro' := (· ≤ 2)) (up' := fun _ => 0)
      (by simp [st0]) (by simp) (by simp [st0]) (by simp [st0]; omega) (by simp [st0]) (by simp)))
    (.ask (up' := fun n => if n = 0 then 0 else 9) (by simp) (by simp [st0]; intro n j h; simp [h])),
    by simp [St.need, st0]; intro a; split <;> omega, by simp [st0], by decide, by simp [st0]⟩
/-- a number ≤ m - 8 neither safe nor dead (g = 9 to keep the play short) -/
theorem miss_order : Miss 9 fun n j => n = 0 ∧ j = 0 ∨ n = 9 ∧ j = 1 ∨ n = 1 ∧ j = 5 :=
  ⟨_, 1, 5, .cons (.cons (.cons (.cons .nil
    (.read (n := 0) (j := 0) (c := 0) (intro' := fun _ => True) (up' := fun _ => 0)
      (by simp [st0]) (by simp) (by simp) (by simp) (by simp [st0]) (by simp)))
    (.read (n := 9) (j := 1) (c := 0) (intro' := fun _ => True) (up' := fun _ => 0)
      (by simp [st0]) (by simp) (by simp) (by simp) (by simp) (by simp)))
    (.ask (up' := fun n => if n = 1 then 2 else 9) (by simp) (by simp [st0]; intro n j; split <;> omega)))
    (.leave (n := 1) (t := 9) (jt := 1) (by simp) (by simp) (by simp) (by simp)),
    by simp [St.need, st0]; intro a; split <;> omega, by simp [st0], by decide, by simp [st0]⟩
/-- play for once_count: one debt, plans r0 then r3, nothing shown, r3 paid -/
theorem play_count : let plan := fun k => if k = 0 then r0 else r3
    (Led P0 p0 y (· ∈ [r0, vo, r3]) CVoid ∧ ∀ k i f, k < 2 → Mined CVoid i f → f.b = build P0 y (plan k) → ∀ k', k' < k → k' < 2 →
      ∃ t, Env p0 t CVoid i f ∧ Dead P0 p0 y t f.b (plan k')) ∧ Paid P0 y CVoid r3 ∧
    ∀ S : List Nat, S.Pairwise (· > ·) → (∀ k ∈ S, k < 2 ∧ Paid P0 y CVoid (plan k)) → S.length ≤ 1 := by
  intro plan
  have H : ∀ k i f, k < 2 → Mined CVoid i f → f.b = build P0 y (plan k) → ∀ k', k' < k → k' < 2 →
      ∃ t, Env p0 t CVoid i f ∧ Dead P0 p0 y t f.b (plan k') := fun k i f hk hm hb k' h1 _ => by
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ k' = 0 := by omega
    obtain ⟨rfl, rfl⟩ := one_effect ledVoidRetry.led.valid hm envVoid.1 (by rw [hb]; rfl)
    exact ⟨tVoid, envVoid.2, deadVoid⟩
  exact ⟨⟨ledVoidRetry.led, H⟩, ⟨2, _, envVoid.1, rfl⟩, once_count P0 (fun _ => ledVoidRetry.led) plan (· < 2) (fun _ => []) 1
    (fun k i f hk hm hb k' h1 h2 => .inr (H k i f hk hm hb k' h1 h2)) (by simp)⟩
/-- play for sweep_bars: note 1 spent by the listed void vo, read as an agreed row -/
theorem play_sweep : (Led P0 p0 y (· ∈ [r0, vo, r3]) CVoid ∧ Mined CVoid 2 (fm r3 VVoid) ∧ Env p0 tVoid CVoid 2 (fm r3 VVoid) ∧
      Safe P0 p0 y tVoid (fm r3 VVoid).b true (.row 1 fvo) ∧
      RuleW P0 p0 y tVoid (fm r3 VVoid).b (· = (build P0 y vo).D) False 8 (nt 1)) ∧
    Mined CVoid 1 fvo ∧ (nt 1).cm y.avk ∈ fvo.b.ins ∧
    ∀ j f', Mined CVoid j f' → (nt 1).cm y.avk ∈ f'.b.ins → f' = fm r3 VVoid ∨ f'.b.D = (build P0 y vo).D :=
  have S : Safe P0 p0 y tVoid (fm r3 VVoid).b true (.row 1 fvo) :=
    ⟨.inr ⟨fun i f a g b c => let ⟨r, _, e⟩ := (LB.led (Pr := [vo]) (by decide +kernel)).auth i f a g b c;
      ⟨r, trivial, e⟩, by decide +kernel, nt 1, 0, _, .head _⟩, by decide +kernel, .inr (.inr rfl)⟩
  have W : RuleW P0 p0 y tVoid (fm r3 VVoid).b (· = (build P0 y vo).D) False 8 (nt 1) :=
    .inr (.inl ⟨.row 1 fvo, S, rfl, by decide +kernel⟩)
  ⟨⟨ledVoidRetry.led, envVoid.1, envVoid.2, S, W⟩, by decide +kernel, by decide +kernel, fun _ _ hm hw =>
    sweep_bars P0 (listed := (· = (build P0 y vo).D)) ledVoidRetry.led.valid ledVoidRetry.led.auth envVoid.1 envVoid.2 W hm hw nofun⟩
/-! served-row and place counter-plays -/
def tgs : List W := [.n 61, .n 62, .n 63, .n 64]
def bz : Bun := let x := feeNote y tgs [.c .nil (.n 90)] .nil 0
  ⟨[], ⟨.n 9, [.spend (nt 3)], .nil⟩, kk x.rcm (pk y.avk x.s), 90, 9, [], [], []⟩
def fz : Form := ⟨bz, 1, 0, ancAt p0 [B0] 1⟩
def VLie : Chain := [B0, ⟨[f0, fz], []⟩]
def lie : Row := ⟨f0.pairs ++ [(f0.b.feeCm 1, .nil)] ++ fz.pairs, [], bz.D, tgs.map (ent P0 y.chg bz.D · 90 .nil), [], 1, 0, bz.feeCm 1, []⟩
/-- rows as killers: a holder of vr mines above r0; the served row fits, has adjacent leaves, shows r0's nf
    under another D; r0 is mined and so is the retry, on the tested anchor -/
theorem row_as_killer : LB [r0, r3] (VLie ++ [bk (fm r3 VLie)]) ∧ (∃ en ∈ lie.ents, (tryF P0 y lie en).isSome) ∧
    (blk VLie 1).leaves = lie.pairs.map (·.1) ++ [lie.cmc] ∧ lie.pairs.length = lie.ents.length ∧
    (nt 1).nf y.avk 0 ∈ lie.pairs.map (·.1) ∧ lie.D ≠ (build P0 y r0).D := by decide +kernel
/-- play: the place test kills r0: its nf is leaf 0 of block 1, and leaf 1 is not its output -/
theorem play_place : (Led P0 p0 y (· ∈ [r0, vo, r3]) CVoid ∧ Mined CVoid 2 (fm r3 VVoid) ∧ tVoid.bel = false ∧ Link p0 tVoid CVoid 2 ∧
      Dead P0 p0 y tVoid (fm r3 VVoid).b r0 ∧ ∃ k g bl v, (build P0 y r0).acts[0]? = some (y.avk, Act.spend (nt 1)) ∧
        (build P0 y r0).acts[1]? = some (y.avk, Act.out k g bl v) ∧ ((tVoid.anc p0).lv.getD 1 [])[0]? = some ((nt 1).nf y.avk 0) ∧
        ((tVoid.anc p0).lv.getD 1 [])[1]? ≠ some (CM k (pad g bl) v)) ∧
    ∀ j f', Mined CVoid j f' → f'.b ≠ build P0 y r0 :=
  have D : Dead P0 p0 y tVoid (fm r3 VVoid).b r0 :=
    .place (b := 1) (u := 0) (a := 0) (o := 1) (e := 0) rfl rfl rfl (by decide +kernel)
      fun z hz => by obtain rfl : z = 1 := by omega
                     decide +kernel
  ⟨⟨ledVoidRetry.led, envVoid.1, rfl, envVoid.2.link, D, _, _, _, _, rfl, rfl, by decide +kernel, by decide +kernel⟩,
    fun _ _ => barred_unmined P0 ledVoidRetry.led envVoid.1 rfl envVoid.2.link D⟩
/-- without the place half of the test: r0's nf is a leaf because r0 itself is mined -/
theorem no_place : LB [r0, r3] [B0, bk f0, bk (fm r3 [B0, bk f0])] ∧ (ancAt p0 [B0, bk f0] 2).has ((nt 1).nf y.avk 0) := by
  decide +kernel
/-! Dead -/
def B1 : Blk := ⟨[], [mint y.avk 5]⟩
def B2 : Blk := ⟨[], [mint y.avk 6]⟩
def p1 : Par := {p0 with ancs := fun r => if r = r0 then some [ancAt p0 [B0, B1] 2] else none}
theorem deadB : Dead P0 p1 y ⟨[B0, B2], 2, false, false⟩ (build P0 y r3) r0 :=
  .off (As := [ancAt p0 [B0, B1] 2]) (by decide +kernel) fun _ h => by
    cases List.mem_singleton.1 h; exact ⟨rfl, 1, 1, 1, by decide +kernel⟩
theorem play_off : Led P0 p1 y (· ∈ [r0, r3]) [B0, B2, bk (fm r3 [B0, B2])] ∧ Mined [B0, B2, bk (fm r3 [B0, B2])] 2 (fm r3 [B0, B2]) ∧
    Link p1 ⟨[B0, B2], 2, false, false⟩ [B0, B2, bk (fm r3 [B0, B2])] 2 := by
  refine ⟨⟨VB.valid (by decide +kernel), (LB.led (by decide +kernel)).auth, fun _ _ _ _ _ => Nat.zero_le _, fun r As j f h hm tw => ?_⟩,
    by decide +kernel, fun _ => ⟨2, by decide +kernel⟩⟩
  simp only [p1] at h; split at h
  · subst r
    have : ∀ x ∈ occ [B0, B2, bk (fm r3 [B0, B2])], (build P0 y r0).D ≠ x.2.b.D := by decide +kernel
    exact absurd tw.2 (this _ (occ_mem hm))
  · cases h
/-- coins not erased, or lent: r0 read dead (deadB) is proved again and mined -/
theorem no_erase : LB [r0, r3] [B0, B2, bk (fm r3 [B0, B2]), bk (fm r0 [B0, B2])] ∧
    Dead P0 p1 y ⟨[B0, B2], 2, false, false⟩ (build P0 y r3) r0 := ⟨by decide +kernel, deadB⟩
/-- without 'nonzero root of each': r0's anchor differs from q's only because it is longer -/
theorem no_length : LB [r0, r3] [B0, B1, bk (fm r0 [B0, B1]), bk (fm r3 [B0])] ∧
    (ancAt p0 [B0, B1] 2).lv.getD 1 [] ≠ (ancAt p0 [B0] 1).lv.getD 1 [] := by decide +kernel
/-- both servers lie, no holder of vr: r3's true fee note served with r0's mined nf; every leaf has a path -/
theorem no_agree : let f := fm r3 [B0]; let V := [B0, bk f0, bk f]
    let ρ : Row := {f.row with pairs := f0.pairs.take 1 ++ f.pairs.drop 1}
    LB [r0, r3] V ∧ (∃ en ∈ ρ.ents, (tryF P0 y ρ en).isSome) ∧ (∀ w ∈ ρ.cmc :: ρ.pairs.map (·.1), (ancAt p0 V 3).has w) ∧
    (nt 1).nf y.avk 0 ∈ ρ.pairs.map (·.1) ∧ ρ.D ≠ f0.b.D := by decide +kernel
/-- listing after the press: RuleW passes at a re-proof on r0's own late row; both are mined (chain of no_place) -/
theorem late_list : RuleW P0 p0 y ⟨[B0, bk f0], 2, false, false⟩ (build P0 y r3) (· = f0.b.D) False 0 (nt 1) ∧
    LB [r0, r3] [B0, bk f0, bk (fm r3 [B0, bk f0])] :=
  ⟨.inr (.inl ⟨.filed r0 1, no_other.1, rfl, no_other.2⟩), no_place.1⟩
/-- a far plan whose e moves (lent, or the form does not keep a released e): files 0..2 closed and empty under q's anchor, both mined -/
theorem no_e : let V := [B0, nb, nb, nb, nb, nb, nb]
    LB [r0, r3] (V ++ [bk (fm r3 V 3), bk (fm r0 V 3)]) ∧ (ancAt p0 V 7).hist = [[], [], []] := by decide +kernel
/-- play for 'absent' -/
theorem play_absent : let V := [B0, nb, nb, nb, nb, nb]; let C := V ++ [bk (fm r3 V 2)]; let t : Test := ⟨V, 6, false, false⟩
    (Led P0 p0 y (· ∈ [re, r3]) C ∧ Mined C 6 (fm r3 V 2) ∧ Link p0 t C 6 ∧ Dead P0 p0 y t (fm r3 V 2).b re ∧
      (t.anc p0).hist = [[], []]) ∧ ∀ j f', Mined C j f' → f'.b ≠ build P0 y re := by
  intro V C t
  have L : Led P0 p0 y (· ∈ [re, r3]) C := LB.led (by decide +kernel)
  have m : Mined C 6 (fm r3 V 2) := by decide +kernel
  have K : Link p0 t C 6 := fun _ => ⟨6, by decide +kernel⟩
  have D : Dead P0 p0 y t (fm r3 V 2).b re :=
    .absent (a := y.avk) (x := nt 1) rfl (by decide +kernel) (by decide +kernel) fun e _ he => by
      have : e = 0 ∨ e = 1 := by have : re.emax = 0 := rfl; omega
      rcases this with rfl | rfl <;> decide +kernel
  exact ⟨⟨L, m, K, D, by decide +kernel⟩, fun _ _ => barred_unmined P0 L m rfl K D⟩
end LightWalletModel

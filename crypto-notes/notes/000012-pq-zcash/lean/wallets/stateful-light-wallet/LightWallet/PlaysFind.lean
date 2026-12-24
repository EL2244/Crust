import LightWallet.Sync
namespace LightWalletModel
def occ (C : Chain) : List (Nat × Form) := (List.range C.length).flatMap fun i => (blk C i).forms.map (i, ·)
theorem occ_mem {C i f} (hm : Mined C i f) : (i, f) ∈ occ C := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 ?_, List.mem_map.2 ⟨f, hm, rfl⟩⟩
  rcases Nat.lt_or_ge i C.length with h | h
  · exact h
  · simp [Mined, blk, List.getD, List.getElem?_eq_none h] at hm
def pv : W → List (W × W) | .H 4 (.c _ (.c a (.c b _))) => [(a, b)] | _ => []
def VL (C : Chain) : Prop := ∀ i ∈ List.range C.length, (blk C i).leaves.Nodup ∧ ∀ j ∈ List.range C.length,
  ∀ a ∈ (blk C i).leaves.flatMap pv, ∀ b ∈ (blk C j).leaves.flatMap pv, a.1 = b.1 → i = j ∧ a.2 = b.2
def VA (p : Par) (C : Chain) : Prop := ∀ x ∈ occ C,
  (∃ l ∈ List.range (x.1+1), x.2.anc = ancAt p C l) ∧ (∀ w ∈ x.2.b.ins, x.2.anc.has w) ∧
  (x.2.b.ins ≠ [] ∨ x.2.b.ids ≠ []) ∧
  (x.2.e ≤ x.2.b.emax ∧ x.2.e * p.E ≤ x.1 ∧ x.1 < (x.2.e + 2) * p.E) ∧
  ∀ z ∈ occ C, ((∀ w ∈ x.2.b.ins, w ∉ z.2.b.ins) ∧ (∀ w ∈ x.2.b.ids, w ∉ z.2.b.ids) ∨ x = z) ∧
    ∀ a ∈ x.2.made, ∀ b ∈ z.2.made, a.1 = b.1 → x = z ∧ a = b
def VB (p : Par) (C : Chain) : Prop := VA p C ∧ VL C
instance : Decidable (VA p C) := by unfold VA; infer_instance
instance : Decidable (VL C) := by unfold VL; infer_instance
instance : Decidable (VB p C) := by unfold VB; infer_instance
theorem lv_lt {C : Chain} {i} : i ∈ List.range C.length ∨ (blk C i).leaves = [] := by
  rcases Nat.lt_or_ge i C.length with h | h
  · exact .inl (List.mem_range.2 h)
  · exact .inr (by simp [blk, List.getD, List.getElem?_eq_none h, Blk.leaves])
theorem VB.valid {p C} (v : VB p C) : Valid p C where
  anc i f hm := by
    obtain ⟨l, a, b⟩ := (v.1 _ (occ_mem hm)).1; exact ⟨l, Nat.le_of_lt_succ (List.mem_range.1 a), b⟩
  inp i f hm := (v.1 _ (occ_mem hm)).2.1
  some i f hm := (v.1 _ (occ_mem hm)).2.2.1
  life i f hm := (v.1 _ (occ_mem hm)).2.2.2.1
  once i f j g hm hm' w hw := by
    rcases ((v.1 _ (occ_mem hm)).2.2.2.2 _ (occ_mem hm')).1 with h | h
    · rcases hw with hw | hw
      · exact absurd hw.2 (h.1 w hw.1)
      · exact absurd hw.2 (h.2 w hw.1)
    · exact Prod.mk.inj h
  psi i f j g hm hm' a ha b hb e := by
    have := ((v.1 _ (occ_mem hm)).2.2.2.2 _ (occ_mem hm')).2 a ha b hb e
    exact ⟨(Prod.mk.inj this.1).1, (Prod.mk.inj this.1).2, this.2⟩
  nodup i := lv_lt.elim (fun h => (v.2 i h).1) fun h => by simp [h]
  leaf1 i j k k' psi x x' a b := by
    have := (v.2 i (lv_lt.resolve_right (List.ne_nil_of_mem a))).2 j (lv_lt.resolve_right (List.ne_nil_of_mem b))
      (psi, .n x) (List.mem_flatMap.2 ⟨_, a, .head _⟩) (psi, .n x') (List.mem_flatMap.2 ⟨_, b, .head _⟩) rfl
    simpa using this
/-- free instance of the primitives -/
def P0 : Prim where
  M := 3
  post _ _ | .c k (.n a) => [(k, a)] | _ => []
  cut := id
  mask := .c
  unmask p | .c a m => if a = p then m else .nil | _ => .nil
  um := by simp
  ek := .H 50
  ct e r := .H 51 (.c e r)
  key e r := .H 52 (.c e r)
  dec s | .H 51 (.c e r) => if e = .H 50 s then some (.H 52 (.c e r)) else none | _ => none
  kem := by simp
  key_inj := by simp
def y : Keys := ⟨.n 1, .n 2⟩
def q : Keys := ⟨.n 3, .n 4⟩
def p0 : Par := ⟨2, 0, 1, fun _ => 0, fun _ => none⟩
def LB (Pr : List Req) (C : Chain) : Prop := VB p0 C ∧
  ∀ x ∈ occ C, (∀ g ∈ x.2.b.grps, g.avk ≠ y.avk) ∨ ∃ r ∈ Pr, build P0 y r = x.2.b
instance : Decidable (LB b C) := by unfold LB; infer_instance
theorem LB.led {Pr C} (v : LB Pr C) : Led P0 p0 y (· ∈ Pr) C := by
  refine ⟨v.1.valid, fun i f hm g hg e => ?_, fun _ _ _ _ _ => Nat.zero_le _, nofun⟩
  rcases v.2 _ (occ_mem hm) with h | ⟨r, a, b⟩
  · exact absurd e (h g hg)
  · exact ⟨r, a, by rw [b]⟩
def nt (k : Nat) : Note := ⟨y.sec (.n k), .n 0, h 15 [.n k], 100⟩
def mint (a : W) (k : Nat) := (kk (nt k).rcm (pk a (nt k).s), W.n k, 100)
def B0 : Blk := ⟨[], [mint y.avk 1, mint y.avk 2, mint (.n 9) 3]⟩
def s0 := addr P0 q 0
def pa (a : W) (x : Note) (m c : Nat) (i := 1) := RA.pay s0 i m (x.cm a) (.n c) 10 (.n 7)
def pay (x : Note) (m c : Nat) (em := 9) (i := 1) : Req := ⟨[], ⟨[.spend x (.n c), pa y.avk x m c i], .n c⟩, x.v - 10, em, [], .nil⟩
def note (x : Note) (m c : Nat) := payNote P0 y q 0 1 m (pad (x.cm y.avk) (.n c)) 10 (.n 7)
def void (x : Note) (c bl : Nat) : Req := ⟨[], ⟨[.spend x (.n c), .own (x.cm y.avk) (.n bl) 10 (.n 8) .nil], .n c⟩, x.v - 10, 9, [], .nil⟩
def fm (r : Req) (C : Chain) (e := 0) (fee := 1) : Form := ⟨build P0 y r, fee, e, ancAt p0 C C.length⟩
def bk (f : Form) : Blk := ⟨[f], []⟩
def nb : Blk := ⟨[], []⟩
def r0 := pay (nt 1) 0 20
def f0 := fm r0 [B0]
def r1 := pay (chgNote y f0) 1 21
def f1 := fm r1 [B0, bk f0]
def r2 := pay (nt 2) 1 22
def C1 := [B0, bk f0, bk f1]
theorem ledFirstContact : LB [r0, r1, r2] C1 := by decide +kernel
/-- play: first contact, then a LOAN on its change; all hypotheses of find_pay hold -/
theorem play_find : let t : Test := ⟨[B0, bk f0], 2, true, false⟩
    (Led P0 p0 y (· ∈ [r0, r1, r2]) C1 ∧ Mined C1 2 f1 ∧ Env p0 t C1 2 f1 ∧ Have P0 p0 y t r1 false s0 1 0) ∧
    Rec P0 q C1 2 (note (chgNote y f0) 1 21) := by
  intro t
  have H : Have P0 p0 y t r1 false s0 1 0 :=
    .inr ⟨.filed r0 1, ⟨trivial, by decide +kernel, .inl (.base (by decide +kernel))⟩, _, _, _, _, .tail _ (.head _)⟩
  have m : Mined C1 2 f1 := by decide +kernel
  exact ⟨⟨ledFirstContact.led, m, ⟨nofun, nofun⟩, H⟩,
    find_pay P0 (t := t) (r := r1) (b := false) ledFirstContact.led.valid ledFirstContact.led.auth (f := f1) m rfl
      (.tail _ (.head _)) rfl (by decide) (by decide) nofun nofun H⟩
def C2 := [B0, nb, bk (fm r2 [B0])]
def VShort := [B0, bk f0, nb, nb]
/-- number 0 read safe at a loan without Depth, or without Link (or RuleP not retested): stranded -/
theorem no_depth_no_link : LB [r0, r2] C2 ∧ Mined C2 2 (fm r2 [B0]) ∧ ¬ Rec P0 q C2 2 (note (nt 2) 1 22) ∧
    Have P0 p0 y ⟨VShort, 2, true, true⟩ r2 true s0 1 0 ∧ Have P0 p0 y ⟨VShort, 2, false, false⟩ r2 false s0 1 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   .inr ⟨.filed r0 1, ⟨trivial, by decide +kernel, .inr (.inl ⟨rfl, rfl, 1, by decide, by decide +kernel⟩)⟩,
     _, _, _, _, .tail _ (.head _)⟩,
   .inr ⟨.filed r0 1, ⟨trivial, by decide +kernel, .inr (.inr rfl)⟩, _, _, _, _, .tail _ (.head _)⟩⟩
/-- a holder of vr builds on its own account 9 a row whose fee note fits chg -/
def plant (op : Bool) : Bun :=
  let r : Req := ⟨[], ⟨[.spend (nt 3) (.n 5), pa (.n 9) (nt 3) 0 5], .n 5⟩, 90, 9, [], .nil⟩
  let b : Bun := {build P0 y r with last := ⟨.n 9, (build P0 y r).last.acts, .n 5⟩}
  {b with ents := r.ents P0 y b.D, ops := if op then [opn P0 y s0 1 b.D] else []}
def fp (op : Bool) : Form := ⟨plant op, 1, 0, ancAt p0 [B0] 1⟩
def C3 := [B0, bk (fp false), bk (fm r2 [B0, bk (fp false)])]
def VPlanted := [B0, bk (fp true), nb, nb]
/-- planted row believed deep, twin without opening on the fork: Link holds, Depth fails, stranded -/
theorem planted_row : LB [r2] C3 ∧ VB p0 VPlanted ∧ Rec P0 y VPlanted 1 (chgNote y (fp true)) ∧
    Link p0 ⟨VPlanted, 2, false, true⟩ C3 2 ∧ ¬ Rec P0 q C3 2 (note (nt 2) 1 22) ∧
    Have P0 p0 y ⟨VPlanted, 2, false, true⟩ r2 false s0 1 0 :=
  have hf : Fits P0 y s0 1 0 (fp true) ((nt 3).cm (.n 9)) (.n 5) 10 (.n 7) := by unfold Fits; decide +kernel
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ => ⟨2, by decide +kernel⟩, by decide +kernel,
   .inr ⟨.row 1 (fp true), ⟨.inl ⟨rfl, by decide +kernel, by decide⟩, by decide +kernel, .inr (.inr rfl)⟩,
     ⟨_, _, _, _, hf⟩, fun _ => ⟨by decide +kernel, _, _, _, _, hf⟩⟩⟩
/-- a FINAL planted row on the true chain, fee note and number 0 fitting, no opening: reading 0 from it strands -/
theorem no_opening : LB [r2] C3 ∧ Rec P0 y C3 1 (chgNote y (fp false)) ∧ (fp false).b.ops = [] ∧
    Fits P0 y s0 1 0 (fp false) ((nt 3).cm (.n 9)) (.n 5) 10 (.n 7) ∧ ¬ Rec P0 q C3 2 (note (nt 2) 1 22) := by
  unfold Fits; decide +kernel
/-- no tie: same leaves, the served row credits a note that Rec lacks -/
theorem no_tie : let x := payNote P0 y q 0 1 0 (pad ((nt 3).cm (.n 9)) (.n 5)) 10 (.n 7)
    VB p0 C3 ∧ (fp true).leaves = (fp false).leaves ∧ x ∈ creds P0 q (opened P0 q [(fp true).row]) (fp true).row ∧
    ¬ Rec P0 q C3 1 x := by decide +kernel
/-- the anchor does not cover a memo's openings: two valid chains have one anchor, and a note is credited on one of them only -/
theorem anchor_blind : let x := payNote P0 y q 0 1 0 (pad ((nt 3).cm (.n 9)) (.n 5)) 10 (.n 7)
    VB p0 [B0, bk (fp true)] ∧ VB p0 [B0, bk (fp false)] ∧ ancAt p0 [B0, bk (fp true)] 2 = ancAt p0 [B0, bk (fp false)] 2 ∧
    Rec P0 q [B0, bk (fp true)] 1 x ∧ ¬ Rec P0 q [B0, bk (fp false)] 1 x := by decide +kernel
/-- a copied label and ciphertext, with a good check and no number 0 in the bundle, opens nothing -/
theorem copied_opening : let b := build P0 ⟨.n 9, .n 8⟩ ⟨[], ⟨[.spend (nt 3) (.n 5)], .n 5⟩, 90, 9, [], .nil⟩
    let f : Form := ⟨{b with ops := [opn P0 y s0 1 b.D]}, 1, 0, ancAt p0 [B0] 1⟩
    f.row.ops.filterMap (opens P0 q f.row.D) = [(chan P0 y s0 1, 0)] ∧ opened P0 q [f.row] = [] := by decide +kernel
/-- no input, no entry under (chg, D): change is lost -/
theorem no_input : let f := fm ⟨[], ⟨[], .n 5⟩, 90, 9, [], .nil⟩ [B0]
    ¬ Rec P0 y [B0, bk f] 1 (chgNote y f) := by decide +kernel
/-- the change note's rcm without D_0.. (the fee note computed directly, not through build): two requests with equal tags and last group, hence one fee note, spend different notes -/
theorem no_Dpre : let r := fun k => (⟨[⟨[.spend (nt k) (.n 5)], .n 5⟩], ⟨[.spend (nt 3) (.n 6)], .n 6⟩, 200, 9, [], .nil⟩ : Req)
    ((r 1).ents P0 y .nil).map (·.tag) = ((r 2).ents P0 y .nil).map (·.tag) ∧ (r 1).last = (r 2).last ∧
    (build P0 y (r 1)).ins ≠ (build P0 y (r 2)).ins := by decide +kernel
/-- without the test that the row's fee note fits: a planted leaf fits chg in a row that Scan never picks -/
theorem no_fee_fit : let a := RA.own ((nt 3).cm (.n 9)) (.n 5) 10 (.n 8) .nil
    let f : Form := ⟨⟨[], ⟨.n 9, [a.act P0 y, .spend (nt 3)], .nil⟩, .nil, 90, 9, [], [a.ent P0 y .nil 0, ⟨.nil, .nil, .nil, .nil⟩], []⟩,
      1, 0, ancAt p0 [B0] 1⟩
    VB p0 [B0, bk f] ∧ (∃ p ∈ f.row.pairs.zip f.row.ents, (fitO P0 y y.chg (y.sec (h 115 [y.chg, p.1.2])) p.1 p.2 false).isSome) ∧
    ∀ en ∈ f.row.ents, ¬ pick P0 y (scanK P0 y [B0, bk f]) (P0.cut f.row.D) en := by decide +kernel
/-- play: number 0 read from a final row that a holder of vr planted WITH its opening (bel, Depth) -/
theorem play_bel : let f := fm r2 VPlanted 1; let C := VPlanted ++ [bk f]; let t : Test := ⟨VPlanted, 4, false, true⟩
    (Led P0 p0 y (· ∈ [r2]) C ∧ Mined C 4 f ∧ Env p0 t C 4 f ∧ Have P0 p0 y t r2 false s0 1 0) ∧ Rec P0 q C 4 (note (nt 2) 1 22) := by
  intro f C t
  have L : LB [r2] (VPlanted ++ [bk (fm r2 VPlanted 1)]) := by decide +kernel
  have hf : Fits P0 y s0 1 0 (fp true) ((nt 3).cm (.n 9)) (.n 5) 10 (.n 7) := by unfold Fits; decide +kernel
  have m : Mined (VPlanted ++ [bk (fm r2 VPlanted 1)]) 4 (fm r2 VPlanted 1) := by decide +kernel
  have E : Env p0 ⟨VPlanted, 4, false, true⟩ (VPlanted ++ [bk (fm r2 VPlanted 1)]) 4 (fm r2 VPlanted 1) :=
    ⟨fun _ => ⟨4, by decide +kernel⟩, fun _ j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by simp [p0, VPlanted] at hj; omega
      rcases this with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩⟩
  have H : Have P0 p0 y ⟨VPlanted, 4, false, true⟩ r2 false s0 1 0 :=
    .inr ⟨.row 1 (fp true), ⟨.inl ⟨rfl, by decide +kernel, by decide⟩, by decide +kernel, .inr (.inr rfl)⟩,
      ⟨_, _, _, _, hf⟩, fun _ => ⟨by decide +kernel, _, _, _, _, hf⟩⟩
  exact ⟨⟨L.led, m, E, H⟩, find_pay P0 (r := r2) (b := false) L.led.valid L.led.auth m rfl (.tail _ (.head _)) rfl
    (by decide) (by decide) E.link E.depth H⟩
end LightWalletModel

import TowerZeroKnowledge.LiftListPhase
import TowerProofs.ResortTopEvaluators
/-! A list phase with a product tree of two lanes, then the lift, and perfect witness independence at its format (the verifier of ReferenceVerifier.safeMS). -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV IndexMaps
section
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {s : Src K Cell}
theorem qtree_sy' {kt kp} {F F' : ℕ → K} : ∀ k c, Sy (qtree s kt kp F k c) (qtree s kt kp F' k c) fun x y a b => (a = b ∧ a.length = c.length + k) ∧ TS (tT kt kp k c.length) (F = F') True x y
  | 0, _ => .ret ⟨⟨rfl, rfl⟩, .nil⟩
  | k + 1, c => (rT_sy0 (E1 := F = F') (by rintro rfl; rfl)).bind (by
      rintro _ _ r _ _ ⟨rfl, l, t⟩
      exact .send (by simp [pdw]) (.chal fun _ => (qtree_sy' k _).mono fun _ _ _ _ z => ⟨⟨z.1.1, by rw [z.1.2]; simp [l]; omega⟩, t.app ((TS.pdEq (by rintro rfl; rfl)).app (by simpa [l] using z.2))⟩))
theorem qtree_tg' {kt kp F L n} : ∀ k c, tT kt kp k c.length ⊆ L → c.length + k = n → TagP L (·.length = n) (qtree s kt kp F k c)
  | 0, _, _, e => e
  | k + 1, c, a, e => by
    simp only [tT, List.append_subset] at a
    exact (rT_tg a.1).bind fun r l => .pd a.2.1 (.chal fun _ => qtree_tg' k _ (by simpa [l] using a.2.2) (by simp [l]; omega))
namespace Slot
variable (P : Slot K) (a lb la : ℕ) (T : ℕ → K × K) (s) (c0 : Cell → Option (Fin 3 → K)) (k0 p0 : ℕ → ℕ) (k1 : ℕ) (kt kp : ℕ → ℕ)
/-- the words read special, index and bit slots only -/
noncomputable def preS : Pre K Cell where
  q V := chal c0 fun g => (qtree s k0 p0 (trunc (2 ^ (P.ln + lb)) fun J => fac g ((J / 2 ^ (P.ln + lb - 1) : ℕ), P.pr2 V a lb J)) (P.ln + lb) []).bind fun c =>
    .send (pdw k1 1 (fun _ => ip (la + 0) (fun i => (T i).1 + g 1 * (T i).2) (P.Mw a lb la V c)) ++ []) <|
    (qI s (k1 + 1) la 0 (fun i => (T i).1 + g 1 * (T i).2) (P.Mw a lb la V c)).bind fun q => .send (pdw (k1 + 1 + 2 * la) 1 (fun _ => mle q (P.Mw a lb la V c)) ++ []) <|
    (qtree s kt kp (trunc (2 ^ (P.ln + lb + 4)) fun J => kc la q (brev 4 (J / 2 ^ (P.ln + lb))) + V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln))) 4 c).bind fun t =>
    .ret fun k => if k = 0 then P.cmE a c (g 1) 0 else if k = 1 then P.cmE a c (g 1) 1 else P.cmX a t
  I := tT k0 p0 (P.ln + lb) 0 ++ (List.range' k1 1 ++ (List.range' (k1 + 1) (2 * la) ++ (List.range' (k1 + 1 + 2 * la) 1 ++ (tT kt kp 4 (P.ln + lb) ++ []))))
  r := P.ln + lb + (4 + 0 + 1)
  E V V' := (∀ j < 2 ^ P.ln, ∀ y < 2 ^ (lb + 4), V j 3 (2 ^ a * y) = V' j 3 (2 ^ a * y)) ∧ ∀ J < 2 ^ (P.ln + lb), P.pr2 V a lb J = P.pr2 V' a lb J
variable {P a lb la T s c0 k0 p0 k1 kt kp}
theorem preS_sy (V V') : Sy ((P.preS s a lb la T c0 k0 p0 k1 kt kp).q V) ((P.preS s a lb la T c0 k0 p0 k1 kt kp).q V') fun u v x y => x = y ∧ TS (P.preS s a lb la T c0 k0 p0 k1 kt kp).I ((P.preS s a lb la T c0 k0 p0 k1 kt kp).E V V') True u v := by
  have m : (P.preS s a lb la T c0 k0 p0 k1 kt kp).E V V' → P.Mw a lb la V = P.Mw a lb la V' := fun e => funext₂ fun c i => by
    unfold Mw; refine sum_congr rfl fun J l => ?_
    rw [show P.xw V a lb J = P.xw V' a lb J from funext fun t => e.1 _ (Nat.mod_lt _ (by positivity)) _ (by
      have := Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ mem_range.mp l); have := Nat.mul_le_mul_left (2 ^ lb) (Nat.le_of_lt_succ (brev_lt 4 t)); rw [pow_add]; omega)]
  refine .chal fun g => (qtree_sy' _ _).bind ?_
  rintro _ _ c _ _ ⟨⟨rfl, lc⟩, t0⟩
  refine .send (by simp [pdw]) (Sy.bind (rT_sy0 (E1 := (P.preS s a lb la T c0 k0 p0 k1 kt kp).E V V') fun e => by rw [m e]) ?_)
  rintro _ _ q _ _ ⟨rfl, -, u⟩
  refine .send (by simp [pdw]) ((qtree_sy _ _).bind fun _ _ _ _ _ z => .ret ⟨by rw [z.1], (t0.mono fun e => funext fun J => by unfold trunc; split_ifs with l; exacts [by beta_reduce; rw [e.2 J l], rfl]).app
    ((TS.pdEq fun e => by rw [m e]).app (u.app ((TS.pdEq fun e => by rw [m e]).app (TS.app ?_ .nil))))⟩)
  rw [lc, List.length_nil, zero_add] at z
  exact z.2.mono fun e => funext fun J => by
    unfold trunc; split_ifs with l; swap; rfl
    beta_reduce; rw [e.1 _ (Nat.mod_lt _ (by positivity)) _ (Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← add_assoc]))]
theorem preS_tg (V L) (h : (P.preS s a lb la T c0 k0 p0 k1 kt kp).I ⊆ L) : TagP L (fun _ => True) ((P.preS s a lb la T c0 k0 p0 k1 kt kp).q V) := by
  simp only [preS, List.append_subset] at h
  exact .chal fun g => (qtree_tg' _ [] h.1 (zero_add _)).bind fun c l => .pd h.2.1 ((rT_tg h.2.2.1).bind fun _ _ => .pd h.2.2.2.1 ((qtree_tg _ _ (l ▸ h.2.2.2.2.1)).bind fun _ _ => trivial))
theorem preS_fr {enc : List K → Msg} {dK} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (e : P.n = a + (lb + 4)) (l : la ≤ 15) (b0 : 0 < lb) {n sw sp d L V} (z0 : ∀ j < P.ln + lb, AV.err n sw sp d (p0 j + 0) (p0 j + 1) = 0)
    (z : ∀ j < 4, AV.err n sw sp d (kp j + 0) (kp j + 1) = 0) (h : P.Srt V a lb la L T) :
    FR enc sw d (fun b x => ∀ k < 3, (x k).1 = b k ∧ (x k).2.1 d = P.tru V (b k)) ((P.preS s a lb la T c0 k0 p0 k1 kt kp).q V) (P.msort (n := n) a lb la L T dK s c0 sw sp k0 p0 k1 kt kp) := by
  have e0 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [0]) F = mle c F := fun c F => by simp [mle]
  have e1 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [1]) F = mle c fun J => F (J + 2 ^ c.length) := fun c F => by simp [mle, folds_eq c]
  have cg : ∀ (c : List K) (F G : ℕ → K), (∀ J < 2 ^ c.length, F J = G J) → mle c F = mle c G := fun c F G y => by
    rw [mle_eq, mle_eq]; unfold ip; exact sum_congr rfl fun J m => by rw [y J (mem_range.mp m)]
  refine .chal fun g => FR.bind (qtree_fr hd _ _ _ _ z0 ?_) ?_
  · have := congrArg (fun m => (m.map (fac g)).prod) h.1
    simp [mle, pt_eq] at this ⊢; exact Eq.trans this (Eq.symm (prod_congr rfl fun i m => if_pos (mem_range.mp m)))
  rintro _ ⟨c, v0⟩ ⟨rfl, lc, hv⟩
  replace lc : c.length = P.ln + lb := by simpa using lc
  refine TaggedProvers.sendP hd fun y cy => ?_
  refine Fq.bind (qI_fq hd (cy 0 one_pos)) ?_
  rintro _ ⟨q, w⟩ ⟨rfl, lq, u⟩
  replace lq : q.length = la := by simpa using lq
  refine TaggedProvers.sendP hd fun w cw => FR.resid (by rw [add_v, smul_v, M_v, cw 0 one_pos, u]; simp [ip, mle, CharTwo.add_self_eq_zero]) (FR.bind (qtree_fr hd _ _ _ _ z ?_) ?_)
  · rw [M_v, cw 0 one_pos, mle]; unfold Mw
    rw [folds_sum, mle_eq c, ip, lc]
    refine sum_congr rfl fun J m => ?_
    rw [mul_assoc, ← mle, ← leaf_prod l lq, pt_eq]
    refine congrArg _ (prod_congr rfl fun w n => ?_)
    rw [trunc, if_pos (by have := mem_range.mp m; have := Nat.mul_le_mul_left (2 ^ (P.ln + lb)) (Nat.le_of_lt_succ (mem_range.mp n)); rw [pow_add 2 _ 4]; omega), (dm (mem_range.mp m) w).2, xw, brev_brev (mem_range.mp n),
      pow_add, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
  rintro _ ⟨t, v⟩ ⟨rfl, lt, tv⟩
  rw [lc] at lt
  refine FR.ret fun k _ => ?_
  split_ifs <;> refine ⟨rfl, ?_⟩
  · have k : mle c (fun J => ((J / 2 ^ (P.ln + lb - 1) : ℕ) : K)) = c.getD (P.ln + lb - 1) 0 := by
      obtain ⟨c', x, q⟩ := (List.eq_nil_or_concat c).resolve_left fun q => by rw [q] at lc; simp at lc; omega
      have l' : c'.length = P.ln + lb - 1 := by rw [q] at lc; simp at lc; omega
      have f : ∀ i, folds c' (fun J => ((J / 2 ^ c'.length : ℕ) : K)) i = i := fun i => by rw [folds_eq, sum_congr rfl fun j m => by rw [(dm (mem_range.mp m) i).2], ← sum_mul, sum_eq1, one_mul]
      rw [q, ← l', List.concat_eq_append, mle, folds_snoc, fold, f, f]; simp
    rw [add_v, c_v, hv, cg _ (trunc _ _) _ fun J m => if_pos (lc ▸ m), tru_E V e lc, e0, ← k]
    simp only [fac, mle_eq, ip, mul_add (eqT _ _), sum_add_distrib, ← mul_assoc (eqT _ _), ← sum_mul, sum_eq1]
    linear_combination (g 0 + (∑ i ∈ range (2 ^ c.length), eqT c i * ((i / 2 ^ (P.ln + lb - 1) : ℕ) : K)) * (g 0 + g 2)) * two0 (K := K)
  · rw [tru_E V e lc, e1, lc, cg _ _ (fun J => (P.anc V a lb la T J).1 + g 1 * (P.anc V a lb la T J).2) fun J m => by rw [h.2 J (lc ▸ m)], M_v, cy 0 one_pos]
    simp only [add_zero, Mw, anc, mle_eq, ip, lc, List.length_map, List.length_range, mul_sum, Prod.smul_mk, smul_eq_mul, ← sum_add_distrib]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · rw [add_v, c_v, tv, cg _ (trunc _ _) _ fun J m => if_pos (lt ▸ m), tru_X V e lt fun w => kc la q (brev 4 w)]
    linear_combination (mle (t.drop (P.ln + lb)) fun w => kc la q (brev 4 w)) * two0 (K := K)
end Slot
end
namespace ReferenceVerifier
open WeightExact Fmt
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
theorem sz (h : GoodT f P TB D (lb + 4) q u r p v s) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {Y : Pre Q Cell} (hY : Y.r = f.gg + lb + 5) : (mkS c f P D lb).TZ (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))) Y
    (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 := by
  obtain ⟨k1, k0, k2, k3, k4⟩ := k
  have l := h.lv; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  have b4 : 4 ≤ bmT f := k0.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine ⟨fun J y => ⟨fun j a e => ?_, fun i I n e => ?_⟩, fun r J y => ?_, fun u => ?_, fun i l => ?_, ⟨?_, ?_, ?_, ?_, ?_, k4⟩, fun a => ⟨fun y => ?_, by omega⟩, fun i l => by have := mem_Ico.mp l; omega,
    fun η k (l : k < 14) => by simp [Coin.core, lvM, Coin.lv, etaC, l]; omega, tfQ_indep, Coin.cdQ_ok.1, Coin.cdQ_ok.2, fun a _ => tfQ_fix a, rs_fix cantorQ _ _ _⟩
  · simp only [soS, KL.slot, plK, kl, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨U, w, rfl⟩, rfl⟩ := e
    have := blk_in' k0 (brev_lt 9 (a % 512)) (brev_lt f.gg j) (U := U) (by unfold unit at w; unfold shU; split_ifs at w <;> (have := Option.some.inj w; omega))
    omega
  · change (plL f.gg f.NE f.C _ _ _ _ _).map _ = _ at e
    simp only [mkS, mkT, plL, fiP, Nat.mod_add_div, Option.map_eq_some_iff] at e
    obtain ⟨_, w, rfl⟩ := e
    split_ifs at w with d; cases w
    have := (brev_lt (ns i) n).trans_le (Nat.pow_le_pow_right two_pos (ns_le i))
    generalize eN _ _ = E at *
    have := blk_in' k0 (a := brev 3 (tau (3 + f.NT) I % 8) + 8 * brev 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6))) (by
      have := brev_lt 3 (tau (3 + f.NT) I % 8); have := brev_lt 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6)); omega) (Nat.mod_lt E (Nat.two_pow_pos _)) (U := 4 * (E / 2 ^ f.gg) + brev (ns i) n) (by unfold shU; omega)
    omega
  · simp only [mkS, mkT]; refine push_nil fun a e => ?_
    have := Option.some.inj e; unfold blk at this; omega
  · show ug u < 64; have := brev_lt 3 (u / 32 % 8); have := brev_lt 3 (u % 8); unfold ug; omega
  · simp only [mkS, mkT] at l ⊢; exact ⟨by omega, fun _ _ => by omega⟩
  · show 26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu = 4 + (3 * f.gg + (3 * f.sp + (2 + 2 * (10 + lg f.nu)))); omega
  · simp only [mkS, mkT]; omega
  · show p.k ≤ 2 ^ (8 + 2 + (p.nv - 10)); rw [e']; exact (l.2.2.2.1.fit m).2.2.2.2.1
  · show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega
  · exact le_trans (show 7 + Y.r + 4 + 3 ≤ _ by omega) (le_max_right f.sp (19 + f.gg + lb))
  · show a < p.k; omega
/-- the top with the product tree: two sets of batches, live bits, anchors and indices for one list and table give every view one probability, against every strategy -/
theorem hideS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let V := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.prover N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    ∀ W W', Z.Bd N dX Rel Y x (fix Q 32) p0 W → Z.Bd N dX Rel Y x (fix Q 32) p0 W' → ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V St W' ω = some y :=
  fun _ _ B B' St w => MkG.hide (sz dK un h m k rfl) ⟨mkS_ok dK h y m _ L T, fun _ ρ z R => Slot.preS_fr hd (by show f.sp = _; omega) y.2.1 y.2.2.2
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (j + 4) (Nat.add_lt_add_right l 4) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl))
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 j (l.trans_le (Nat.le_add_left 4 (f.gg + lb))) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ => RL.bind (j := 4 + 0 + 1) (mptree_rl _ _ _) fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preS_tg, Slot.preS_sy⟩ hd B B' St w
#print axioms hideS
end ReferenceVerifier
end TowerProofs

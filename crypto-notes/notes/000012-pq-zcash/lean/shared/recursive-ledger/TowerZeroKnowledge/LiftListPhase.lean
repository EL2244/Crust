import TowerZeroKnowledge.ListPhaseHiding
import TowerProofs.MaskedTopEvaluators
import TowerProofs.NlLeafSubfields
/-! A list phase with fixed runs and the lift, and perfect witness independence at its format (the verifier of ReferenceVerifier.safeML). -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV IndexMaps
namespace Slot
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] (P : Slot K) (a lb la : ℕ) (T : ℕ → K × K) (s : Src K Cell) (c0 : Cell → Option (K × (Fin (P.ln + lb) → K))) (k1 : ℕ) (kt kp : ℕ → ℕ)
def Mw (V : ℕ → T2 K) (c : List K) (i : ℕ) : K := ∑ J ∈ range (2 ^ (P.ln + lb)), eqT c J * rest la (P.xw V a lb J) * eqT ((List.range la).map (P.xw V a lb J)) i
/-- the words read index and bit slots only -/
noncomputable def preL : Pre K Cell where
  q V := chal c0 fun c => .send (pdw k1 1 (fun _ => ip (la + 0) (fun i => (T i).1 + c.1 * (T i).2) (P.Mw a lb la V (List.ofFn c.2))) ++ []) <|
    (qI s (k1 + 1) la 0 (fun i => (T i).1 + c.1 * (T i).2) (P.Mw a lb la V (List.ofFn c.2))).bind fun q => .send (pdw (k1 + 1 + 2 * la) 1 (fun _ => mle q (P.Mw a lb la V (List.ofFn c.2))) ++ []) <|
    (qtree s kt kp (trunc (2 ^ (P.ln + lb + 4)) fun J => kc la q (brev 4 (J / 2 ^ (P.ln + lb))) + V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln))) 4 (List.ofFn c.2)).bind fun t =>
    .ret fun k => if k = 0 then P.cmE a (List.ofFn c.2) c.1 0 else if k = 1 then P.cmE a (List.ofFn c.2) c.1 1 else P.cmX a t
  I := List.range' k1 1 ++ (List.range' (k1 + 1) (2 * la) ++ (List.range' (k1 + 1 + 2 * la) 1 ++ (tT kt kp 4 (P.ln + lb) ++ [])))
  r := 4 + 0 + 1
  E V V' := ∀ j < 2 ^ P.ln, ∀ y < 2 ^ (lb + 4), V j 3 (2 ^ a * y) = V' j 3 (2 ^ a * y)
variable {P a lb la T s c0 k1 kt kp}
theorem preL_sy (V V') : Sy ((P.preL a lb la T s c0 k1 kt kp).q V) ((P.preL a lb la T s c0 k1 kt kp).q V') fun u v x y => x = y ∧ TS (P.preL a lb la T s c0 k1 kt kp).I ((P.preL a lb la T s c0 k1 kt kp).E V V') True u v := by
  have m : (P.preL a lb la T s c0 k1 kt kp).E V V' → P.Mw a lb la V = P.Mw a lb la V' := fun e => funext₂ fun c i => by
    unfold Mw; refine sum_congr rfl fun J l => ?_
    rw [show P.xw V a lb J = P.xw V' a lb J from funext fun t => e _ (Nat.mod_lt _ (by positivity)) _ (by
      have := Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ mem_range.mp l); have := Nat.mul_le_mul_left (2 ^ lb) (Nat.le_of_lt_succ (brev_lt 4 t)); rw [pow_add]; omega)]
  refine .chal fun c => .send (by simp [pdw]) (Sy.bind (rT_sy0 (E1 := (P.preL a lb la T s c0 k1 kt kp).E V V') fun e => by rw [m e]) ?_)
  rintro _ _ q _ _ ⟨rfl, -, u⟩
  refine .send (by simp [pdw]) ((qtree_sy _ _).bind fun _ _ _ _ _ z => .ret ⟨by rw [z.1], (TS.pdEq fun e => by rw [m e]).app (u.app ((TS.pdEq fun e => by rw [m e]).app (TS.app ?_ .nil)))⟩)
  rw [List.length_ofFn] at z
  exact z.2.mono fun e => funext fun J => by
    unfold trunc; split_ifs with l; swap; rfl
    beta_reduce; rw [e _ (Nat.mod_lt _ (by positivity)) _ (Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← add_assoc]))]
theorem preL_tg (V L) (h : (P.preL a lb la T s c0 k1 kt kp).I ⊆ L) : TagP L (fun _ => True) ((P.preL a lb la T s c0 k1 kt kp).q V) := by
  simp only [preL, List.append_subset] at h
  exact .chal fun c => .pd h.1 ((rT_tg h.2.1).bind fun _ _ => .pd h.2.2.1 ((qtree_tg _ _ (by simpa using h.2.2.2.1)).bind fun _ _ => trivial))
theorem preL_fr {enc : List K → Msg} {dK} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (e : P.n = a + (lb + 4)) (l : la ≤ 15) {n sw sp d L V} (z : ∀ j < 4, AV.err n sw sp d (kp j + 0) (kp j + 1) = 0) (h : P.Lift V a lb la L T) :
    FR enc sw d (fun b x => ∀ k < 3, (x k).1 = b k ∧ (x k).2.1 d = P.tru V (b k)) ((P.preL a lb la T s c0 k1 kt kp).q V) (P.mlift (n := n) a lb la L T dK s c0 sw sp k1 kt kp) := by
  have e0 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [0]) F = mle c F := fun c F => by simp [mle]
  have e1 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [1]) F = mle c fun J => F (J + 2 ^ c.length) := fun c F => by simp [mle, folds_eq c]
  have cg : ∀ (c : List K) (F G : ℕ → K), (∀ J < 2 ^ c.length, F J = G J) → mle c F = mle c G := fun c F G y => by
    rw [mle_eq, mle_eq]; unfold ip; exact sum_congr rfl fun J m => by rw [y J (mem_range.mp m)]
  refine .chal fun c => TaggedProvers.sendP hd fun y cy => ?_
  refine Fq.bind (qI_fq hd (cy 0 one_pos)) ?_
  rintro _ ⟨q, w⟩ ⟨rfl, lq, u⟩
  replace lq : q.length = la := by simpa using lq
  refine TaggedProvers.sendP hd fun w cw => FR.resid (by rw [add_v, smul_v, M_v, cw 0 one_pos, u]; simp [ip, mle, CharTwo.add_self_eq_zero]) (FR.bind (qtree_fr hd _ _ _ _ z ?_) ?_)
  · rw [M_v, cw 0 one_pos, mle]; unfold Mw
    rw [folds_sum, mle_eq (List.ofFn c.2), ip, List.length_ofFn]
    refine sum_congr rfl fun J m => ?_
    rw [mul_assoc, ← mle, ← leaf_prod l lq, pt_eq]
    refine congrArg _ (prod_congr rfl fun w n => ?_)
    rw [trunc, if_pos (by have := mem_range.mp m; have := Nat.mul_le_mul_left (2 ^ (P.ln + lb)) (Nat.le_of_lt_succ (mem_range.mp n)); rw [pow_add 2 _ 4]; omega), (dm (mem_range.mp m) w).2, xw, brev_brev (mem_range.mp n),
      pow_add, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
  rintro _ ⟨t, v⟩ ⟨rfl, lt, tv⟩
  rw [List.length_ofFn] at lt
  refine FR.ret fun k _ => ?_
  split_ifs <;> refine ⟨rfl, ?_⟩
  · rw [tru_E V e (by simp), e0]; exact cg _ _ _ fun J m => by rw [(h J (by simpa using m)).1]
  · rw [tru_E V e (by simp), e1, List.length_ofFn, cg _ _ (fun J => (P.anc V a lb la T J).1 + c.1 * (P.anc V a lb la T J).2) fun J m => by rw [(h J (by simpa using m)).2], M_v, cy 0 one_pos]
    simp only [add_zero, Mw, anc, mle_eq, ip, List.length_ofFn, List.length_map, List.length_range, mul_sum, Prod.smul_mk, smul_eq_mul, ← sum_add_distrib]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · rw [add_v, c_v, tv, cg _ (trunc _ _) _ fun J m => if_pos (lt ▸ m), tru_X V e lt fun w => kc la q (brev 4 w)]
    linear_combination (mle (t.drop (P.ln + lb)) fun w => kc la q (brev 4 w)) * two0 (K := K)
end Slot
namespace ReferenceVerifier
open WeightExact Fmt
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- decidable: four blocks below the program, the mask block inside the code, at most 192 pads in the row P, the slot of ra rb = rc -/
def lzOK (f : Fmt) (k p0 : ℕ) : Prop := 4 * f.C + f.H < f.nU ∧ 4 ≤ 2 ^ f.gg * shU f ∧ 256 * bmT f + 256 ≤ k ∧ 68 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu ≤ 192 ∧ p0 < 2 ^ f.sp
instance (f k p0) : Decidable (lzOK f k p0) := by unfold lzOK; infer_instance
/-- the loader's nU and the length rule of the shape give lzOK for every g ≤ 6 (at C 14, H 27, sp 20, nu 29) -/
theorem lz_rule {k p0} (a : f.nU = 4 * f.C + f.H + 3 >>> f.gg + 2) (b : 256 * ((4 * f.C + f.H + (3 >>> f.gg + 1)) * 2 ^ f.gg + 1) ≤ k) (d : f.gg ≤ 6 ∧ f.sp ≤ 20 ∧ lg f.nu ≤ 7 ∧ p0 < 2 ^ f.sp) : lzOK f k p0 := by
  unfold lzOK shU bmT; rw [a]; obtain ⟨e, -⟩ := id d
  generalize f.gg = g at *; interval_cases g <;> simp only [Nat.reduceShiftRight, Nat.reducePow] at * <;> omega
theorem blk_in' {a al U} (w : 4 ≤ 2 ^ f.gg * shU f) (x : a < 512) (y : al < 2 ^ f.gg) (z : U + shU f + 1 ≤ f.nU - 1) : 2048 ≤ blk f.gg a al U + shO f ∧ blk f.gg a al U + shO f < 512 * bmT f := by
  have := Nat.mul_le_mul_left (2 ^ f.gg) z; unfold blk shO bmT; rw [mul_add, mul_add] at this; rw [mul_assoc 512]; omega
theorem lz (h : GoodT f P TB D 4 q u r p v s) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {Y : Pre Q Cell} (hY : Y.r = 5) : (mkL c f P D).TZ (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))) Y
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
    simp only [mkL, mkT, plL, fiP, Nat.mod_add_div, Option.map_eq_some_iff] at e
    obtain ⟨_, w, rfl⟩ := e
    split_ifs at w with d; cases w
    have := (brev_lt (ns i) n).trans_le (Nat.pow_le_pow_right two_pos (ns_le i))
    generalize eN _ _ = E at *
    have := blk_in' k0 (a := brev 3 (tau (3 + f.NT) I % 8) + 8 * brev 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6))) (by
      have := brev_lt 3 (tau (3 + f.NT) I % 8); have := brev_lt 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6)); omega) (Nat.mod_lt E (Nat.two_pow_pos _)) (U := 4 * (E / 2 ^ f.gg) + brev (ns i) n) (by unfold shU; omega)
    omega
  · simp only [mkL, mkT]; refine push_nil fun a e => ?_
    have := Option.some.inj e; unfold blk at this; omega
  · show ug u < 64; have := brev_lt 3 (u / 32 % 8); have := brev_lt 3 (u % 8); unfold ug; omega
  · simp only [mkL, mkT] at l ⊢; exact ⟨by omega, fun _ _ => by omega⟩
  · show 26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu = 4 + (3 * f.gg + (3 * f.sp + (2 + 2 * (10 + lg f.nu)))); omega
  · simp only [mkL, mkT]; omega
  · show p.k ≤ 2 ^ (8 + 2 + (p.nv - 10)); rw [e']; exact (l.2.2.2.1.fit m).2.2.2.2.1
  · show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega
  · exact le_trans (by rw [hY]; rfl) (le_max_right f.sp 19)
  · show a < p.k; omega
/-- the top with fixed runs: two sets of batches, anchors and indices for one list and table give every view one probability, against every strategy -/
theorem hideL (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) :
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i : Fin (f.gg + lb) => w i)
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).mlift (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let V := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.prover N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    ∀ W W', Z.Bd N dX Rel Y x (fix Q 32) p0 W → Z.Bd N dX Rel Y x (fix Q 32) p0 W' → ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V St W' ω = some y :=
  fun _ _ B B' St w => MkG.hide (lz dK un h m k rfl) ⟨mkL_ok dK h y m _ L T, fun _ ρ z R => Slot.preL_fr hd (by show f.sp = _; omega) y.2.1
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (f.gg + j) (Nat.add_lt_add_left l _) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preL_tg, Slot.preL_sy⟩ hd B B' St w
#print axioms hideL
end ReferenceVerifier
end TowerProofs

import SailX86.MasksPop
import SailX86.PBase
import SailX86.BTest
import SailX86.ArVal
/-! # Compression of the chosen elements -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
theorem pop_mod (n i x : Nat) : popAux n (x % 2 ^ i) = popAux (min n i) x := by
  induction n generalizing x i with
  | zero => rw [Nat.zero_min]; rfl
  | succ n ih =>
    cases i with
    | zero => have := popAux_le (n + 1) 0 0 (by decide); simp only [Nat.pow_zero, Nat.mod_one, Nat.min_zero, popAux] at *; omega
    | succ i => rw [Nat.succ_min_succ, popAux, popAux, ← ih, Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
theorem pop_succ (i x : Nat) : popAux (i + 1) x = popAux i x + (x.testBit i).toNat := by
  induction i generalizing x with
  | zero => rw [Nat.testBit_zero]; simp only [popAux]; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e]
  | succ i ih => rw [popAux, ih, Nat.testBit_succ, ← Nat.add_assoc]; rfl
theorem pop_le (i x : Nat) : popAux i x ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [pop_succ]; have := Bool.toNat_le (x.testBit i); omega
theorem pdep_zero (n m : Nat) : pdepAux n 0 m = 0 := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [pdepAux]; split <;> simp [ih]
/-- the place of the set bit number j -/
theorem pdep_pow (n j m : Nat) : if j < popAux n m then ∃ t < n, m.testBit t ∧ popAux t m = j ∧ pdepAux n (2 ^ j) m = 2 ^ t else pdepAux n (2 ^ j) m = 0 := by
  induction n generalizing j m with
  | zero => rfl
  | succ n ih =>
    rw [popAux, pdepAux]
    have up (t) (a : t < n) (b : (m / 2).testBit t) : t + 1 < n + 1 ∧ m.testBit (t + 1) := ⟨by omega, by rwa [Nat.testBit_succ]⟩
    by_cases e : m % 2 = 1
    · rw [if_pos e, e]
      cases j with
      | zero => rw [if_pos (by omega)]; exact ⟨0, by omega, by simp [e], rfl, by simp [pdep_zero]⟩
      | succ j =>
        have := ih j (m / 2)
        rw [Nat.pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < 2)]
        split at this
        · obtain ⟨t, a, b, c, d⟩ := this
          rw [if_pos (by omega)]; exact ⟨t + 1, (up t a b).1, (up t a b).2, by rw [popAux]; omega, by rw [d, Nat.pow_succ]; omega⟩
        · rw [if_neg (by omega), this]
    · have := ih j (m / 2)
      rw [if_neg e, show m % 2 = 0 by omega, Nat.zero_add]
      split at this
      · obtain ⟨t, a, b, c, d⟩ := this
        rw [if_pos ‹_›]; exact ⟨t + 1, (up t a b).1, (up t a b).2, by rw [popAux]; omega, by rw [d, Nat.pow_succ]; omega⟩
      · rw [if_neg ‹_›, this]
theorem tz_pow (n t : Nat) (h : t < n) : tzAux n (2 ^ t) = t := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t => rw [tzAux, Nat.pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < 2), ih t (by omega), if_neg (by omega)]; omega

theorem popmask_spec (k : W) (i : Nat) (h : i ≤ 64) (σ) : popcount_mask k (i : Int) σ = .ok (popAux i k.toNat : Nat) σ := by
  have e : ∀ i ≤ 64, (BitVec.subInt (1#64 <<< i) 1).toNat = 2 ^ i - 1 := by decide +kernel
  refine WP.eq ?_
  have v : popAux 64 (k &&& BitVec.subInt (1#64 <<< i) 1).toNat = popAux i k.toNat := by rw [BitVec.toNat_and, e i h, Nat.and_two_pow_sub_one_eq_mod, pop_mod, Nat.min_eq_right h]
  rw [← v]; clear v e
  sail_run until [popcount]
  refine .of_eq (popcount_spec _ (by omega)) ?_
  sail_run
  with_reducible exact ⟨rfl, rfl⟩
/-- the result of Sail's loop after c rounds -/
def compressed (w c : Nat) (x : BitVec n) (k : W) : BitVec n :=
  (List.range c).foldl (fun r t => r ||| (if k.getLsbD t then x.extractLsb' (t * w) w else 0#w).setWidth n <<< (popAux t k.toNat * w)) 0#n
theorem compress_spec {n : Nat} (w : Nat) (x : BitVec n) (k : W) (σ) (l : n / w ≤ 64) : packed_compress w x k σ = .ok (compressed w (n / w) x k) σ := by
  refine WP.eq ?_
  sail_run
  rw [show (Int.tdiv n w - 1 + 1 - 0).toNat = n / w from count_nat _]
  refine WP.rounds (fun j r τ => τ = σ ∧ r = compressed w j x k) _ 0 ⟨rfl, rfl⟩ ?_ ?_
  · rintro j _ τ hj ⟨rfl, rfl⟩
    sail_run [Int.zero_add] using [popmask_spec k j (by omega)]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [compressed, compressed, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have a : Sail.BitVec.extractLsb k ((0 : Int) + j).toNat ((0 : Int) + j).toNat = (k.extractLsb' j 1).cast (by omega) := by
      ext i hi; simp [Sail.BitVec.extractLsb, BitVec.extractLsb, ← BitVec.getLsbD_eq_getElem, hi, show i < 1 by omega]
    have b : get_slice_int w (x.toNat : Int) ((j : Int) * w).toNat = x.extractLsb' (j * w) w := by
      rw [← Int.natCast_mul, Int.toNat_natCast]
      ext i hi; simp only [get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
      rw [decide_eq_true (by omega)]; rfl
    rw [a, b, ← Int.natCast_mul, Int.toNat_natCast]; congr 3
    rw [show ∀ (y : BitVec 1) {m} (e : 1 = m), (y.cast e).signExtend w = y.signExtend w from fun _ _ e => by subst e; rfl]
    rcases bv1 (k.extractLsb' j 1) with c | c <;> rw [c]
    · rw [if_neg (by rw [← access_lsb, c]; decide), (ar_sext1 w).2, BitVec.and_zero]
    · rw [if_pos (by rw [← access_lsb, c]), (ar_sext1 w).1, BitVec.and_allOnes]
  · rintro _ _ ⟨rfl, rfl⟩; sail_run; sail_rfl
theorem packed_el {n w N : Nat} (x : BitVec n) (k : W) (e : N * w = n) (c : Nat) (hc : c ≤ N) (j : Nat) (hj : j < N) :
    (popAux c k.toNat ≤ j → (compressed w c x k).extractLsb' (j * w) w = 0#w) ∧
    ∀ t < c, k.getLsbD t → popAux t k.toNat = j → (compressed w c x k).extractLsb' (j * w) w = x.extractLsb' (t * w) w := by
  induction c with
  | zero => exact ⟨fun _ => by simp [compressed], nofun⟩
  | succ c ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have s : (compressed w (c + 1) x k).extractLsb' (j * w) w = (compressed w c x k).extractLsb' (j * w) w ||| if k.getLsbD c ∧ popAux c k.toNat = j then x.extractLsb' (c * w) w else 0#w := by
      rw [compressed, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← compressed, BitVec.extractLsb'_or]; congr 1
      have lt : (j + 1) * w ≤ n := e ▸ Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul] at lt
      generalize x.extractLsb' (c * w) w = y; generalize popAux c k.toNat = q
      ext i hi
      cases k.getLsbD c; · simp
      simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, if_true, true_and, hi, show j * w + i < n by omega, decide_true, Bool.true_and]
      rcases Nat.lt_trichotomy q j with o | rfl | o
      · have : (q + 1) * w ≤ j * w := Nat.mul_le_mul_right _ o
        rw [Nat.add_mul] at this
        rw [if_neg (by omega), BitVec.getLsbD_of_ge y _ (by omega)]; simp
      · simp [show i < n by omega]
      · have : (j + 1) * w ≤ q * w := Nat.mul_le_mul_right _ o
        rw [Nat.add_mul] at this
        rw [if_neg (by omega), decide_eq_true (by omega : j * w + i < q * w)]; simp
    have p := pop_succ c k.toNat
    have mono (t) (ht : t < c) (hk : k.getLsbD t) : popAux t k.toNat < popAux c k.toNat := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ht
      clear ih a b s p hc ht
      induction d with
      | zero => rw [pop_succ, show k.toNat.testBit t = true from hk]; simp
      | succ d ih => rw [← Nat.add_assoc, pop_succ]; omega
    rw [s]
    refine ⟨fun h => ?_, fun t ht hk hp => ?_⟩
    · rw [a (by omega), if_neg, BitVec.or_self]
      rintro ⟨u, v⟩; rw [show k.toNat.testBit c = true from u] at p; simp at p; omega
    · by_cases o : t = c
      · subst o; rw [a (by omega), if_pos ⟨hk, hp⟩, BitVec.zero_or]
      · have := mono t (by omega) hk
        rw [b t (by omega) hk hp, if_neg (by omega), BitVec.or_zero]
@[sail_spec] theorem cmask_spec {pfx : Prefixes} {N : Nat} (h : Total σ) (a : pfx.evex_aaa < 8) (l : N ≤ 64) :
    evex_compress_wmask pfx N σ = .ok ⟨BitVec.allOnes N >>> (N - popAux N (kmask σ pfx.evex_aaa).toNat), pfx.evex_z⟩ σ := by
  have := pop_le N (kmask σ pfx.evex_aaa).toNat
  refine WP.eq ?_
  sail_run using [popmask_spec _ N l]
  refine ⟨?_, rfl⟩; congr 2; omega
theorem pick_at {y : BitVec M} {w len q : Nat} (hw : w = 8 ∧ 4 ≤ len ∨ w = 16 ∧ 3 ≤ len ∨ w = 32 ∧ 2 ≤ len) (l : len ≤ 6) (ht : ∀ i, i * 64 < w * 2 ^ len → (t.getD i (.c 0)).eval reg ld = y.extractLsb' (i * 64) 64)
    (hx : (x.eval sym nx reg ld).toNat = q) (hq : q < 2 ^ len) : ((Vec.pick t w x 0 len).eval sym nx reg ld).setWidth w = y.extractLsb' (q * w) w := by
  rcases (by omega : len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 ∨ len = 6) with rfl | rfl | rfl | rfl | rfl <;> rcases hw with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> (try omega)
  all_goals
    simp (disch := omega) only [Vec.pick, Nat.reduceEqDiff, if_false, Nat.reduceDiv, show Nat.log2 2 = 1 by decide, show Nat.log2 4 = 2 by decide, show Nat.log2 8 = 3 by decide, show Nat.log2 16 = 4 by decide,
      show Nat.log2 32 = 5 by decide, Nat.reduceSub, Nat.reduceAdd, ours, eval_sel, nat_ext, Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [ht _ (by omega), if_pos (by omega)]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    rw [decide_eq_true hi, decide_eq_true (by omega : i < 64), decide_eq_true (by omega)]; simp only [Bool.true_and]; congr 1; omega
theorem op_pdep : Op.eval .pdep a b c = BitVec.ofNat 64 (pdepAux 64 a.toNat b.toNat) := rfl
theorem op_tz : Op.eval .tzcnt a b c = BitVec.ofNat 64 (tzAux 64 a.toNat) := rfl
attribute [local irreducible] popAux pdepAux tzAux
/-- The registers after the compression of the elements of w bits of register a into d -/
theorem Regs.compress {n w N len c d a k : Nat} {z : BitVec 1} {y : BitVec 512} (R0 : Regs reg σ) (R : Regs reg τ) (hd : d < 32) (ha : a < 32) (hk : k < 8) (k0 : k ≠ 0) (hn : isVl n) (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (hN : N = n / w) (hl : len = N.log2) (hc : c = n / 64) (hy : y = (apply_writemask (⟨BitVec.allOnes N >>> (N - popAux N (kmask σ k).toNat), z⟩ : Writemask N) (compressed w N ((Z σ a).setWidth n) (kmask σ k)) ((Z σ d).setWidth n)).setWidth 512) :
    Regs (setAll reg ((Vec.setLanes d c (Vec.pack w fun j => E.mux (E.op2 .pdep (.nat (2 ^ j)) ((Vec.kreg k).trunc N))
      (Vec.pick (Vec.table (.v a n) c) w (.op1 .tzcnt (E.op2 .pdep (.nat (2 ^ j)) ((Vec.kreg k).trunc N))) 0 len) (if z = 1#1 then Vec.zero else Vec.el (.v d n) w j))).map
      fun p => (p.1, p.2.eval sym nx reg ld))) (SailX86.setZ τ d y) := by
  subst hc
  have b : N * w = n ∧ 0 < w ∧ w ≤ 64 ∧ 0 < N ∧ N ≤ 64 ∧ 2 ^ len = N ∧ len ≤ 6 ∧ (w = 8 ∧ 4 ≤ len ∨ w = 16 ∧ 3 ≤ len ∨ w = 32 ∧ 2 ≤ len) ∧ n ≤ 512 := by
    subst hN hl; rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have es : isEsize w := by unfold isEsize; omega
  refine R.vec hd hn es hy rfl fun j hj => ?_
  rw [mask_eq' b1 b2 b4, slice_lanes hj]
  rw [← hN] at hj
  have l : j * w + w ≤ n := by have : (j + 1) * w ≤ N * w := Nat.mul_le_mul_right _ hj; rw [Nat.add_mul] at this; omega
  have m : ((Vec.kreg k).trunc N).eval sym nx reg ld = BitVec.ofNat 64 ((K σ k).toNat % 2 ^ N) := by
    rw [eval_trunc b5, Vec.kreg, eval_reg, R0.k _ hk]; apply BitVec.eq_of_toNat_eq; simp [tr]
  have p2 : 2 ^ N ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) b5
  have pl : (E.op2 .pdep (.nat (2 ^ j)) ((Vec.kreg k).trunc N)).eval sym nx reg ld = BitVec.ofNat 64 (pdepAux 64 (2 ^ j) ((K σ k).toNat % 2 ^ N)) := by
    rw [eval_op2, m, eval_nat, op_pdep, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos N)) p2)]
  have pd := pdep_pow 64 j ((K σ k).toNat % 2 ^ N)
  have pe := packed_el ((Z σ a).setWidth n) (K σ k) b1 N (Nat.le_refl _) j hj
  have le := pop_le N (K σ k).toNat
  rw [pop_mod, Nat.min_eq_right b5] at pd
  simp only [kmask, k0, if_false, eval_mux, pl, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  split at pd
  · obtain ⟨t, t1, t2, t3, t4⟩ := pd
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at t2
    rw [pop_mod, Nat.min_eq_left (by omega)] at t3
    have t5 : 2 ^ t < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) t1
    rw [t4, if_neg (fun e => by have := congrArg BitVec.toNat e; have := Nat.two_pow_pos t; simp [Nat.mod_eq_of_lt t5] at *), if_pos (by simp; omega), pe.2 t t2.1 t2.2 t3]
    refine pick_at b8 b7 (fun i hi => ?_) ?_ (by omega)
    · have : w * 2 ^ len = n := by rw [b6, Nat.mul_comm, b1]
      have : n % 64 = 0 := by rcases hn with rfl | rfl | rfl <;> rfl
      rw [eval_table (sym := sym) (nx := nx) _ (by omega), Holds.vreg R0 ha (.inr (.inr (.inr rfl))) hn i (by omega), BitVec.setWidth_eq]
    · rw [eval_op1, pl, t4, op_tz, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt t5, tz_pow _ _ t1]; omega
  · rw [pd, if_pos (show BitVec.ofNat 64 0 = 0 from rfl), decide_eq_false (show ¬ N - popAux N (K σ k).toNat + j < N by omega), if_neg Bool.false_ne_true]
    rcases bv1 z with rfl | rfl
    · rw [if_neg (by decide), if_neg (by decide), Holds.vreg R0 hd es hn j l]; simp [b3]
    · simp [Vec.zero, ours]
set_option hygiene false in
macro "compress_form " w:num : tactic => `(tactic| (
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  reg_rm
  dsimp only at hl
  open_exec
  have a0 : aaa ≠ 0 := by rintro rfl; cases h1
  rcases evex_ll ok with rfl | rfl | rfl
  all_goals
    rw [sem_vI] at h1; dsimp only [semRedV] at h1
    simp only [vI, Vec.compress, EH.op2, EH.vl, if_true, a0, Vec.same, List.all_cons, List.all_nil, reg5_lt, decide_true, beq_self_eq_true, Bool.and_true, Bool.true_or, Bool.or_true, Bool.not_true, Bool.false_eq_true,
      or_self, if_false, Option.some.injEq, Nat.reducePow, Nat.reduceMul, Nat.reduceDiv, Nat.reduceBEq, beq_iff_eq] at h1
    subst h1
    simp only [out, touch, addrOf, loaded, List.map_nil, List.append_nil] at A ⊢
    refine evex_spec H hs code p F ok ?_
    sail_run [p, hc.long, md, evex_elem, evex_elem_bw] using [compress_spec $w]
    post_plain
    simp only [set_Z, kmask_set]
    exact Regs.compress hr (by sail_inv) (reg5_lt ..) (reg5_lt ..) ha8 a0 (by simp [isVl]) (by simp) rfl rfl rfl (by simp only [BitVec.setWidth_eq, BitVec.reduceAllOnes])))
theorem eCompressb (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w == false && h.op == 0x63#8 && (h.rm bs h.full).isReg && bs.length == (h.rm bs h.full).fin && evexOk [.avx512, .vbmi2] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512, .vbmi2] (vI .vpcompressb [h.op2 (h.rm bs h.full) h.vl, .v (h.reg bs) h.vl] h.aaa (h.z == 1#1)) := by
  compress_form 8
theorem eCompressw (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w == true && h.op == 0x63#8 && (h.rm bs h.full).isReg && bs.length == (h.rm bs h.full).fin && evexOk [.avx512, .vbmi2] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512, .vbmi2] (vI .vpcompressw [h.op2 (h.rm bs h.full) h.vl, .v (h.reg bs) h.vl] h.aaa (h.z == 1#1)) := by
  compress_form 16
theorem eCompressd (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w == false && h.op == 0x8b#8 && (h.rm bs h.full).isReg && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpcompressd [h.op2 (h.rm bs h.full) h.vl, .v (h.reg bs) h.vl] h.aaa (h.z == 1#1)) := by
  compress_form 32

end SailX86

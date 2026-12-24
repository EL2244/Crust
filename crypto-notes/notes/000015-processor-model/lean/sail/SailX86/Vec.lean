import SailX86.Flags
/-! # Vectors: elements, masks, operands -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
/-- A loop of Sail's that builds a value -/
theorem id_range {β : Type} (lo hi : Int) (b : β) (f : Int → β → β) :
    (forIn (m := Id) ({ start := lo, stop := hi, step := 1, step_pos := by decide } : IntRange) b fun i r => pure (.yield (f i r))) =
      (List.range (hi + 1 - lo).toNat).foldl (fun r (j : Nat) => f (lo + j) r) b := by
  have go (range : IntRange) (h1 : range.step = 1) (n : Nat) (b : β) (i : Int) (hs) (hn : (range.stop + 1 - i).toNat = n) (hi : range.start ≤ i) :
      IntRange.forIn'.loop (m := Id) range (fun i _ r => pure (.yield (f i r))) b i hs = (List.range n).foldl (fun r (j : Nat) => f (i + j) r) b := by
    induction n generalizing b i with
    | zero => rw [IntRange.forIn'.loop, dif_neg]; rfl; simp [Membership.mem, h1]; omega
    | succ n ih =>
      rw [IntRange.forIn'.loop, dif_pos (by simp [Membership.mem, h1]; omega), List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      refine (ih _ _ _ (by omega) (by omega)).trans ?_
      simp only [h1, Int.natCast_zero, Int.add_zero]; congr 1; funext r j; congr 1; simp; omega
  exact go _ rfl _ b lo (by simp) rfl (Int.le_refl _)
theorem update_any (q : BitVec n) (v : BitVec (hi - lo + 1)) (h : hi - lo + 1 = k) : Sail.BitVec.updateSubrange q hi lo v = BitVec.updateSubrange' q lo k (v.setWidth k) := by
  subst h; simp [Sail.BitVec.updateSubrange]

/-- the vector of n bits whose elements of k bits are g 0, g 1, .. -/
def lanes (n k : Nat) (g : Nat → BitVec k) : BitVec n := (List.range (n / k)).foldl (fun r j => BitVec.updateSubrange' r (j * k) k (g j)) 0#n
theorem fold_slice {N k : Nat} (g : Nat → BitVec k) (z : BitVec N) (n : Nat) (hn : n * k ≤ N) (l : Nat) (hl : l < n) :
    ((List.range n).foldl (fun r j => BitVec.updateSubrange' r (j * k) k (g j)) z).extractLsb' (l * k) k = g l := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_mul] at hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases e : l = n
    · subst e; exact slice_update_same _ _ (by omega)
    · have : (l + 1) * k ≤ n * k := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      rw [slice_update_other _ _ (by omega)]; exact ih (by omega) (by omega)
theorem slice_lanes {g : Nat → BitVec k} (h : j < n / k) : (lanes n k g).extractLsb' (j * k) k = g j := fold_slice g _ _ (Nat.div_mul_le_self ..) j h
theorem fold_congr {β : Type} {f g : β → Nat → β} (n : Nat) (b : β) (h : ∀ r j, j < n → f r j = g r j) : (List.range n).foldl f b = (List.range n).foldl g b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rw [ih fun r j l => h r j (by omega), h _ _ (by omega)]
/-- A pure loop over the elements: after unfold and simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind] -/
theorem id_lanes {n k : Nat} {hi : Int} {f : Int → BitVec n → BitVec n} (g : Nat → BitVec k) (c : (hi + 1 - 0).toNat = n / k) (h : ∀ r (j : Nat), j < n / k → f j r = BitVec.updateSubrange' r (j * k) k (g j)) :
    (forIn (m := Id) ({ start := 0, stop := hi, step := 1, step_pos := by decide } : IntRange) (0#n) fun i r => pure (.yield (f i r))) = lanes n k g := by
  rw [id_range, c]; exact fold_congr _ _ fun r j l => by rw [Int.zero_add]; exact h r j l
/-- A loop in the monad over the elements -/
theorem WP.lanes {n k : Nat} {body : Int → BitVec n → SailM (ForInStep (BitVec n))} {Q : BitVec n → St → Prop} (g : Nat → BitVec k) (c : cnt = n / k)
    (h : ∀ r (j : Nat), j < n / k → WP (body j r) σ (fun x τ => x = .yield (BitVec.updateSubrange' r (j * k) k (g j)) ∧ τ = σ) never) (q : Q (lanes n k g) σ) :
    WP (SailX86.rounds body cnt 0 0#n) σ Q F := by
  subst c
  refine WP.rounds (fun j v τ => τ = σ ∧ v = (List.range j).foldl (fun r j => BitVec.updateSubrange' r (j * k) k (g j)) 0#n) _ 0 ⟨rfl, rfl⟩ ?_ ?_
  · rintro j b τ hj ⟨rfl, rfl⟩
    rw [Int.zero_add]
    refine (h _ j hj).mono ?_
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl, by simp [List.range_succ]⟩
  · rintro v τ ⟨rfl, rfl⟩; exact q
theorem tdiv_nat (a b : Nat) : Int.tdiv a b = (a / b : Nat) := rfl
theorem count_nat (a : Nat) : ((a : Int) - 1 + 1 - 0).toNat = a := by omega
theorem update_elem (r : BitVec n) {k j : Nat} (k0 : 0 < k) (v : BitVec k) {hi lo : Int} (a : lo = j * k) (b : hi = j * k + k - 1) :
    Sail.BitVec.updateSubrange r hi.toNat lo.toNat (v.setWidth _) = BitVec.updateSubrange' r (j * k) k v := by
  have : lo.toNat = j * k := by rw [a, ← Int.natCast_mul, Int.toNat_natCast]
  have : hi.toNat = j * k + k - 1 := by rw [b, ← Int.natCast_mul]; omega
  rw [update_sym _ _ (by omega), ‹lo.toNat = _›]
@[sail_simp] theorem velem_eq (x : BitVec n) {k j : Nat} (k0 : 0 < k) : velem_nat k x j = x.extractLsb' (j * k) k := by
  ext i hi; simp [velem_nat, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.shiftr, ← BitVec.getLsbD_eq_getElem, hi, show ((j : Int) * k).toNat = j * k from rfl, show i < k - 1 + 1 by omega]
theorem binop_spec (op) (k : Nat) (f : BitVec k → BitVec k → BitVec k) (h : ∀ x y σ, packed_elem_op op x y σ = .ok (f x y) σ) (n : Nat) (a b : BitVec n) (σ) (k0 : 0 < k) :
    packed_binop op k a b σ = .ok (lanes n k fun j => f (a.extractLsb' (j * k) k) (b.extractLsb' (j * k) k)) σ := by
  refine WP.eq ?_
  sail_run
  refine WP.lanes (k := k) _ (count_nat _) (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run using [h]
  exact ⟨congrArg _ (update_elem r k0 _ rfl rfl), rfl⟩
theorem broadcast_eq {n k : Nat} (v : BitVec k) (k0 : 0 < k) : broadcast (vl := n) v = lanes n k fun _ => v := by
  unfold broadcast
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  exact id_lanes _ (count_nat _) fun r j _ => update_elem r k0 _ rfl rfl
theorem mask_eq' {vl k nm : Nat} (e : nm * k = vl) (k0 : 0 < k) (n0 : 0 < nm) (wm : Writemask nm) (r o : BitVec vl) :
    apply_writemask wm r o = lanes vl k fun l => if wm.bits.getLsbD l then r.extractLsb' (l * k) k else if wm.zeroing = 1#1 then 0#k else o.extractLsb' (l * k) k := by
  subst e
  unfold apply_writemask
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  have d : nm * k / k = nm := Nat.mul_div_cancel _ k0
  have e2 : Int.tdiv (Sail.BitVec.length r) (Sail.BitVec.length wm.bits) = k := by simp only [Sail.BitVec.length, tdiv_nat, Nat.mul_div_cancel_left _ n0]
  refine id_lanes _ (by simp only [Sail.BitVec.length, d]; omega) fun q j hj => ?_
  have e3 : ((j : Int) * Int.tdiv (Sail.BitVec.length r) (Sail.BitVec.length wm.bits)).toNat = j * k := by rw [e2, ← Int.natCast_mul, Int.toNat_natCast]
  have e4 : ((j : Int) * Int.tdiv (Sail.BitVec.length r) (Sail.BitVec.length wm.bits) + Int.tdiv (Sail.BitVec.length r) (Sail.BitVec.length wm.bits) - 1).toNat = j * k + k - 1 := by
    rw [e2, ← Int.natCast_mul]; omega
  rw [update_any (k := k) _ _ (by rw [e3, e4]; omega)]
  refine (congrArg (fun x => BitVec.updateSubrange' q x k _) e3).trans (congrArg _ ?_)
  ext i hi
  have a : BitVec.access wm.bits (j : Int).toNat = if wm.bits.getLsbD j then 1#1 else 0#1 := by
    rw [access_eq, Int.toNat_natCast]; ext i hi; obtain rfl : i = 0 := by omega
    cases h : wm.bits.getLsbD j <;> simp [← BitVec.getLsbD_eq_getElem, h]
  have s1 (n) : (1#1).signExtend n = BitVec.allOnes n := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi]
  have s0 (n) : (0#1).signExtend n = 0#n := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend]
  have lt : j * k + i < nm * k := by
    have : (j + 1) * k ≤ nm * k := Nat.mul_le_mul_right _ (by rw [d] at hj; omega)
    rw [Nat.add_mul] at this; omega
  rw [a]
  rcases bv1 wm.zeroing with z | z <;> cases wm.bits.getLsbD j <;>
    simp only [blend, z, sign_extend, Sail.BitVec.signExtend, compl_eq, show ~~~0#1 = 1#1 from rfl, show ~~~1#1 = 0#1 from rfl, s1, s0, Sail.BitVec.extractLsb, BitVec.extractLsb, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, Bool.false_eq_true, if_true, if_false, seval] <;>
    rw [e3, e4] <;> simp [Sail.BitVec.length, hi, lt, show i < j * k + k - 1 - j * k + 1 by omega]

@[sail_spec] theorem evexWrite {vl nm : Nat} {wm : Writemask nm} {r : BitVec vl} (h : Total σ) (l : 0 < vl ∧ vl ≤ 512) :
    evex_write d wm r σ = .ok () (setZ σ d ((apply_writemask wm r ((Z σ d).setWidth vl)).setWidth 512)) := WP.eq (by
  sail_run
  refine ⟨rfl, ?_⟩; unfold setZ Z; congr 4
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.length])
@[sail_spec] theorem bcastReg {vl : Nat} (h : Total σ) (l : 0 < vl) : evex_bcast_src (vl := vl) (.XRM_reg n) pfx eb σ = .ok ((Z σ n).setWidth vl) σ := WP.eq (by
  sail_run
  refine ⟨?_, rfl⟩; unfold Z
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, Sail.BitVec.extractLsb, BitVec.extractLsb])
@[sail_spec] theorem writeSimd {vl d : Nat} {v : BitVec vl} (h : Total σ) (e : vl = 128 ∨ vl = 256 ∨ vl = 512) (hd : d < 32) : write_simd d v σ = .ok () (setZ σ d (v.setWidth 512)) := WP.eq (by
  rcases e with rfl | rfl | rfl <;> sail_run <;> refine ⟨rfl, ?_⟩ <;> simp only [setZ, set_set, vectorUpdate, sail_simp, seval]
  all_goals
    congr 1; simp only [Vector.set!_eq_setIfInBounds, Vector.setIfInBounds_setIfInBounds, getElem!_pos, hd, Vector.getElem_setIfInBounds_self]; congr 1
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_setWidth, hi, BitVec.getLsbD_zero]; have := BitVec.getLsbD_of_ge v i; grind)
/-- the mask of aaa: k0 stands for all ones -/
def kmask (σ : St) (a : Nat) : W := if a = 0 then BitVec.allOnes 64 else K σ a
@[sail_spec] theorem kmask_spec {pfx : Prefixes} (h : Total σ) (a : pfx.evex_aaa < 8) : evex_kmask64 pfx σ = .ok (kmask σ pfx.evex_aaa) σ := WP.eq (by
  have : ∀ a < 8, (is_zero (to_bits (l := 3) (a : Nat))).signExtend 64 = if a = 0 then BitVec.allOnes 64 else 0#64 := by decide +kernel
  sail_run [this _ a]; refine ⟨?_, rfl⟩; unfold kmask; split
  · exact BitVec.allOnes_or
  · exact BitVec.zero_or)
@[sail_simp] theorem kmask_set : (∀ v, kmask (set σ decode_pos v) a = kmask σ a) ∧ (∀ v, kmask (set σ rip_rel_pending v) a = kmask σ a) ∧ (∀ v, kmask (set σ rip_rel_disp v) a = kmask σ a) ∧ ∀ v, kmask (set σ __log v) a = kmask σ a := by
  simp only [kmask, set_K, and_self, implies_true]
@[sail_spec] theorem wmask_spec {pfx : Prefixes} {n : Nat} (h : Total σ) (a : pfx.evex_aaa < 8) (n0 : 0 < n) : evex_wmask pfx n σ = .ok ⟨(kmask σ pfx.evex_aaa).setWidth n, pfx.evex_z⟩ σ := WP.eq (by
  sail_run; refine ⟨?_, rfl⟩; congr 1; ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, Sail.BitVec.extractLsb, BitVec.extractLsb, show i < n - 1 + 1 by omega])
theorem Regs.setZ {d k : Nat} {z : BitVec 512} {f : Nat → E} (R : Regs reg σ) (h : d < 32) (e : ∀ l < 8, (if l < k then f l else Vec.zero).eval sym nx r ld = z.extractLsb' (l * 64) 64) :
    Regs (setAll reg ((Vec.setLanes d k f).map fun p => (p.1, p.2.eval sym nx r ld))) (setZ σ d z) := by
  have hr := R
  simp only [Vec.setLanes, List.range, List.range.loop, List.map, ours, -eval_ite, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  regs_fields
  rw [Z_setZ _ _ h hn]; split
  · subst d; rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := loc_omega) only [upd_ne, upd_same]
  · simp (disch := loc_omega) only [upd_ne]; exact R.z _ hn _ hl
theorem eval_vpack {z : BitVec n} (hk : isEsize k) (l : Nat) (h : ∀ j, l * (64 / k) ≤ j → j < (l + 1) * (64 / k) → ((f j).eval sym nx reg ld).setWidth k = z.extractLsb' (j * k) k) :
    (Vec.pack k f l).eval sym nx reg ld = z.extractLsb' (l * 64) 64 := by
  have : Vec.pack k f l = A64.pack k f l := by rcases hk with rfl | rfl | rfl | rfl <;> rfl
  rw [this]; exact eval_pack hk l h
def isVl (n : Nat) : Prop := n = 128 ∨ n = 256 ∨ n = 512
/-- A write of n bits whose elements of k bits are the values of f -/
theorem Regs.vec {n k d c : Nat} {x : BitVec n} {z : BitVec 512} {f : Nat → E} (R : Regs reg σ) (hd : d < 32) (hn : isVl n) (hk : isEsize k) (hz : z = x.setWidth 512) (hc : c = n / 64)
    (h : ∀ j, j < n / k → ((f j).eval sym nx r ld).setWidth k = x.extractLsb' (j * k) k) :
    Regs (setAll reg ((Vec.setLanes d c (Vec.pack k f)).map fun p => (p.1, p.2.eval sym nx r ld))) (SailX86.setZ σ d z) := by
  subst hz hc
  refine R.setZ hd fun l hl => ?_
  split
  · rw [slice_wide _ (by omega)]; exact eval_vpack hk l fun j _ a => h j (by rcases hn with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> omega)
  · ext i hi; simp only [Vec.zero, ours, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge _ _ (show n ≤ l * 64 + i by rcases hn with rfl | rfl | rfl <;> omega)]; simp
/-- The operand o has the value x, read in elements of k bits -/
def Holds (sym : Sym → W) (nx : W) (reg : Loc → W) (ld : Nat → W) (o : Operand) (k : Nat) (x : BitVec n) : Prop :=
  ∀ j, j * k + k ≤ n → (Vec.el o k j).eval sym nx reg ld = (x.extractLsb' (j * k) k).setWidth 64
theorem el_of_lanes {x : BitVec n} (hk : isEsize k) (hn : n % 64 = 0) (h : ∀ l, l * 64 + 64 ≤ n → (Vec.lane o k l).eval sym nx reg ld = x.extractLsb' (l * 64) 64) (e : k = 64 → Vec.lane o 64 = Vec.lane o k) :
    Holds sym nx reg ld o k x := fun j hj => by
  unfold Vec.el
  rcases hk with rfl | rfl | rfl | rfl <;> simp (disch := omega) only [Nat.reduceEqDiff, if_false, if_true, ours, h, slice_slice, BitVec.setWidth_eq] <;> congr 2 <;> omega
theorem Holds.vreg {a m : Nat} (R : Regs reg σ) (ha : a < 32) (hk : isEsize k) (hn : isVl n) : Holds sym nx reg ld (.v a m) k ((Z σ a).setWidth n) :=
  el_of_lanes hk (by rcases hn with rfl | rfl | rfl <;> rfl) (fun l hl => by
    rw [slice_wide _ hl]; exact R.z a ha l (by rcases hn with rfl | rfl | rfl <;> omega)) fun e => e ▸ rfl
theorem Holds.mem {m : MemOp} {mem : Mem} (hb : m.bcast = false) (hk : isEsize k) (hn : n % 64 = 0) (hs : sz = n / 8) : Holds sym nx reg (mem.word a sz) (.mem m) k ((rdMem mem a sz).setWidth n) :=
  el_of_lanes hk hn (fun l hl => by rw [slice_wide _ hl, Nat.mul_comm l]; simp only [Vec.lane, hb, Bool.false_eq_true, if_false, ours]) fun e => e ▸ rfl
theorem Holds.bcast {m : MemOp} {mem : Mem} (hb : m.bcast = true) (hn : isVl n) : Holds sym nx reg (mem.word a 8) (.mem m) 64 (broadcast (vl := n) ((rdMem mem a 8).setWidth 64)) := fun j hj => by
  rw [broadcast_eq _ (by omega), slice_lanes (by omega)]; simp [Vec.el, Vec.lane, hb, ours, slice_zero]
/-- The write under a mask, as vec describes it -/
theorem Regs.masked {n k d c a nm : Nat} {z : BitVec 1} {x o : BitVec n} {y : BitVec 512} {f : Nat → E} (R0 : Regs reg σ) (R : Regs reg τ) (hd : d < 32) (ha : a < 8) (hn : isVl n) (hk : isEsize k)
    (hy : y = (apply_writemask (⟨(kmask σ a).setWidth nm, z⟩ : Writemask nm) x o).setWidth 512) (ho : o = (Z σ d).setWidth n) (hm : nm = n / k) (hc : c = n / 64)
    (h : ∀ j, j < n / k → ((f j).eval sym nx reg ld).setWidth k = x.extractLsb' (j * k) k) :
    Regs (setAll reg ((Vec.setLanes d c (Vec.pack k fun j => if a = 0 then f j else .mux (Vec.kbit a j) (f j) (if z = 1#1 then Vec.zero else Vec.el (.v d n) k j))).map
      fun p => (p.1, p.2.eval sym nx reg ld))) (SailX86.setZ τ d y) := by
  subst hm ho
  have b : n / k * k = n ∧ 0 < k ∧ k ≤ 64 ∧ 0 < n / k ∧ n / k ≤ 64 := by rcases hn with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> decide
  refine R.vec hd hn hk hy hc fun j hj => ?_
  have l : j * k + k ≤ n := by have : (j + 1) * k ≤ n / k * k := Nat.mul_le_mul_right _ hj; rw [Nat.add_mul] at this; omega
  rw [mask_eq' b.1 b.2.1 b.2.2.2.1, slice_lanes hj, ← h j hj]
  have e := Holds.vreg (sym := sym) (nx := nx) (ld := ld) (m := n) R0 hd hk hn j l
  simp only [Vec.kbit, Vec.zero, ours, R0.k _ ha, bit, e, kmask, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases c : a = 0 <;> simp only [c, if_true, if_false, BitVec.getLsbD_allOnes, show j < 64 by omega, decide_true]
  cases (K σ a).getLsbD j <;> rcases bv1 z with rfl | rfl <;> simp [W.ofBool, b.2.2.1]
theorem evex_ll (ok : evexOk fs h mr = true) : h.ll = 0 ∨ h.ll = 1 ∨ h.ll = 2 := by
  simp only [evexOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at ok; obtain ⟨_, _, _, ⟨⟨⟨⟨⟨⟨_, a, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok; omega
theorem evex_bc (ok : evexOk fs ⟨r, x, b, rr, z, w, true, v, ll, aaa, map, pp, op⟩ mr = true) : mr.extractLsb' 6 2 ≠ 3#2 := by
  simp only [evexOk, Bool.and_eq_true, Option.any_eq_true] at ok; obtain ⟨_, _, _, ⟨⟨⟨⟨⟨⟨a, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok; simp at a; exact a.1
set_option allowUnsafeReducibility true in
attribute [irreducible] evexOk vexOk
set_option hygiene false in
/-- lengths, register or memory, broadcast -/
macro "evex_cases" : tactic => `(tactic| (rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> cases bc <;> (try with_reducible exact absurd md (evex_bc ok)) <;>
  try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR))
theorem el_reg {a m j : Nat} (R : Regs reg σ) (ha : a < 32) (hk : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64) (hj : j * k + k ≤ 512) : (Vec.el (.v a m) k j).eval sym nx reg ld = ((Z σ a).extractLsb' (j * k) k).setWidth 64 := by
  simpa using Holds.vreg (n := 512) R ha hk (.inr (.inr rfl)) j hj
theorem el_mem {m : MemOp} {mem : Mem} {j : Nat} (hb : m.bcast = false) (hk : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64) (hj : j * k + k ≤ 512) :
    (Vec.el (.mem m) k j).eval sym nx reg (mem.word a sz) = ((rdMem mem a sz).extractLsb' (j * k) k).setWidth 64 := by
  have := el_of_lanes (sym := sym) (nx := nx) (reg := reg) (ld := mem.word a sz) (o := .mem m) (x := (rdMem mem a sz).setWidth 512) hk rfl
    (fun l hl => by rw [slice_wide _ hl, Nat.mul_comm l]; simp only [Vec.lane, hb, Bool.false_eq_true, if_false, ours]) (fun e => e ▸ rfl) j hj
  rwa [slice_wide _ hj] at this
theorem el_bcast {m : MemOp} {mem : Mem} {j : Nat} (hb : m.bcast = true) : (Vec.el (.mem m) 64 j).eval sym nx reg (mem.word a 8) = (rdMem mem a 8).setWidth 64 := by
  simp [Vec.el, Vec.lane, hb, ours, slice_zero]
theorem slice_bcast {n k j : Nat} (v : BitVec k) (k0 : 0 < k) (h : j < n / k) : (broadcast (vl := n) v).extractLsb' (j * k) k = v := by rw [broadcast_eq _ k0, slice_lanes h]
theorem reg4_lt32 (a b) : reg4 a b < 32 := Nat.lt_trans (reg4_lt a b) (by decide)
/-- Evaluates the elements of the operands -/
macro "elems" " [" R:term "]" : tactic => `(tactic| simp (disch := first | omega | assumption | rfl | exact reg5_lt _ _ _ | exact reg4_lt32 _ _) only
  [ours, el_reg $R, el_mem, el_bcast, slice_bcast, slice_wide, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le])
set_option hygiene false in
/-- Regs after a write of VEX (vec without a mask): the equation of element j is left -/
macro "plain_write" : tactic => `(tactic| (dsimp only; refine Regs.vec ?_ ?_ ?_ ?_ rfl rfl fun j hj => ?_; sail_inv; first | omega | exact reg4_lt32 ..
                                           simp [isVl]; simp [isEsize]))
set_option hygiene false in
/-- Regs after evex_write (ha8 : aaa < 8): the equation of element j is left -/
macro "masked_write" : tactic => `(tactic| (
  simp only [set_Z, kmask_set]
  apply Regs.masked hr (hd := reg5_lt ..) (ha := ha8)
  case hy => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
  case ho => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
  case R => sail_inv
  case hn => simp [isVl]
  case hk => simp [isEsize]
  case hm => rfl
  case hc => rfl
  intro j hj))
syntax "vec_sem" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| vec_sem [$ls,*] $[$l:location]?) => `(tactic| (rw [sem_vI] $[$l]?; dsimp only [semRedV] $[$l]?; simp (disch := omega) only [vI, Vec.same, Vec.bin, Vec.un, Vec.unI, Vec.binI, Vec.vec, Vec.load, Vec.memOf, Vec.map2,
  Vec.map2', Vec.store, Vec.imm8, Rm.vop, EH.op2, List.all_cons, List.all_nil, reg5_lt, show ∀ a b, reg4 a b < 32 from fun a b => Nat.lt_trans (reg4_lt a b) (by decide), Option.map_some, Option.map_none, Option.some.injEq,
  Option.bind_some, Option.getD_none, Option.getD_some, Option.isSome_none, Option.isSome_some, sail_simp, seval, $ls,*] $[$l]?))

end SailX86

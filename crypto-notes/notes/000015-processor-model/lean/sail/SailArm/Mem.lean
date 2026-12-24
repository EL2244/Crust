import SailArm.Alu
/-! # Loads and stores: rules, values, addresses -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

@[sail_spec] theorem gprRead (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read va n (plain .AccessType_GPR true false nt true tc) σ = .ok (rdMem mem va n) (load σ T va n) := memRead_spec (simd := false) h m c hn
@[sail_spec] theorem simdRead (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read va n (plain .AccessType_ASIMD true false nt true tc) σ = .ok (rdMem mem va n) (load σ T va n) := memRead_spec (simd := true) h m c hn
@[sail_spec] theorem gprReadPair (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 8 ∨ n = 16) :
    Mem_read__1 va n (plain .AccessType_GPR true false nt true tc) true σ = .ok (rdMem mem va n) (load σ T va n) := memReadPair_spec (simd := false) h m c hn
@[sail_spec] theorem gprSet {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_set va n (plain .AccessType_GPR false true nt true tc) v σ = .ok () (store σ T va (bytes n v)) := memSet_spec (simd := false) h c hn
@[sail_spec] theorem simdSet {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_set va n (plain .AccessType_ASIMD false true nt true tc) v σ = .ok () (store σ T va (bytes n v)) := memSet_spec (simd := true) h c hn
@[sail_spec] theorem gprSetPair {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 8 ∨ n = 16) :
    Mem_set__1 va n (plain .AccessType_GPR false true nt true tc) true v σ = .ok () (store σ T va (bytes n v)) := memSetPair_spec (simd := false) h c hn
macro_rules | `(tactic| sail_side) => `(tactic| with_reducible first | exact Can.first ‹Can _ _ _ _› _ (by omega) | exact Can.sub ‹Can _ _ _ _› _ _ (by omega))
macro_rules | `(tactic| sail_side) => `(tactic| (simp only [length_bytes]; with_reducible first | assumption | exact Can.first ‹Can _ _ _ _› _ (by omega) | exact Can.sub ‹Can _ _ _ _› _ _ (by omega)))
attribute [sail_simp] plain_ty BitVec.add_zero BitVec.zero_add

/-! ## Values -/

theorem getLsbD_rdMem (m : Mem) (va : W) (n i : Nat) : (rdMem m va n).getLsbD i = (decide (i < n * 8) && (m (va + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  by_cases h : i < n * 8
  · rw [← slice_rdMem m va n (i / 8) (by omega)]; simp [h, Nat.mod_lt, Nat.div_add_mod]
  · simp [h, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]
/-- a part of an access -/
theorem rdMem_sub (m : Mem) (va : W) (N k n : Nat) (h : k + n ≤ N) : rdMem m (va + BitVec.ofNat 64 k) n = (rdMem m va N).extractLsb' (8 * k) (n * 8) := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', getLsbD_rdMem, hi, show 8 * k + i < N * 8 by omega, decide_true, Bool.true_and]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega]
theorem rdMem_first (m : Mem) (va : W) (N n : Nat) (h : n < N) : rdMem m va n = (rdMem m va N).extractLsb' 0 (n * 8) := by
  simpa using rdMem_sub m va N 0 n (by omega)
@[ours] theorem word_eq (m : Mem) (a : W) (n i : Nat) : m.word a n i = (rdMem m a n).extractLsb' (64 * i) 64 := by
  have : m.word a n i = (rdMem m (a + BitVec.ofNat 64 (8 * i)) (min 8 (n - 8 * i))).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp [Mem.word, toNat_rdMem]
  rw [this]; ext j hj
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getLsbD_rdMem, hj, decide_true, Bool.true_and]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (64 * i + j) / 8 = 8 * i + j / 8 by omega, show (64 * i + j) % 8 = j % 8 by omega]
  congr 1; apply decide_eq_decide.2; omega
theorem byteOf_eq (ws : List W) (j : Nat) : byteOf ws j = (ws.getD (j / 8) 0).extractLsb' (8 * (j % 8)) 8 := by
  apply BitVec.eq_of_toNat_eq; simp [byteOf]
@[sail_simp] theorem slice_wide (x : BitVec n) (h : lo + k ≤ m) : (x.setWidth m).extractLsb' lo k = x.extractLsb' lo k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show lo + i < m by omega]
@[sail_simp] theorem wide_slice (x : BitVec n) (h : m ≤ k) : (x.extractLsb' lo k).setWidth m = x.extractLsb' lo m := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < k by omega]
@[sail_simp] theorem slice_app_lo (x : BitVec n) (y : BitVec m) (h : lo + k ≤ m) : @BitVec.extractLsb' (no_index (n + m)) lo k (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) = y.extractLsb' lo k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show lo + i < m by omega]
@[sail_simp] theorem slice_app_hi (x : BitVec n) (y : BitVec m) (h : m ≤ lo) : @BitVec.extractLsb' (no_index (n + m)) lo k (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) = x.extractLsb' (lo - m) k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show ¬ lo + i < m by omega, show lo + i - m = lo - m + i by omega]
/-- two words of 32 bits in one -/
theorem or_shl32 (x y : BitVec 32) : x.setWidth 64 ||| y.setWidth 64 <<< 32 = y +++ x := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; grind
/-- Proves that the bytes that Sail stores are ours. -/
macro "bytes_eq" : tactic => `(tactic| simp (disch := omega) only [bytes, byteOf_eq, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, List.getD_cons_zero,
  List.getD_cons_succ, tr_eq, or_shl32, sail_simp, seval])

/-! ## Addresses -/

theorem orSp_cases (n : BitVec 5) : (n.toNat = 31 ∧ orSp n = 32) ∨ (n.toNat < 31 ∧ orSp n = n.toNat) := by
  have := n.isLt; unfold orSp; split <;> omega
theorem base_lt {n : Nat} (h : n < 31) : base n = some (.reg (xLoc n)) := by simp [base, h, show n ≠ 32 by omega]
theorem req_lt {n : Nat} (h : n < 31) : Addr.eval.req n = [] := by simp [Addr.eval.req, show n ≠ 32 by omega]
@[ours] theorem base_sp : base 32 = some (.reg spLoc) := rfl
@[ours] theorem req_sp : Addr.eval.req 32 = [.op1 .eqz (.and (.reg spLoc) (.c 15))] := rfl
theorem sp_aligned {x : W} (h : Op.eval .eqz (x &&& 15) 0 0 ≠ 0) : x.toNat % 16 = 0 := by
  have : x &&& 15 = 0 := by simpa [Op.eval, W.ofBool] using h
  have := congrArg BitVec.toNat this
  rwa [BitVec.toNat_and, show (15 : W).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
/-- the write-back last, as Sail does it -/
theorem updX_upd {t : Nat} {l : Loc} (h : t = 31 ∨ l ≠ xLoc t) : updX (upd reg l a) t x = upd (updX reg t x) l a := by
  unfold updX; split
  · rfl
  · exact upd_comm (h.resolve_left ‹_›)
theorem updV_upd {t : Nat} {l : Loc} (h : (∃ n, l = xLoc n) ∨ l = spLoc) : updV (upd reg l a) t x y = upd (updV reg t x y) l a := by
  unfold updV; rcases h with ⟨n, rfl⟩ | rfl
  · simp (disch := loc_omega) only [upd_comm (a := xLoc n)]
  · simp (disch := loc_omega) only [upd_comm (a := spLoc)]
theorem Regs.setXn {n : Nat} {v v' : W} (R : Regs reg σ) (h : n < 31) (e : v = v') : Regs (upd reg (xLoc n) v) (SailArm.setX σ n v') := by
  have := R.setX (d := n) (by omega) e; rwa [updX, if_neg (by omega)] at this
macro "wb_last" : tactic => `(tactic| try simp (disch := first | exact .inl ⟨_, rfl⟩ | exact .inr rfl | (refine .inr ?_; loc_omega) | omega) only [updX_upd, updV_upd])

set_option hygiene false in
/-- Evaluates h1 : sem (..(mode wb post n o)) = some μ, for the six kinds of address; hp : post → wb. -/
macro "modes " n:term : tactic => `(tactic| (
  rcases orSp_cases $n with ⟨hn, e⟩ | ⟨hn, e⟩ <;> cases wb <;> cases post <;> (try (exact absurd (hp rfl) (by decide))) <;>
  simp [A64.sem, mode, e, loadInto, storeFrom, Addr.eval, Addr.writes, Addr.base, base_lt, req_lt, hn, ours, Option.bind_eq_some_iff, BitVec.ofInt_toInt] at h1))
set_option hygiene false in
/-- After the step lemma of an access at a: splits on the base register; ours becomes Sail's address; c is the permission. -/
macro "open_access" : tactic => `(tactic| (
  open_does
  have c : Can T _ _ _ := A
  simp only [Bool.false_eq_true, if_false, if_true] at c
  try (have al : (get σ SP_EL0).toNat % 16 = 0 := by rw [← hr.sp]; exact sp_aligned (rq _ (.head _)))
  ours_simp [hr.sp, hr.x] at ha
  try (have al' : BitVec.toNat a % 16 = 0 := ha ▸ al)))

theorem stored {ws : List W} (M : Mid T s σ) (c : Can T (·.w) a n) (l : n ≤ 2 ^ 64) (e : bs = (List.range n).map (byteOf ws)) (ρ) (h : store σ T a bs = ρ) :
    Sys T ρ ∧ Regs s.reg ρ ∧ MemRel T (s.mem.write a n ws) ρ ∧ Keeps T σ ρ ∧ Same T σ ρ ∧ Frame T ⟨r, a, n, true, k⟩ σ ρ ∧ get ρ _PC = s.rip ∧ get ρ __BranchTaken = false ∧ Touched T ⟨r, a, n, true, k⟩ σ ρ := by
  subst h
  have len : bs.length = n := by simp [e]
  exact ⟨M.sys.store (len ▸ c), M.regs.store, M.mem.store c l e, Keeps.refl.store, same_store (len ▸ c), fun p h => mem_store_other _ _ _ (len ▸ h rfl),
    (get_store ..).trans M.pc, (get_store ..).trans M.taken, len ▸ acc_store ..⟩
theorem Post.stored {ws : List W} (M : Mid T s σ) (c : Can T (·.w) a n) (l : n ≤ 2 ^ 64) (h : store σ T a bs = ρ) (e : bs = (List.range n).map (byteOf ws))
    (q : Sys T ρ → Regs s.reg ρ → MemRel T (s.mem.write a n ws) ρ → Keeps T σ ρ → Same T σ ρ → Frame T ⟨r, a, n, true, k⟩ σ ρ → get ρ _PC = s.rip → get ρ __BranchTaken = false → Touched T ⟨r, a, n, true, k⟩ σ ρ →
      Post T s ⟨reg, s.mem.write a n ws, nx⟩ ⟨r, a, n, true, k⟩ σ τ) : Post T s ⟨reg, s.mem.write a n ws, nx⟩ ⟨r, a, n, true, k⟩ σ τ :=
  let ⟨a, b, c, d, e, f, g, h, i⟩ := SailArm.stored M c l e ρ h; q a b c d e f g h i
set_option hygiene false in
/-- Post after stores to consecutive addresses: the registers are left (hr speaks of the state after the stores). -/
macro "post_store" : tactic => `(tactic| (
  sail_closed
  try simp (disch := simp [length_bytes]) only [store_append']
  generalize hρ : store σ T _ _ = ρ
  refine Post.stored M c (by omega) hρ ?_ fun hs hr hm k0 s0 f0 hpc htk t0 => ?_
  · bytes_eq
  refine ⟨by sail_inv, by sail_inv, by sail_inv, ?_, by sail_inv, fun p h => by (try simp only [sail_simp]); exact f0 p h, by simp only [sail_simp, htk, hpc], by unfold Touched at *; simpa only [sail_simp] using t0⟩))

/-- Regs after some writes: the equations between the values are left. -/
macro "regs_split" : tactic => `(tactic| repeat' with_reducible first
  | assumption | refine Regs.load ?_ | refine Regs.setX ?_ (by omega) ?_ | refine Regs.setXn ?_ (by omega) ?_ | refine Regs.setSp ?_ ?_ | refine Regs.setZ ?_ (by omega) ?_ ?_)
/-- Values that come from an access of N bytes -/
macro "load_vals " N:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first | rfl | skip; simp (disch := omega) only [rdMem_sub _ _ $N, rdMem_first _ _ $N, BitVec.setWidth_setWidth_of_le, sail_simp, seval, $ls,*]; done)

end SailArm

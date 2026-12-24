import SailX86.Rows
import SailX86.PShift
import SailX86.MvBlend
import Isa.X86.Decode.Lanes
/-! # Frames of the proofs on rows; values of shifts, rotations and blends -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem vrow_facts {r : VRow} (ok : r.is bs h = true) : h.op = r.op ∧ h.map = r.map ∧ h.pp = r.pp ∧ (∀ w, r.w = some w → h.w = w) ∧ (∀ l, r.l = some l → h.l = l) ∧
    (∀ g, r.reg = some g → (h.rm bs).isReg = g) := by
  simp only [VRow.is, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, -⟩, -⟩, -⟩ := ok
  exact ⟨a, b, c, fun _ x => by simpa [x] using d, fun _ x => by simpa [x] using e, fun _ x => by simpa [x] using f⟩
theorem erow_facts {r : ERow} (ok : r.is bs h = true) : h.op = r.op ∧ h.map = r.map ∧ h.pp = r.pp ∧ (∀ w, r.w = some w → h.w = w) ∧ (∀ d, r.digit = some d → regF bs 5 = d) ∧
    (r.bc = false → h.bc = false) ∧ (r.mask = .none → h.aaa = 0) ∧ r.also bs h = true := by
  simp only [ERow.is, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, -⟩, -⟩, e⟩, -⟩, f⟩, -⟩, g⟩, -⟩, -⟩, i⟩ := ok
  exact ⟨a, b, c, fun _ x => by simpa [x] using d, fun _ x => by simpa [x] using e, fun x => by simpa [x] using g, fun x => by simpa [x] using f, i⟩
set_option hygiene false in
/-- A VEX row of vexLanes, up to the state after Sail's step -/
macro "v_lanes" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " [" rs:Lean.Parser.Tactic.simpLemma,* "]" " using " u:term : tactic => `(tactic| (
  simp only [vexLanes, List.getElem_cons_succ, List.getElem_cons_zero]
  intro bs h H ok0 hl
  have ok := vex_ok [] (by decide +kernel) ok0
  refine ⟨Executes.mono (fs := []) ?_ nofun, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := vrow_facts ok0
  clear ok0
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [VRow.len, vexOps, VH.rm, VH.vl, regF, if_true, Nat.add_zero, BitVec.ofNat_eq_ofNat] at *
  subst e1 e2 e3
  try obtain rfl := e4 _ rfl
  try obtain rfl := e5 _ rfl
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  have hq (y : BitVec 4) : y.toNat < 32 := Nat.lt_trans y.isLt (by decide)
  rm_cases <;> (try (cases e6 _ rfl; done)) <;> (try cases vl)
  all_goals
    vec_sem [show v < 32 by omega, nb, hq, $ls,*] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [$rs,*] using [$u]
    post_plain
    plain_write))
set_option hygiene false in
/-- An EVEX row of evexLanes, up to the registers after Sail's step -/
macro "e_lanes" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " using " u:term : tactic => `(tactic| (
  simp only [evexLanes, List.getElem_cons_succ, List.getElem_cons_zero]
  intro bs h H ok0 hl
  have ok := evex_ok [.avx512] (by decide +kernel) ok0
  have hh := ehd_head H
  refine ⟨Executes.mono (fs := [.avx512]) ?_ (by simp [needs, hh]), rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := erow_facts ok0
  clear ok0 hh
  first | replace e6 := e6 rfl | clear e6
  first | replace e7 := e7 rfl | clear e7
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [ERow.len, evexOps, evexShOps, EH.rm, EH.reg, regF, Nat.add_zero, BitVec.ofNat_eq_ofNat, bne_iff_ne, ne_eq] at *
  subst e1 e2 e3
  obtain rfl := e4 _ rfl
  first | have dg := e5 _ rfl | have dg := True.intro
  try subst e6
  try subst e7
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try cases bc) <;> (try with_reducible exact absurd md (evex_bc ok)) <;>
    try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [hv, EH.vl, nb, $ls,*] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem, dg] using [$u]
    post_plain))
theorem mask64 {n : Nat} {k : W} {x o : BitVec n} : (apply_writemask (⟨k, z⟩ : Writemask 64) x o).setWidth 512 = (apply_writemask (⟨k.setWidth 64, z⟩ : Writemask 64) x o).setWidth 512 := by
  rw [BitVec.setWidth_eq k]
set_option hygiene false in
/-- the write under a mask to the register d -/
macro "masked " d:term : tactic => `(tactic| (
  try simp only [set_Z, kmask_set]
  apply Regs.masked hr (hd := $d) (ha := ha8)
  case hy => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm | exact mask64
  case ho => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
  case R => sail_inv
  case hn => simp [isVl]
  case hk => simp [isEsize]
  case hm => rfl
  case hc => rfl
  intro j hj))
set_option hygiene false in
/-- the write without a mask, where Sail's elements have k bits -/
macro "no_mask " k:num : tactic => `(tactic| (
  try simp only [kmask_set]
  rw [ar_unmasked $k (by rfl) (by omega) (by omega) (by omega)]
  try dsimp only
  refine Regs.vec (by sail_inv) (by first | exact reg5_lt .. | exact hv) ?_ ?_ (by with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm) rfl fun j hj => ?_
  · simp [isVl]
  · simp [isEsize]))

theorem ln_andn (k n : Nat) (a b : BitVec n) (σ) (k0 : 0 < k) (d : n % k = 0) : packed_binop .PB_Andn k a b σ = .ok (~~~a &&& b) σ := by
  rw [binop_spec .PB_Andn k (fun x y => ~~~x &&& y) (fun _ _ _ => rfl) n a b σ k0]
  congr 1; refine ar_ext k0 d fun j hj => ?_
  rw [slice_lanes hj]; ext i hi
  have : (j + 1) * k ≤ n / k * k := Nat.mul_le_mul_right _ hj
  have := Nat.div_mul_le_self n k
  rw [Nat.add_mul] at *
  simp [← BitVec.getLsbD_eq_getElem, hi, show j * k + i < n by omega]
theorem ln_slice_not (x : BitVec n) (h : lo + k ≤ n) : (~~~x).extractLsb' lo k = ~~~x.extractLsb' lo k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show lo + i < n by omega]
def srlv (x y : BitVec k) : BitVec k := if k ≤ y.toNat then 0#k else x >>> y.toNat
theorem srlv_spec (x y : BitVec k) σ : packed_elem_op .PB_Srl x y σ = .ok (srlv x y) σ := WP.eq (by
  unfold srlv; by_cases c : k ≤ y.toNat <;> sail_run [c] <;> simp only [c, if_true, if_false, and_self])
theorem srlv_ours (x y : BitVec k) (h : k = 16 ∨ k = 64) : (Op.eval .shr (x.setWidth 64) (y.setWidth 64) 0).setWidth k = srlv x y := by
  have e : (y.setWidth 64).toNat = y.toNat := by rcases h with rfl | rfl <;> simp; omega
  simp only [Op.eval, srlv, e]; ext i hi; have := BitVec.getLsbD_of_ge x (y.toNat + i)
  split <;> split <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, BitVec.ofNat_eq_ofNat] <;> grind
theorem srlv_ours64 (x y : W) : Op.eval .shr x y 0 = srlv x y := by simpa using srlv_ours x y (.inr rfl)
theorem ln_rotl (x : W) (c : Nat) (h : c < 64) : x <<< c ||| x >>> (64 - c) = x.rotateLeft c := by rw [BitVec.rotateLeft_eq_rotateLeftAux_of_lt h]; rfl
theorem rolv_spec (x y : W) σ : packed_elem_op .PB_Rol x y σ = .ok (Op.eval .rol x y 0) σ := WP.eq (by
  sail_run; refine ⟨?_, rfl⟩
  simp only [Op.eval]; rw [← ln_rotl _ _ (Nat.mod_lt _ (by omega))]
  simp only [rotl, Sail.shiftl, Sail.shiftr, Sail.BitVec.length, show ((y.toNat : Int).tmod 64) = (y.toNat % 64 : Nat) from rfl]
  congr 2 <;> omega)
theorem ln_or_zero (x : BitVec k) (c : Nat) (h : c < k) : x <<< c ||| x >>> ((k - c) % k) = x <<< c ||| x >>> (k - c) := by
  by_cases z : c = 0
  · subst z; simp [BitVec.ushiftRight_eq_zero]
  · rw [Nat.mod_eq_of_lt (by omega)]
theorem ln_rotate {n k : Nat} (x : BitVec n) (c : Byte) (hk : k = 32 ∨ k = 64) :
    packed_rotate .ROT_Left k x c.toNat = lanes n k fun j => x.extractLsb' (j * k) k <<< (c.toNat % k) ||| x.extractLsb' (j * k) k >>> (k - c.toNat % k) := by
  have k0 : 0 < k := by omega
  have c1 : (to_bits (l := 8) c.toNat &&& to_bits_truncate (l := 8) ((k : Int) - 1)).toNat = c.toNat % k ∧
      ((to_bits_truncate (l := 8) k - (to_bits (l := 8) c.toNat &&& to_bits_truncate (l := 8) ((k : Int) - 1))) &&& to_bits_truncate (l := 8) ((k : Int) - 1)).toNat = (k - c.toNat % k) % k := by
    rcases hk with rfl | rfl <;> revert c <;> decide +kernel
  unfold packed_rotate; id_open
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  rw [← ln_or_zero _ _ (Nat.mod_lt _ k0), ← c1.2, ← c1.1]
  refine Eq.trans ?_ (update_elem r k0 _ (hi := j * k + k - 1) (lo := j * k) rfl rfl)
  rw [Int.toNat_natCast, velem_eq _ k0]
  rw [← BitVec.setWidth_or]; rfl
theorem ln_srldq (x : BitVec n) (c j : Nat) (hj : j < n / 8) (hn : n % 128 = 0) : (avx_psrldq (vl := n) x c).extractLsb' (j * 8) 8 = if j % 16 + c < 16 then x.extractLsb' ((j + c) * 8) 8 else 0#8 := by
  have : avx_psrldq (vl := n) x c = lanes n 128 fun i => x.extractLsb' (i * 128) 128 >>> (c * 8) := by
    unfold avx_psrldq; id_open
    refine id_lanes _ (count_nat _) fun r j _ => ?_
    refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
    rw [velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
  rw [this, show j * 8 = j / 16 * 128 + j % 16 * 8 by omega, ← slice_slice _ (show j % 16 * 8 + 8 ≤ 128 by omega), slice_lanes (by omega)]
  ext i hi; split <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  · rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  · rw [decide_eq_false (by omega), Bool.false_and]
theorem ln_blend16 (a b : BitVec 128) (imm : Byte) (σ) :
    avx_blend_imm 16 a b imm σ = .ok (lanes 128 16 fun j => if imm.getLsbD j then b.extractLsb' (j * 16) 16 else a.extractLsb' (j * 16) 16) σ := by
  refine WP.eq ?_
  unfold avx_blend_imm
  sail_run until [rounds]
  refine WP.lanes (k := 16) _ rfl (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run
  refine ⟨congrArg _ (Eq.trans ?_ (update_elem r (by omega) _ rfl rfl)), rfl⟩
  simp only [mv_blend, access_lsb]
  split <;> exact congrArg _ (wide_slice _ (by omega)).symm
theorem ln_blendv {n : Nat} (a b m : BitVec n) : avx_blendv 64 a b m = lanes n 64 fun j => if m.getLsbD (j * 64 + 63) then b.extractLsb' (j * 64) 64 else a.extractLsb' (j * 64) 64 := by
  unfold avx_blendv
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine id_lanes _ (count_nat _) fun r j _ => Eq.trans ?_ (update_elem r (by omega) _ rfl rfl)
  simp only [mv_blend, access_eq, access_lsb, Int.toNat_natCast, velem_eq _ (show 0 < 64 by omega), show ((j : Int) * (64 : Nat) + (64 : Nat) - 1).toNat = j * 64 + 63 by omega]
  split <;> rfl

end SailX86

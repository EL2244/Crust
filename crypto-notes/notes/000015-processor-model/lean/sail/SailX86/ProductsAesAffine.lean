import SailX86.ArBase
import SailX86.PBase
import SailX86.PShift
/-! # vgf2p8affineqb -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- bit t of the affine map -/
def affBit (x : BitVec 8) (m : W) (imm : BitVec 8) (t : Nat) : Bool :=
  (List.range 8).foldl (fun acc b => acc ^^ (m.getLsbD (8 * (7 - t) + b) && x.getLsbD b)) (imm.getLsbD t)
theorem parity8 : ∀ (p : BitVec 8) (c : BitVec 1), (BitVec.access (BitVec.access (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb p 7 4 ^^^ Sail.BitVec.extractLsb p 3 0) 3 2 ^^^
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb p 7 4 ^^^ Sail.BitVec.extractLsb p 3 0) 1 0) 1 ^^^ BitVec.access (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb p 7 4 ^^^ Sail.BitVec.extractLsb p 3 0) 3 2 ^^^
      Sail.BitVec.extractLsb (Sail.BitVec.extractLsb p 7 4 ^^^ Sail.BitVec.extractLsb p 3 0) 1 0) 0) 0 ^^^ c) = BitVec.ofBool ((List.range 8).foldl (fun acc b => acc ^^ p.getLsbD b) (c.getLsbD 0)) := by decide +kernel
theorem affine_eq (x : BitVec 8) (m : W) (imm : BitVec 8) : gf2p8_affine x m imm = lanes 8 1 fun t => BitVec.ofBool (affBit x m imm t) := by
  unfold gf2p8_affine; id_open
  refine id_lanes _ rfl fun r j hj => ?_
  rw [Nat.mul_one]
  refine (congrArg (BitVec.updateSubrange' r j 1) ((parity8 _ _).trans (congrArg _ ?_)))
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [affBit, List.range, List.range.loop, access_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Bool.and_comm, ← BitVec.getLsbD_eq_getElem]
theorem slice_affine {n j : Nat} (a b : BitVec n) (imm : BitVec 8) (h : j < n / 8) :
    (avx_gf2p8affineqb a b imm).extractLsb' (j * 8) 8 = gf2p8_affine (a.extractLsb' (j * 8) 8) (b.extractLsb' (j / 8 * 64) 64) imm := by
  suffices avx_gf2p8affineqb a b imm = lanes n 8 fun j => gf2p8_affine (a.extractLsb' (j * 8) 8) (b.extractLsb' (j / 8 * 64) 64) imm by rw [this, slice_lanes h]
  unfold avx_gf2p8affineqb; id_open
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
  rw [Int.toNat_natCast, velem_eq _ (by omega), show (Int.tdiv j 8).toNat = j / 8 from rfl, velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
theorem bit_fold {x m : E} {c t s : Nat} (l : List Nat) (e : E) (v : Bool) (he : (e.eval sym nx reg ld).getLsbD 0 = v) :
    ((l.foldl (fun acc b => acc.xor (.and (m.ext (s + b) 1) (x.ext (c + b) 1))) e).eval sym nx reg ld).getLsbD 0 =
      l.foldl (fun acc b => acc ^^ ((m.eval sym nx reg ld).getLsbD (s + b) && (x.eval sym nx reg ld).getLsbD (c + b))) v := by
  induction l generalizing e v with
  | nil => exact he
  | cons b r ih => exact ih _ _ (by subst he; simp [ours])
theorem bits8 {f : Nat → E} {g : Nat → Bool} (h : ∀ t < 8, ((f t).eval sym nx reg ld).getLsbD 0 = g t) : ((Vec.bits 8 f).eval sym nx reg ld).setWidth 8 = lanes 8 1 fun t => BitVec.ofBool (g t) := by
  ext i hi
  have := congrArg (·.getLsbD 0) (slice_lanes (n := 8) (k := 1) (j := i) (g := fun t => BitVec.ofBool (g t)) (by omega))
  simp only [BitVec.getLsbD_extractLsb', Nat.mul_one, Nat.add_zero, Nat.lt_one_iff, decide_true, Bool.true_and, BitVec.getLsbD_ofBool] at this
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, this, ← h i hi]
  simp (disch := omega) only [Vec.bits, List.range, List.range.loop, List.map, Vec.orAll, ours]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [← BitVec.getLsbD_eq_getElem]
theorem affine_elem {n j : Nat} {a b : BitVec n} {x m : E} (imm : BitVec 8) (h : j < n / 8) (hx : x.eval sym nx reg ld = a.extractLsb' (j / 8 * 64) 64) (hm : m.eval sym nx reg ld = b.extractLsb' (j / 8 * 64) 64) :
    ((Vec.bits 8 fun t => (List.range 8).foldl (init := .nat ((imm.toNat >>> t) % 2)) fun acc k => acc.xor (.and (m.ext (8 * (7 - t) + k) 1) (x.ext (j % 8 * 8 + k) 1))).eval sym nx reg ld).setWidth 8 =
      (avx_gf2p8affineqb a b imm).extractLsb' (j * 8) 8 := by
  rw [slice_affine _ _ _ h, affine_eq]
  refine bits8 fun t ht => (bit_fold (t := t) _ _ (imm.getLsbD t) ?_).trans ?_
  · simp [ours, BitVec.getLsbD, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  · rw [hx, hm]; refine fold_congr _ _ fun r k hk => ?_
    simp only [BitVec.getLsbD_extractLsb', hk, show j % 8 * 8 + k < 64 by omega, decide_true, Bool.true_and, show j / 8 * 64 + (j % 8 * 8 + k) = j * 8 + k by omega]
theorem vAffine (bs h) (H : vhd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.w && h.op == 0xce#8 && bs.length == (h.rm bs).fin + 1 && vexOk [.gfni] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.gfni] (vI .vgf2p8affineqb [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, lane_el, Vec.isBcast, Option.any_some, Option.any_none] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    exact affine_elem _ hj (by elems [hr]) (by elems [hr])

end SailX86

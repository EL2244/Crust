import SailX86.ArVal
/-! # vpmadd52, vpxord -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem ar_madd_elem (hi : Bool) (x y z : W) : get_slice_int 64 (BitVec.toNatInt x + BitVec.toNatInt (Sail.BitVec.extractLsb
    (get_slice_int 64 (BitVec.toNatInt (Sail.BitVec.extractLsb y 51 0) * BitVec.toNatInt (Sail.BitVec.extractLsb z 51 0)) (if hi then 52 else 0 : Int).toNat) 51 0)) 0 =
    x + Op.eval (if hi then .mul52hi else .mul52lo) y z 0 := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  cases hi <;> simp [Op.eval, get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.toNatInt, ← Int.natCast_mul, ← Int.natCast_add, BitVec.ofInt_natCast, Nat.shiftRight_eq_div_pow, -Int.natCast_add, -Int.natCast_mul, -Int.natCast_emod]
  all_goals
    rw [← Int.natCast_mul]; try rw [Nat.mul_mod y.toNat]
    have : y.toNat % 4503599627370496 * (z.toNat % 4503599627370496) < 4503599627370496 * 4503599627370496 := Nat.mul_lt_mul'' (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    generalize y.toNat % 4503599627370496 * (z.toNat % 4503599627370496) = p at *
    omega
theorem ar_madd {vl : Nat} (hi : Bool) (d a b : BitVec vl) (l : Nat) (hl : l < vl / 64) :
    (avx_vpmadd52 (vl := vl) (if hi then 52 else 0) d a b).extractLsb' (l * 64) 64 =
      d.extractLsb' (l * 64) 64 + Op.eval (if hi then .mul52hi else .mul52lo) (a.extractLsb' (l * 64) 64) (b.extractLsb' (l * 64) 64) 0 := by
  unfold avx_vpmadd52
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine (congrArg _ (id_lanes (k := 64) (fun l => d.extractLsb' (l * 64) 64 + Op.eval (if hi then .mul52hi else .mul52lo) (a.extractLsb' (l * 64) 64) (b.extractLsb' (l * 64) 64) 0)
    (count_nat _) fun r j hj => ?_)).trans (slice_lanes hl)
  rw [← ar_madd_elem, Int.toNat_natCast, velem_eq _ (by omega), velem_eq _ (by omega), velem_eq _ (by omega)]
  exact update_elem r (by omega) _ rfl (by omega)
theorem ar_madd_lo {vl : Nat} (d a b : BitVec vl) (l : Nat) (hl : l < vl / 64) : (avx_vpmadd52 (vl := vl) 0 d a b).extractLsb' (l * 64) 64 =
    d.extractLsb' (l * 64) 64 + Op.eval .mul52lo (a.extractLsb' (l * 64) 64) (b.extractLsb' (l * 64) 64) 0 := ar_madd false d a b l hl
theorem ar_madd_hi {vl : Nat} (d a b : BitVec vl) (l : Nat) (hl : l < vl / 64) : (avx_vpmadd52 (vl := vl) 52 d a b).extractLsb' (l * 64) 64 =
    d.extractLsb' (l * 64) 64 + Op.eval .mul52hi (a.extractLsb' (l * 64) 64) (b.extractLsb' (l * 64) 64) 0 := ar_madd true d a b l hl
theorem ar_lane_el : Vec.lane o 64 l = Vec.el o 64 l := rfl
theorem eMaddlo (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512, .ifma] 2 true 0xb4#8 bs h = true) :
    Executes bs [.avx512, .ifma] (vI .vpmadd52luq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (ar_xor 64)
  all_goals
    rw [ar_madd_lo _ _ _ _ hj]; simp only [ar_lane_el]; elems [hr]
theorem eMaddhi (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512, .ifma] 2 true 0xb5#8 bs h = true) :
    Executes bs [.avx512, .ifma] (vI .vpmadd52huq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (ar_xor 64)
  all_goals
    rw [ar_madd_hi _ _ _ _ hj]; simp only [ar_lane_el]; elems [hr]
theorem eXord (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xef#8 bs h && h.aaa == 0 && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpxord (evexOps bs h) h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, -, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [evexOkBin, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩, rfl⟩, rfl⟩ := ok
  simp only [evexOps, EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem] using [ar_xor 32]
    post_plain
    rw [ar_unmasked 32 (by rfl) (by omega) (by omega) (by omega)]
    dsimp only
    refine Regs.vec (by sail_inv) (reg5_lt ..) ?_ ?_ (by with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm) rfl fun j hj => ?_
    · simp [isVl]
    · simp [isEsize]
    bin_elems [ar_add]

end SailX86

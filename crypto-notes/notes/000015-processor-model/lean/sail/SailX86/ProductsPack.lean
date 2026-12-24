import SailX86.ArVal
import SailX86.PBase
import SailX86.KLea
/-! # Packing with saturation: values -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def packed (f : (m : Nat) → BitVec m → BitVec k) (a b : BitVec n) (j : Nat) : BitVec k :=
  f (2 * k) ((if j / (64 / k) % 2 = 0 then a else b).extractLsb' ((j / (2 * (64 / k)) * (64 / k) + j % (64 / k)) * (2 * k)) (2 * k))
theorem pk_cast (f : (m : Nat) → BitVec m → BitVec k) (a : BitVec n) {hi lo m p : Nat} (e : hi - lo + 1 = m) (l : lo = p) : f _ (Sail.BitVec.extractLsb a hi lo) = f m (a.extractLsb' p m) := by
  subst e l; rfl
set_option hygiene false in
macro "pack_proof " k:num per:num : tactic => `(tactic| (
  sail_run until [rounds]
  rw [show ((n : Int).tdiv 128 - 1 + 1 - 0).toNat = n / 128 from count_nat (n / 128)]
  refine WP.rounds (fun J r τ => τ = σ ∧ ∀ t < J * (2 * $per), r.extractLsb' (t * $k) $k = packed f a b t) _ 0 ⟨rfl, by omega⟩ ?_ ?_
  · rintro J r τ hJ ⟨e, I⟩; subst τ
    sail_run until [rounds]
    refine WP.rounds (fun i r τ' => τ' = σ ∧ ∀ t, t < J * (2 * $per) ∨ t < (J + 1) * (2 * $per) ∧ t % $per < i → r.extractLsb' (t * $k) $k = packed f a b t) _ 0 ⟨rfl, fun t c => I t (by omega)⟩ ?_ ?_
    · rintro i r τ hi ⟨e, I⟩; subst τ
      sail_run using [h]
      refine ⟨_, rfl, rfl, fun t c => ?_⟩
      rw [show ((0 + (J : Int)) * 128 + 64 + (0 + (i : Int)) * ($k : Int)).toNat = (J * (2 * $per) + $per + i) * $k by omega, show ((0 + (J : Int)) * 128 + (0 + (i : Int)) * ($k : Int)).toNat = (J * (2 * $per) + i) * $k by omega]
      by_cases e1 : t = J * (2 * $per) + $per + i
      · subst e1; rw [slice_update_same _ _ (by omega), packed, if_neg (by omega)]; exact pk_cast f b (by omega) (by omega)
      rw [slice_update_other _ _ (by omega)]
      by_cases e2 : t = J * (2 * $per) + i
      · subst e2; rw [slice_update_same _ _ (by omega), packed, if_pos (by omega)]; exact pk_cast f a (by omega) (by omega)
      rw [slice_update_other _ _ (by omega)]; exact I t (by omega)
    · rintro r τ ⟨e, I⟩; subst τ
      sail_run
      exact ⟨_, rfl, rfl, fun t c => I t (by omega)⟩
  · rintro r τ ⟨e, I⟩; subst τ
    sail_run
    exact ⟨ar_ext (k := $k) (by omega) (by omega) fun j hj => by rw [slice_lanes hj]; exact I j (by omega), rfl⟩))
theorem pack_spec8 (op) (f : (m : Nat) → BitVec m → BitVec 8) (h : ∀ m x σ, packed_narrow_elem op 8 (k_src := m) x σ = .ok (f m x) σ)
    (n : Nat) (a b : BitVec n) (σ) (hn : n % 128 = 0) : packed_pack op 16 8 a b σ = .ok (lanes n 8 (packed f a b)) σ := WP.eq (by pack_proof 8 8)
theorem pack_spec16 (op) (f : (m : Nat) → BitVec m → BitVec 16) (h : ∀ m x σ, packed_narrow_elem op 16 (k_src := m) x σ = .ok (f m x) σ)
    (n : Nat) (a b : BitVec n) (σ) (hn : n % 128 = 0) : packed_pack op 32 16 a b σ = .ok (lanes n 16 (packed f a b)) σ := WP.eq (by pack_proof 16 4)

theorem pk_gt (x y : BitVec n) (hn : n = 16 ∨ n = 32) : is_gt x y = if y.toInt < x.toInt then 1#1 else 0#1 := by
  rcases hn with rfl | rfl <;> simp only [is_gt, access_eq, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length, bit_ite] <;> have := x.isLt <;> have := y.isLt
  · show (if (y.signExtend 17 - x.signExtend 17).toNat / 2 ^ 16 % 2 = 1 then _ else _) = _
    simp only [BitVec.toNat_sub, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    congr 1; apply propext; split <;> split <;> split <;> split <;> simp at * <;> omega
  · show (if (y.signExtend 33 - x.signExtend 33).toNat / 2 ^ 32 % 2 = 1 then _ else _) = _
    simp only [BitVec.toNat_sub, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    congr 1; apply propext; split <;> split <;> split <;> split <;> simp at * <;> omega
theorem pk_clamp (x lo hi : BitVec n) (hn : n = 16 ∨ n = 32) (l : lo.toInt ≤ hi.toInt) :
    min_s (max_s x lo) hi = if x.toInt < lo.toInt then lo else if hi.toInt < x.toInt then hi else x := by
  simp only [min_s, max_s, k_blend, pk_gt _ _ hn]
  by_cases c : x.toInt < lo.toInt <;> simp [c]; omega
theorem pk_s8 (x : BitVec 16) : sat_s (dst := 8) x = if x.toInt < -128 then 0x80#8 else if 127 < x.toInt then 0x7f#8 else x.setWidth 8 := by
  have : sat_s (dst := 8) x = (min_s (max_s x (~~~0x7f#16)) 0x7f#16).extractLsb' 0 8 := rfl
  rw [this, show ~~~0x7f#16 = 0xff80#16 by decide]
  rw [pk_clamp _ _ _ (.inl rfl) (by decide), slice_zero, apply_ite (BitVec.setWidth 8), apply_ite (BitVec.setWidth 8)]; rfl
theorem pk_s16 (x : BitVec 32) : sat_s (dst := 16) x = if x.toInt < -32768 then 0x8000#16 else if 32767 < x.toInt then 0x7fff#16 else x.setWidth 16 := by
  have : sat_s (dst := 16) x = (min_s (max_s x (~~~0x7fff#32)) 0x7fff#32).extractLsb' 0 16 := rfl
  rw [this, show ~~~0x7fff#32 = 0xffff8000#32 by decide]
  rw [pk_clamp _ _ _ (.inr rfl) (by decide), slice_zero, apply_ite (BitVec.setWidth 16), apply_ite (BitVec.setWidth 16)]; rfl
theorem pk_u8 (x : BitVec 16) : sat_su (dst := 8) x = if x.toInt < 0 then 0#8 else if 255 < x.toInt then 0xff#8 else x.setWidth 8 := by
  show (min_s (max_s x 0#16) 0xff#16).extractLsb' 0 8 = _
  rw [pk_clamp _ _ _ (.inl rfl) (by decide), slice_zero, apply_ite (BitVec.setWidth 8), apply_ite (BitVec.setWidth 8)]; rfl
theorem pk_u16 (x : BitVec 32) : sat_su (dst := 16) x = if x.toInt < 0 then 0#16 else if 65535 < x.toInt then 0xffff#16 else x.setWidth 16 := by
  show (min_s (max_s x 0#32) 0xffff#32).extractLsb' 0 16 = _
  rw [pk_clamp _ _ _ (.inr rfl) (by decide), slice_zero, apply_ite (BitVec.setWidth 16), apply_ite (BitVec.setWidth 16)]; rfl

/-- our expressions on an element e with the value x -/
def ourS (w : Nat) (e : E) : E := .mux (Vec.lt (2 * w) true e (.c (BitVec.ofNat 64 (2 ^ (2 * w) - 2 ^ (w - 1))))) (.c (BitVec.ofNat 64 (2 ^ (w - 1))))
  (.mux (Vec.lt (2 * w) true (.c (BitVec.ofNat 64 (2 ^ (w - 1) - 1))) e) (.c (BitVec.ofNat 64 (2 ^ (w - 1) - 1))) e)
def ourU (w : Nat) (e : E) : E := .mux (e.ext (2 * w - 1) 1) Vec.zero (.mux (e.ext w (w - 1)) Vec.ones e)
theorem pk_bool (p : Prop) [Decidable p] : (W.ofBool (decide p) = 0#64) = ¬ p := by by_cases c : p <;> simp [c, W.ofBool]
set_option hygiene false in
macro "pk_signed " l:term : tactic => `(tactic| (
  simp (disch := omega) only [ourS, Vec.lt, if_true, ours, h, Op.eval, pk_bool, BitVec.toInt_signExtend_of_le, $l:term, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, seval, ite_not]
  rw [apply_ite (BitVec.setWidth _), apply_ite (BitVec.setWidth _)]; simp))
theorem our_s8 {x : BitVec 16} (h : e.eval sym nx reg ld = x.setWidth 64) : ((ourS 8 e).eval sym nx reg ld).setWidth 8 = sat_s (dst := 8) x := by pk_signed pk_s8
theorem our_s16 {x : BitVec 32} (h : e.eval sym nx reg ld = x.setWidth 64) : ((ourS 16 e).eval sym nx reg ld).setWidth 16 = sat_s (dst := 16) x := by pk_signed pk_s16
set_option hygiene false in
macro "pk_unsigned " l:term : tactic => `(tactic| (
  simp (disch := omega) only [ourU, Vec.zero, Vec.ones, ours, h, $l:term, slice_wide, seval]
  have := x.isLt
  rw [apply_ite (BitVec.setWidth _), apply_ite (BitVec.setWidth _)]
  simp only [← BitVec.toNat_inj, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, apply_ite BitVec.toNat]
  repeat' split
  all_goals simp at * <;> omega))
theorem our_u8 {x : BitVec 16} (h : e.eval sym nx reg ld = x.setWidth 64) : ((ourU 8 e).eval sym nx reg ld).setWidth 8 = sat_su (dst := 8) x := by pk_unsigned pk_u8
theorem our_u16 {x : BitVec 32} (h : e.eval sym nx reg ld = x.setWidth 64) : ((ourU 16 e).eval sym nx reg ld).setWidth 16 = sat_su (dst := 16) x := by pk_unsigned pk_u16

end SailX86

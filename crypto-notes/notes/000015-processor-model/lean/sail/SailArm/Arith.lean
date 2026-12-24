import SailArm.Env
/-! # Normal forms of Sail's pure functions -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

@[sail_simp] theorem shl_int (x : BitVec w) (n : Nat) : x <<< (n : Int) = x <<< n := rfl
@[sail_simp] theorem shr_int (x : BitVec w) (n : Nat) : x >>> (n : Int) = x >>> n := by
  cases n with
  | zero => show x <<< (0 : Nat) = _; simp
  | succ n => rfl
theorem shl_int' (x : BitVec w) (n : Int) (h : 0 ≤ n) : x <<< n = x <<< n.toNat := by rw [← shl_int, Int.toNat_of_nonneg h]
theorem shr_int' (x : BitVec w) (n : Int) (h : 0 ≤ n) : x >>> n = x >>> n.toNat := by rw [← shr_int, Int.toNat_of_nonneg h]
@[sail_simp] theorem shl_lit (x : BitVec w) (n : Nat) : x <<< (no_index (OfNat.ofNat n : Int)) = x <<< n := rfl
@[sail_simp] theorem shr_lit (x : BitVec w) (n : Nat) : x >>> (no_index (OfNat.ofNat n : Int)) = x >>> n := shr_int x n
theorem shiftl_nat (a : Int) (n : Nat) : Sail.Int.shiftl a n = a * 2 ^ n := by
  show Sail.Nat.iterate _ n a = _
  induction n generalizing a with
  | zero => simp [Sail.Nat.iterate]
  | succ n ih => rw [Sail.Nat.iterate, ih, Int.pow_succ, Int.mul_assoc, Int.mul_comm 2]
theorem shiftr_nat (a : Int) (n : Nat) : Sail.Int.shiftr a n = a / 2 ^ n := by
  show Sail.Nat.iterate _ n a = _
  induction n generalizing a with
  | zero => simp [Sail.Nat.iterate]
  | succ n ih => rw [Sail.Nat.iterate, ih, Int.pow_succ, Int.ediv_ediv_of_nonneg (by omega), Int.mul_comm 2]
@[sail_simp] theorem shiftl_eq (a n : Int) (h : 0 ≤ n) : Sail.Int.shiftl a n = a * 2 ^ n.toNat := by rw [← shiftl_nat, Int.toNat_of_nonneg h]
@[sail_simp] theorem shiftr_eq (a n : Int) (h : 0 ≤ n) : Sail.Int.shiftr a n = a / 2 ^ n.toNat := by rw [← shiftr_nat, Int.toNat_of_nonneg h]
@[sail_simp] theorem shl_general (a n : Int) (h : 0 ≤ n) : _shl_int_general a n = a * 2 ^ n.toNat := by simp [_shl_int_general, h, shiftl_eq]
theorem setWidth_ofInt (i : Int) (h : k ≤ n) : (BitVec.ofInt n i).setWidth k = BitVec.ofInt k i := by
  apply BitVec.eq_of_toNat_eq
  have p (m : Nat) : (0 : Int) ≤ i % ((2 ^ m : Nat) : Int) := Int.emod_nonneg _ (Int.natCast_ne_zero.2 (Nat.ne_of_gt (Nat.two_pow_pos m)))
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt, ← Int.natCast_inj, Int.natCast_emod, Int.toNat_of_nonneg (p _), Int.toNat_of_nonneg (p _)]
  exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 h))
theorem getLsbD_ofInt (i : Int) (h : j < k) (h' : j < n) : (BitVec.ofInt n i).getLsbD j = (BitVec.ofInt k i).getLsbD j := by
  rcases Nat.le_total k n with l | l
  · rw [← setWidth_ofInt i l]; simp [h]
  · rw [← setWidth_ofInt i l]; simp [h']
/-- the low k bits of an integer -/
@[sail_simp] theorem subrange_low (i hi : Int) (k : Nat) (h : hi + 1 = k) : (integer_subrange i hi 0).setWidth k = BitVec.ofInt k i := by
  obtain rfl : hi = k - 1 := by omega
  ext j hj; simp only [integer_subrange, get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  rw [decide_eq_true hj, decide_eq_true (by omega), decide_eq_true (by omega)]; simpa using getLsbD_ofInt i hj (by omega)
@[sail_simp] theorem subrange_eq (i hi lo : Int) (k : Nat) (h : hi - lo + 1 = k) (l : 0 < lo) :
    (integer_subrange i hi lo).setWidth k = (BitVec.ofInt (lo.toNat + k) i).extractLsb' lo.toNat k := by
  obtain rfl : hi = k + lo - 1 := by omega
  have e : (k + lo - 1 - lo + 1 : Int).toNat = k := by omega
  ext j hj; simp only [integer_subrange, get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  rw [decide_eq_true hj, decide_eq_true (by omega), decide_eq_true (by omega)]; simpa using getLsbD_ofInt i (by omega) (by omega)
@[sail_simp] theorem ones_eq : Ones (n := n) = BitVec.allOnes n := by simp [Ones, sail_ones]
@[sail_simp] theorem isZero_eq (x : BitVec n) : IsZero x = (x == 0#n) := rfl
@[sail_simp] theorem compl_eq (x : BitVec n) : Complement.complement x = ~~~x := rfl
@[sail_simp] theorem ror_eq (x : BitVec n) (r : Nat) (h : 0 < n) : ROR x r = x.rotateRight r := by
  have := Nat.mod_lt r h
  unfold ROR; split
  · rename_i e; rw [eq_of_beq e]; simp [BitVec.rotateRight, BitVec.rotateRightAux]
  · simp only [Sail.BitVec.length, BitVec.rotateRight, BitVec.rotateRightAux]
    have e : r.mod n = r % n := rfl
    rw [shl_int' _ _ (by omega)]; congr 2; omega

/-! ## Elements -/

@[sail_spec] theorem elemRead_spec {k : Nat} {v : BitVec N} {e : Int} (h0 : 0 ≤ e) (h : (e + 1) * k ≤ N) (hk : 0 < k) : Elem_read v e k σ = .ok (v.extractLsb' (e.toNat * k) k) σ := by
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  refine WP.eq (.bind (.assert (by simp [Sail.BitVec.length, h]) (.pure' ⟨?_, rfl⟩)))
  have a : ((e : Int) * k).toNat = e * k := by rw [← Int.natCast_mul, Int.toNat_natCast]
  have b : ((e : Int) * k + k - 1).toNat = e * k + k - 1 := by rw [← Int.natCast_mul]; omega
  dsimp only; rw [extract_sym _ (by rw [a, b]; omega), a]; rfl
@[sail_spec] theorem elemSet_spec {k : Nat} {v : BitVec N} {e : Int} {x : BitVec k} (h0 : 0 ≤ e) (h : (e + 1) * k ≤ N) (hk : 0 < k) :
    Elem_set v e k x σ = .ok (BitVec.updateSubrange' v (e.toNat * k) k x) σ := by
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  refine WP.eq (.bind (.assert (by simp [Sail.BitVec.length, h]) (.pure' ⟨?_, rfl⟩)))
  have a : ((e : Int) * k).toNat = e * k := by rw [← Int.natCast_mul, Int.toNat_natCast]
  have b : (((e : Int) + 1) * k - 1).toNat = e * k + k - 1 := by rw [Int.add_mul, ← Int.natCast_mul]; omega
  dsimp only; rw [update_sym _ _ (by rw [a, b]; omega), a]; rfl

/-! ## Sums -/

def bit (b : Bool) : BitVec 1 := if b then 1#1 else 0#1
@[sail_simp] theorem bit_wide (b : Bool) : (bit b).setWidth 64 = W.ofBool b := by cases b <;> rfl
theorem awc_fst (x y : BitVec n) (c : BitVec 1) (h : 0 < n) : (AddWithCarry x y c).1 = x + y + c.setWidth n := by
  simp only [AddWithCarry]
  rw [subrange_low _ _ _ (by simp [Sail.BitVec.length])]
  simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem nzcv_parts (n z c v : BitVec 1) : let f : BitVec 4 := ((n +++ z) +++ c) +++ v
    f.extractLsb' 3 1 = n ∧ f.extractLsb' 2 1 = z ∧ f.extractLsb' 1 1 = c ∧ f.extractLsb' 0 1 = v := by revert n z c v; decide
theorem awc_flags (x y : BitVec n) (c : BitVec 1) (h : 0 < n) : let f := (AddWithCarry x y c).2; let r := x + y + c.setWidth n
    f.extractLsb' 3 1 = r.extractLsb' (n - 1) 1 ∧ f.extractLsb' 2 1 = bit (r = 0#n) ∧ f.extractLsb' 1 1 = bit (2 ^ n ≤ x.toNat + y.toNat + c.toNat) ∧
    f.extractLsb' 0 1 = bit (r.toInt ≠ x.toInt + y.toInt + c.toNat) := by
  have e := awc_fst x y c h
  simp only [AddWithCarry] at e ⊢
  rw [e]
  simp only [nzcv_parts, join1_access, isZero_eq, Sail.BitVec.toNatInt, Sail.BitVec.length, Int.ofNat_eq_natCast, bit]
  have := x.isLt; have := y.isLt; have := c.isLt
  have c1 : (c.setWidth n).toNat = c.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; exact Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) h)
  refine ⟨by congr 1; omega, by simp, ?_, by simp⟩
  simp only [BitVec.toNat_add, c1, Nat.mod_add_mod, beq_iff_eq, decide_eq_true_eq]
  by_cases q : 2 ^ n ≤ x.toNat + y.toNat + c.toNat
  · have := Nat.mod_lt (x.toNat + y.toNat + c.toNat) (Nat.two_pow_pos n); rw [if_pos q, if_neg (by omega)]
  · rw [if_neg q, if_pos (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]

end SailArm

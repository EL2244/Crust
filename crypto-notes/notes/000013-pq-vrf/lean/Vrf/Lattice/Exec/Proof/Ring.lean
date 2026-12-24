import Vrf.Lattice.Exec.Statement
import Vrf.Math.Ring
/-! # Long integers and products -/
namespace Vrf.Lattice.Exec
open Common (Bytes)
open Finset

theorem splitInto_eq (w n x : ℕ) (a : Array ℕ) :
    (splitInto w n x a).toList = a.toList ++ (List.range n).map fun i => x / 2 ^ (w * i) % 2 ^ w := by
  fun_induction splitInto w n x a with
  | case1 => simp
  | case2 => simp [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  | case3 n x a h ih1 _ ih2 =>
    rw [ih2, ih1, List.append_assoc, show List.range n.succ.succ = List.range (h + (n + 2 - h)) by congr 1; omega, List.range_add (n := h),
      List.map_append, List.map_map]
    congr 2
    · refine List.map_congr_left fun i hi => ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hi)
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, hk, show w * (i + k + 1) = w * i + (w + w * k) by ring, pow_add,
        Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]
    · refine List.map_congr_left fun i _ => ?_
      simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, mul_add, pow_add]
theorem toList_split (w n x : ℕ) : (split w n x).toList = (List.range n).map fun i => x / 2 ^ (w * i) % 2 ^ w := by
  simp [split, splitInto_eq]
@[simp] theorem size_split (w n x : ℕ) : (split w n x).size = n := by simp [← Array.length_toList, toList_split]
theorem viewN_split (w x : ℕ) {n i : ℕ} (h : i < n) : viewN (split w n x) i = (x / 2 ^ (w * i) % 2 ^ w : ℕ) := by
  rw [viewN, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, toList_split]; simp [h]
theorem join_eq (w : ℕ) (f : ℕ → ℤ) (k n : ℕ) : join w f k n = ∑ i ∈ Finset.range n, f (k + i) * 2 ^ (w * i) := by
  fun_induction join w f k n with
  | case1 => simp
  | case2 => simp
  | case3 k n h ih1 ih2 =>
    rw [ih1, ih2, Int.shiftLeft_eq, show range n.succ.succ = range (h + (n + 2 - h)) by congr 1; omega, sum_range_add _ h, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_add, pow_add, add_assoc]; ring
theorem ofDigits_sum (B : ℕ) (l : List ℕ) : Nat.ofDigits B l = ∑ i ∈ range l.length, l.getD i 0 * B ^ i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp [pow_succ]; exact sum_congr rfl fun i _ => by ring
theorem ofDigits_eq (w : ℕ) (l : List ℕ) : ofDigits w l.toArray = Nat.ofDigits (2 ^ w) l := by
  rw [ofDigits, join_eq, ofDigits_sum, ← Int.toNat_natCast (∑ i ∈ _, _)]
  congr 1; push_cast
  exact sum_congr (by simp) fun i _ => by simp [viewN, pow_mul]
theorem le_eq : le = Lattice.le := funext fun b => by rw [le, List.map_toArray, ofDigits_eq]; rfl
theorem toLE_eq : toLE = Lattice.toLE := by
  funext n a
  rw [toLE, toList_split, Lattice.toLE, List.map_map]
  refine List.ext_getElem (by simp) fun i _ _ => Fin.ext ?_
  simp [pow_mul]
theorem pack_eq : pack = Lattice.pack := by funext L a; rw [pack, toLE_eq, ofDigits_eq, Lattice.pack]

theorem X_eq : X = Math.Ring.X := Digest.Poly.ext fun u => by simp [X, Math.Ring.X]
theorem shift_eq (j : ℕ) (f : R) : shift j f = X ^ j * f := Digest.Poly.ext fun u => by
  simp only [shift, Digest.Poly.of_apply]
  split_ifs with h h'
  · have := Math.Ring.mul_X_pow_apply f ⟨j, h⟩ u
    have e := Digest.Poly.sub_val u ⟨j, h⟩
    simp only [Fin.le_def, h', if_true, Digest.Poly.sign, one_mul] at this e
    rw [X_eq, mul_comm, this, at', dif_pos (by omega)]
    exact congrArg f (Fin.ext e.symm)
  · have := Math.Ring.mul_X_pow_apply f ⟨j, h⟩ u
    have e := Digest.Poly.sub_val u ⟨j, h⟩
    simp only [Fin.le_def, h', if_false, Digest.Poly.sign, neg_one_mul] at this e
    rw [X_eq, mul_comm, this, at', dif_pos (by omega)]
    exact congrArg (fun k => -f k) (Fin.ext e.symm)
  · rfl
theorem const_eq (c : ℤ) : const c = (c : R) := Digest.Poly.ext fun u => (Math.Ring.intCast_apply c u).symm

theorem digits_sum (B n : ℕ) (d : ℕ → ℕ) (h : ∀ i < n, d i < B) :
    ∑ i ∈ range n, d i * B ^ i < B ^ n ∧ ∀ u < n, (∑ i ∈ range n, d i * B ^ i) / B ^ u % B = d u := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun i => d (i + 1)) fun i hi => h _ (by omega)
    have h0 := h 0 (by omega)
    have e : ∑ i ∈ range (n + 1), d i * B ^ i = d 0 + B * ∑ i ∈ range n, d (i + 1) * B ^ i := by
      rw [sum_range_succ', mul_sum, add_comm]; simp [pow_succ]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    refine ⟨by rw [pow_succ']; nlinarith, fun u hu => ?_⟩
    cases u with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ u =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, zero_add]
      exact b u (by omega)
theorem value_eq (w : ℕ) (a : R) : value w a = ∑ k : Fin 256, a k * (2 ^ w) ^ (k : ℕ) := by
  rw [value, join_eq, sum_range]
  exact sum_congr rfl fun k _ => by simp [at', pow_mul]
theorem unvalue_eq {w : ℕ} (hw : 0 < w) {r : R} (hr : ∀ u, |r u| < 2 ^ (w - 1)) {N : ℤ}
    (hN : N ≡ value w r [ZMOD 2 ^ (256 * w) + 1]) :
    viewP (unvalue w (2 ^ (256 * w) + 1) (join w (fun _ => 2 ^ (w - 1)) 0 256) N) = r := by
  have h2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  let d (i : ℕ) : ℕ := (at' r i + 2 ^ (w - 1)).toNat
  have hd (i : ℕ) (hi : i < 256) : (d i : ℤ) = at' r i + 2 ^ (w - 1) ∧ d i < 2 ^ w := by
    have := abs_lt.1 (hr ⟨i, hi⟩)
    have e : (d i : ℤ) = at' r i + 2 ^ (w - 1) := Int.toNat_of_nonneg (by rw [at', dif_pos hi]; omega)
    refine ⟨e, ?_⟩
    zify; rw [e, h2, at', dif_pos hi]; omega
  obtain ⟨a, b⟩ := digits_sum (2 ^ w) 256 d fun i hi => (hd i hi).2
  have e : (N + join w (fun _ => 2 ^ (w - 1)) 0 256) % (2 ^ (256 * w) + 1) = (∑ i ∈ range 256, d i * (2 ^ w) ^ i : ℕ) := by
    rw [(hN.add_right _).eq]
    have : value w r + join w (fun _ => 2 ^ (w - 1)) 0 256 = (∑ i ∈ range 256, d i * (2 ^ w) ^ i : ℕ) := by
      rw [value, join_eq, join_eq, ← sum_add_distrib]; push_cast
      exact sum_congr rfl fun i hi => by rw [(hd i (mem_range.1 hi)).1, zero_add, pow_mul]; ring
    rw [this]
    refine Int.emod_eq_of_lt (Int.natCast_nonneg _) ?_
    generalize ∑ i ∈ range 256, d i * (2 ^ w) ^ i = s at a
    rw [← pow_mul, mul_comm] at a; exact_mod_cast Nat.lt_succ_of_lt a
  refine Digest.Poly.ext fun u => ?_
  simp only [viewP, unvalue, Digest.Poly.of_apply, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [e, Int.toNat_natCast, viewN_split _ _ u.isLt, pow_mul, b u u.isLt, (hd u u.isLt).1, at', dif_pos u.isLt]
  simp
theorem foldl_add (n : ℕ) (f : Fin n → ℤ) (s : ℤ) : Fin.foldl n (fun s l => s + f l) s = s + ∑ l, f l := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ, ih, Fin.sum_univ_succ, add_assoc]
theorem abs_mul_small {q b : ℤ} {f g : R} (hf : Small q f) (hg : Small b g) (u : Fin 256) : |(f * g) u| ≤ 256 * q * b := by
  refine (Digest.Poly.abs_mul_le f g b (fun v => abs_le.2 (hg v)) u).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · simpa using sum_le_card_nsmul univ (fun v => |f v|) q fun v _ => abs_le.2 (hf v)
  · have := hg 0; omega
@[simp] theorem view_phase {r n n' : ℕ} (F : Fast r n n') (c : R) (z : Vec n') : viewB (F.phase c z) = F.K.phase c z := by
  unfold Fast.phase
  split_ifs with h
  swap; · exact view_tabB _
  obtain ⟨ok, hc, hz⟩ := h
  obtain ⟨hK, hb, hw⟩ := F.hok ok
  funext a i
  simp only [viewB, viewV, Fin.getElem_fin, Vector.getElem_ofFn, F.hM, F.hO, F.ht, F.hA, Fin.eta]
  refine unvalue_eq hw (fun u => lt_of_le_of_lt ?_ hb) ?_
  · rw [Layer.phase, Mat.app, Digest.Poly.add_apply, Digest.Poly.sum_apply, mul_comm c]
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul_small (hK a i).1 hc u) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_card_nsmul _ _ (256 * F.q * F.b) fun l _ => abs_mul_small ((hK a i).2 l) (hz l) u))).trans (le_of_eq ?_))
    simp; ring
  · have hζ : ((2 : ZMod (2 ^ (256 * F.w) + 1)) ^ F.w) ^ 256 = -1 := by
      rw [← pow_mul, mul_comm F.w]
      exact eq_neg_of_add_eq_zero_left (by have := ZMod.natCast_self (2 ^ (256 * F.w) + 1); push_cast at this; exact this)
    have hv (x : R) : ((value F.w x : ℤ) : ZMod (2 ^ (256 * F.w) + 1)) = Math.Ring.ev (Int.castRingHom _) _ hζ x := by
      rw [value_eq, Math.Ring.ev_apply]; simp
    have := (ZMod.intCast_eq_intCast_iff (value F.w c * value F.w (F.K.t a i) + ∑ l, value F.w (F.K.A a i l) * value F.w (z l))
      (value F.w (F.K.phase c z a i)) (2 ^ (256 * F.w) + 1)).1 (by
        push_cast; simp only [hv, Layer.phase, Mat.app, map_add, map_mul, map_sum])
    rw [foldl_add]; exact_mod_cast this
end Vrf.Lattice.Exec

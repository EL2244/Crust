import Validator.ValidatorProofs.Field
/-! Specs of the base definitions; bytes; bits as a basis; the polynomials s^n and X_j. -/
open Finset Polynomial Module
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
/-! ## Bytes -/
@[simp] theorem le_len : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, _ => congrArg (· + 1) (le_len k _)
@[simp] theorem zero_len (n) : (zero n).length = n := List.length_replicate
theorem val_lt : ∀ s : Str, val s < 256 ^ s.length
  | [] => Nat.one_pos
  | b :: s => by have := val_lt s; have := b.2; rw [val, List.length_cons, pow_succ]; omega
theorem val_le : ∀ k n, val (le k n) = n % 256 ^ k
  | 0, n => (Nat.mod_one n).symm
  | k + 1, n => by rw [le, val, val_le, pow_succ', Nat.mod_mul]; rfl
theorem le_val : ∀ s : Str, le s.length (val s) = s
  | [] => rfl
  | b :: s => by
    have := b.2
    rw [List.length_cons, le, val, show (b + 256 * val s) / 256 = val s by omega, le_val s]
    congr 1; exact Fin.ext (by simp)
theorem val_append : ∀ s t : Str, val (s ++ t) = val s + 256 ^ s.length * val t
  | [], _ => by simp [val]
  | b :: s, t => by rw [List.cons_append, val, val_append s t, val, List.length_cons]; ring
@[simp] theorem val_zero : ∀ n, val (zero n) = 0
  | 0 => rfl
  | n + 1 => by have := val_zero n; simp_all [zero, List.replicate_succ, val]
theorem val_inj {s t : Str} (l : s.length = t.length) (e : val s = val t) : s = t := by rw [← le_val s, l, e, le_val]
theorem le_inj {k a b} (ha : a < 256 ^ k) (hb : b < 256 ^ k) (e : le k a = le k b) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← val_le, e, val_le, Nat.mod_eq_of_lt hb]
theorem le_add (j k n) : le (j + k) n = le j n ++ le k (n / 256 ^ j) := val_inj (by simp) (by
  rw [val_append, val_le, val_le, val_le, le_len, pow_add, Nat.mod_mul])
@[simp] theorem le_zero (k) : le k 0 = zero k := val_inj (by simp) (by simp [val_le])
theorem val_take (s : Str) (k) : val (s.take k) = val s % 256 ^ k := by
  rcases le_total s.length k with h | h
  · rw [List.take_of_length_le h, Nat.mod_eq_of_lt ((val_lt s).trans_le (Nat.pow_le_pow_right (by decide) h))]
  · have := val_lt (s.take k)
    conv_rhs => rw [← List.take_append_drop k s, val_append]
    rw [List.length_take_of_le h] at *
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
theorem val_drop (s : Str) (k) : val (s.drop k) = val s / 256 ^ k := by
  rcases le_total s.length k with h | h
  · rw [List.drop_of_length_le h, Nat.div_eq_of_lt ((val_lt s).trans_le (Nat.pow_le_pow_right (by decide) h))]; rfl
  · have := val_lt (s.take k)
    conv_rhs => rw [← List.take_append_drop k s, val_append]
    rw [List.length_take_of_le h] at *
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
/-- Bit z of lane i is bit 64 i + z of the string; the same for words. -/
theorem ubit_lane (s : Str) (i) {z} (h : z < 64) : ubit (lane s i) z = (val s).testBit (64 * i + z) := by
  rw [lane, ubit_ofNat, val_take, val_drop, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [h]; congr 1; omega
theorem bit_word (s : Str) (i) {z} (h : z < 128) : (F.word s i).bit z = (val s).testBit (128 * i + z) := by
  unfold F.bit F.word; split <;> rw [ubit_lane _ _ (by omega)] <;> congr 1 <;> omega
theorem lane_toNat (s : Str) (i) : (lane s i).toNat = val ((s.drop (8 * i)).take 8) := by
  rw [lane, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  exact (val_lt _).trans_le (Nat.pow_le_pow_right (n := 256) (by decide) (List.length_take_le 8 _))
theorem word_eq (s : Str) (i) : F.word s i = F.ofNat (val (s.drop (16 * i))) := F.ext_bit fun z h => by
  rw [bit_word _ _ h, F.bit_ofNat, val_drop, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_div_two_pow]; simp [h]; congr 1; omega
theorem val_bytes (a : F) : val a.bytes = a.toNat := by
  rw [F.bytes, val_append, val_le, val_le, Nat.mod_eq_of_lt (b := 256 ^ 8) a.lo.toNat_lt, Nat.mod_eq_of_lt (b := 256 ^ 8) a.hi.toNat_lt, le_len]; rfl
@[simp] theorem bytes_len (a : F) : a.bytes.length = 16 := by simp [F.bytes]
/-- Words of 16 bytes are elements of F. -/
def wordEquiv : Wd 16 ≃ F := ⟨fun s => F.word s.1 0, fun a => ⟨_, bytes_len a⟩, fun s => Subtype.ext (val_inj (by simp [s.2]) (by
  have := val_lt s.1
  rw [s.2] at this
  simp only [val_bytes, word_eq, F.toNat_ofNat]; exact Nat.mod_eq_of_lt this)), fun a => by simp [word_eq, val_bytes]⟩
@[simp] theorem H_len (s : Str) : (H s).length = 64 := xof_len ..
/-! ## Arrays -/
@[simp] theorem F.default_eq : (default : F) = 0 := rfl
theorem sum_eq (n f) : ByteValidator.sum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih, ByteValidator.sum, Nat.fold_succ]; rfl
theorem prod_eq (n f) : ByteValidator.prod n f = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ← ih, ByteValidator.prod, Nat.fold_succ]; rfl
@[simp] theorem tab_size {α} (n) (f : ℕ → α) : (tab n f).size = n := Array.size_ofFn
theorem tab_get {α} [Inhabited α] {n i} (f : ℕ → α) (h : i < n) : (tab n f)[i]! = f i := by simp [tab, h]
theorem tab_get' (n i) (f : ℕ → F) : (tab n f)[i]! = if i < n then f i else 0 := by split <;> simp [tab, *]
theorem get_ge {a : V} {i} (h : a.size ≤ i) : a[i]! = 0 := by simp [h]
theorem get_append {α} [Inhabited α] (a b : Array α) (i) : (a ++ b)[i]! = if i < a.size then a[i]! else b[i - a.size]! := by
  by_cases h : i < a.size <;> simp only [getElem!_def, Array.getElem?_append, h, if_true, if_false]
theorem get_map {α β} [Inhabited α] [Inhabited β] (f : α → β) {a : Array α} {i} (h : i < a.size) : (a.map f)[i]! = f a[i]! := by simp [h]
theorem dot_eq (a b n) : dot a b n = ∑ i ∈ range n, a[i]! * b[i]! := sum_eq _ _
theorem dotAt_eq (a o b p n) : dotAt a o b p n = ∑ i ∈ range n, a[o + i]! * b[p + i]! := sum_eq _ _
theorem frob_eq (a : F) (n) : a.frob n = a ^ 2 ^ n := by
  induction n generalizing a with
  | zero => exact (pow_one a).symm
  | succ n ih => rw [F.frob, ih, ← pow_two, ← pow_mul, pow_succ']
theorem pow_eq (a : F) (n) : a.pow n = a ^ n := by
  induction n with
  | zero => exact (pow_zero a).symm
  | succ n ih => rw [F.pow, ih, pow_succ]
@[simp] theorem tens_size (p q c n) : (tens p q c n).size = 2 ^ n := by induction n <;> simp [tens, pow_succ, mul_two, *]
theorem tens_get (p q c) {n i} (h : i < 2 ^ n) : (tens p q c n)[i]! = c * ∏ b ∈ range n, if i.testBit b then q b else p b := by
  induction n generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            simp [tens]
  | succ n ih =>
    rw [tens, get_append, Array.size_map, tens_size, prod_range_succ, ← mul_assoc]
    split
    · rw [get_map _ (by simpa), ih ‹_›, Nat.testBit_lt_two_pow ‹_›]; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ‹_›)
      have l : j < 2 ^ n := by omega
      rw [Nat.add_sub_cancel_left, get_map _ (by simpa), ih l, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow l]
      congr 2; exact prod_congr rfl fun b m => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp m)]
theorem pwt_eq (q c n) : pwt q c n = tens (fun _ => 1) q c n := by induction n <;> simp [pwt, tens, *]
theorem eqt_eq (q c n) : eqt q c n = tens (fun b => 1 + q b) q c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [eqt, tens, ih]; congr 1; ext <;> simp [mul_add]
@[simp] theorem pwt_size (q c n) : (pwt q c n).size = 2 ^ n := by simp [pwt_eq]
@[simp] theorem eqt_size (q c n) : (eqt q c n).size = 2 ^ n := by simp [eqt_eq]
theorem pwt_get (q c) {n i} (h : i < 2 ^ n) : (pwt q c n)[i]! = c * ∏ b ∈ range n, if i.testBit b then q b else 1 := by rw [pwt_eq, tens_get _ _ _ h]
theorem eqt_get (q c) {n i} (h : i < 2 ^ n) : (eqt q c n)[i]! = c * ∏ b ∈ range n, if i.testBit b then q b else 1 - q b := by
  simp only [eqt_eq, tens_get _ _ _ h, CharTwo.sub_eq_add]
theorem binv_get (a : V) (i : ℕ) : (binv a)[i]! = a[i]!⁻¹ := by by_cases h : i < a.size <;> simp [binv, h]
@[simp] theorem binv_size (a : V) : (binv a).size = a.size := Array.size_map
theorem words_eq (s n) : words s n = tab n (F.word s) := by
  have : ∀ n s o, wordsGo n s o = o ++ tab n (F.word s) := fun n => by
    induction n with
    | zero => simp [wordsGo, tab]
    | succ n ih =>
      intro s o
      rw [wordsGo, ih, tab, tab, Array.ofFn_succ', Array.push_eq_append, Array.append_assoc]
      congr 3; ext i; simp only [word_eq, List.drop_drop, Fin.val_succ]; congr 3; omega
  simp [words, this]
theorem lg_eq (n) : lg n = Nat.clog 2 n := by
  unfold lg; split
  · rw [Nat.clog_of_right_le_one ‹_›]
  · refine le_antisymm (Nat.succ_le_of_lt ((Nat.log2_lt (by omega)).mpr ?_)) ((Nat.clog_le_iff_le_pow one_lt_two).mpr ?_)
    · have := Nat.le_pow_clog one_lt_two n; omega
    · have := @Nat.lt_log2_self (n - 1); omega
/-! ## Bits -/
def b2 (b : Bool) : F2 := if b then 1 else 0
theorem b2_xor (a b : Bool) : b2 (a ^^ b) = b2 a + b2 b := by cases a <;> cases b <;> rfl
theorem b2_and (a b : Bool) : b2 (a && b) = b2 a * b2 b := by cases a <;> cases b <;> rfl
theorem b2_not (a : Bool) : b2 (!a) = b2 a + 1 := by cases a <;> rfl
theorem b2_inj : Function.Injective b2 := by decide
theorem b2_smul {M : Type} [AddCommGroup M] [Module F2 M] (b : Bool) (x : M) : b2 b • x = if b then x else 0 := by cases b <;> simp [b2]
theorem map_b2 {R : Type} [CommRing R] [Algebra F2 R] (b : Bool) : algebraMap F2 R (b2 b) = if b then 1 else 0 := by cases b <;> simp [b2]
theorem ofBool_eq (b : Bool) : F.ofBool b = algebraMap F2 F (b2 b) := (map_b2 b).symm
theorem b2_dec (x : F2) : b2 (x = 1) = x := by revert x; decide
/-- The bits of an element. -/
noncomputable def bitsL : F ≃ₗ[F2] (Fin 128 → F2) :=
  let f : F →+ Fin 128 → F2 := .mk' (fun a i => b2 (a.bit i)) fun a b => funext fun i => by rw [F.bit_add, b2_xor]; rfl
  .ofBijective (f.toZModLinearMap 2) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b e => F.ext_bit fun i h => b2_inj (congrFun e ⟨i, h⟩), by simp [F.card]⟩)
theorem bitsL_apply (a : F) (i) : bitsL a i = b2 (a.bit i) := rfl
noncomputable def xB : Basis (Fin 128) F2 F := .ofEquivFun bitsL
theorem xB_repr (a : F) (i) : xB.repr a i = b2 (a.bit i) := rfl
theorem xB_apply (i) : xB i = F.xb i := xB.repr.injective (Finsupp.ext fun j => by
  rw [xB.repr_self, xB_repr, F.bit_xb _ i.2, Finsupp.single_apply]; simp [b2, Fin.ext_iff])
theorem rankF : finrank F2 F = 128 := by simp [finrank_eq_card_basis xB]
theorem xb_pow {i} (h : i < 128) : F.xb i = F.xb 1 ^ i := F.ev_inj (by
  have : ∀ n, F.ev (AdjoinRoot.root F.fpol) (F.xb 1 ^ n) = .root F.fpol ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, F.ev_one]
    | succ n ih => rw [pow_succ, F.ev_mul F.root_eq, ih, F.ev_xb _ (by decide), pow_one, pow_succ]
  rw [this, F.ev_xb _ h])
theorem linN_eq (im n a) : linN im n a = ∑ i ∈ range n, b2 (a.bit i) • im[i]! := by simp only [linN, sum_eq, b2_smul]
theorem span_eq (a n q) : span a n q = ∑ i ∈ range n, b2 (q.testBit i) • a[i]! := by simp only [span, sum_eq, b2_smul]
/-- linMap im as a linear map. -/
noncomputable def linL (im : V) : F →ₗ[F2] F := xB.constr F2 fun i => im[i.1]!
theorem linL_apply (im a) : linL im a = linMap im a := by rw [linL, Basis.constr_apply_fintype, linMap, linN_eq, sum_range]; rfl
theorem linMap_xb (im : V) {i} (h : i < 128) : linMap im (F.xb i) = im[i]! := by
  rw [← linL_apply, show F.xb i = xB ⟨i, h⟩ from (xB_apply ⟨i, h⟩).symm, linL, Basis.constr_basis]
theorem span_xor (c n p q) : span c n (p ^^^ q) = span c n p + span c n q := by
  simp only [span_eq, Nat.testBit_xor, b2_xor, add_smul, sum_add_distrib]
theorem span_inj {a : V} {n} (li : LinearIndependent F2 fun i : Fin n => a[i.1]!) {p q} (hp : p < 2 ^ n) (hq : q < 2 ^ n)
    (e : span a n p = span a n q) : p = q := Nat.eq_of_testBit_eq fun i => by
  rcases lt_or_ge i n with h | h
  · rw [span_eq, span_eq, sum_range, sum_range] at e
    exact b2_inj (Fintype.linearIndependent_iffₛ.mp li _ _ e ⟨i, h⟩)
  · have := Nat.pow_le_pow_right two_pos h
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
/-! ## s^n and X_j -/
noncomputable def sP : ℕ → F2[X]
  | 0 => X
  | n + 1 => sP n ^ 2 + sP n
theorem sP_monic : ∀ n, (sP n).Monic ∧ (sP n).natDegree = 2 ^ n
  | 0 => ⟨monic_X, natDegree_X⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := sP_monic n
    have d : (sP n ^ 2).natDegree = 2 ^ (n + 1) := by rw [a.natDegree_pow, b, pow_succ']
    have l : (sP n).natDegree < (sP n ^ 2).natDegree := by rw [b, d]; exact Nat.pow_lt_pow_right one_lt_two n.lt_succ_self
    exact ⟨(a.pow 2).add_of_left (degree_lt_degree l), (natDegree_add_eq_left_of_natDegree_lt l).trans d⟩
theorem sP_add (m) : ∀ n, sP (m + n) = (sP n).comp (sP m)
  | 0 => X_comp.symm
  | n + 1 => by rw [← add_assoc, sP, sP, sP_add m n, add_comp, pow_comp]
theorem sb_eq (x : F) : ∀ n, sb x n = aeval x (sP n)
  | 0 => (aeval_X x).symm
  | n + 1 => by simp only [sb, sP, sb_eq x n, map_add, map_pow, pow_two, map_mul]
theorem sP_lin {R : Type} [CommRing R] [CharP R 2] [Algebra F2 R] (x y : R) : ∀ n, aeval (x + y) (sP n) = aeval x (sP n) + aeval y (sP n)
  | 0 => by simp [sP]
  | n + 1 => by simp only [sP, map_add, map_pow, sP_lin x y n, CharTwo.add_sq]; ring
theorem sb_add (x y : F) (n) : sb (x + y) n = sb x n + sb y n := by simp only [sb_eq, sP_lin]
theorem sb_sb (x : F) (m n) : sb (sb x m) n = sb x (m + n) := by rw [sb_eq, sb_eq, sb_eq, sP_add, aeval_comp]
@[simp] theorem sb_zero : ∀ n, sb 0 n = 0
  | 0 => rfl
  | n + 1 => by simp [sb, sb_zero n]
/-- X_j -/
noncomputable def Xp (j : ℕ) : F2[X] := ∏ b ∈ range j, if j.testBit b then sP b else 1
theorem Xp_eq {j n} (h : j < 2 ^ n) : Xp j = ∏ b ∈ range n, if j.testBit b then sP b else 1 := by
  have k : ∀ {a b}, a ≤ b → j < 2 ^ a → (∏ b ∈ range a, if j.testBit b then sP b else 1) = ∏ b ∈ range b, if j.testBit b then sP b else 1 :=
    fun l h => prod_subset (range_mono l) fun x _ m => if_neg (by
      rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by simpa using m)))]; simp)
  exact (le_total j n).elim (k · j.lt_two_pow_self) fun l => (k l h).symm
theorem sum_bits (j) : ∀ n, (∑ b ∈ range n, if j.testBit b then 2 ^ b else 0) = j % 2 ^ n
  | 0 => (Nat.mod_one j).symm
  | n + 1 => by
    rw [sum_range_succ, sum_bits j n, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ n) with e | e <;> simp [e]
theorem Xp_monic (j) : (Xp j).Monic ∧ (Xp j).natDegree = j := by
  have m : ∀ b ∈ range j, (if j.testBit b then sP b else 1).Monic := fun b _ => by split; exacts [(sP_monic b).1, monic_one]
  refine ⟨monic_prod_of_monic _ _ m, (natDegree_prod_of_monic _ _ m).trans ?_⟩
  rw [← Nat.mod_eq_of_lt j.lt_two_pow_self, ← sum_bits, sum_bits, Nat.mod_eq_of_lt j.lt_two_pow_self]
  refine Eq.trans (sum_congr rfl fun b _ => ?_) ((sum_bits j j).trans (Nat.mod_eq_of_lt j.lt_two_pow_self))
  split; exacts [(sP_monic b).2, natDegree_one]
/-- X_(u + 2^m h) = X_u · X_h(s^m). -/
theorem Xp_split {u m} (h) (l : u < 2 ^ m) : Xp (2 ^ m * h + u) = Xp u * (Xp h).comp (sP m) := by
  have : 2 ^ m * h + u < 2 ^ (m + h) := by have := h.lt_two_pow_self; rw [pow_add]; nlinarith
  rw [Xp_eq this, prod_range_add, Xp_eq l, Xp, Polynomial.prod_comp]
  congr 1 <;> refine prod_congr rfl fun b k => ?_ <;> rw [Nat.testBit_two_pow_mul_add _ l]
  · rw [if_pos (mem_range.mp k)]
  · rw [if_neg (by omega : ¬ m + b < m), Nat.add_sub_cancel_left, sP_add]; split <;> simp
theorem Xp_two_pow (m) : Xp (2 ^ m) = sP m := by
  have := Xp_split (u := 0) (m := m) 1 (by positivity)
  simpa [Xp, sP] using this
@[simp] theorem Xt_size (x c n) : (Xt x c n).size = 2 ^ n := pwt_size _ _ _
theorem Xt_get (x c) {n j} (h : j < 2 ^ n) : (Xt x c n)[j]! = c * aeval x (Xp j) := by
  rw [Xt, pwt_get _ _ h, Xp_eq h, map_prod]
  congr 1; exact prod_congr rfl fun b m => by rw [tab_get _ (mem_range.mp m), sb_eq]; split <;> simp
section
variable (R : Type) [Field R] [Algebra F2 R]
theorem Xp_deg (j) : ((Xp j).map (algebraMap F2 R)).degree = j := by
  rw [degree_map, degree_eq_natDegree (Xp_monic j).1.ne_zero, (Xp_monic j).2]
/-- The basis X_j of R[X], and its coordinates. -/
noncomputable def novB : Basis ℕ R R[X] := Sequence.basis ⟨fun j => (Xp j).map (algebraMap F2 R), Xp_deg R⟩ fun j =>
  ((Xp_monic j).1.map (algebraMap F2 R)).leadingCoeff.symm ▸ isUnit_one
theorem novB_apply (j) : novB R j = (Xp j).map (algebraMap F2 R) := Sequence.basis_eq_self _ _ _
noncomputable def cf (j : ℕ) : R[X] →ₗ[R] R := (novB R).coord j
variable {R}
theorem cf_Xp (i j) : cf R j ((Xp i).map (algebraMap F2 R)) = if i = j then 1 else 0 := by
  rw [← novB_apply, cf, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
theorem cf_map {S : Type} [Field S] [Algebra F2 S] [Algebra R S] [IsScalarTower F2 R S] (j) (g : R[X]) :
    cf S j (g.map (algebraMap R S)) = algebraMap R S (cf R j g) :=
  LinearMap.congr_fun ((novB R).ext (f₁ := (cf S j).restrictScalars R ∘ₗ (mapAlg R S).toLinearMap) (f₂ := Algebra.linearMap R S ∘ₗ cf R j) fun i => by
    simp [novB_apply, mapAlg_eq_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, cf_Xp, apply_ite]) g |>.symm ▸ by simp [mapAlg_eq_map]
theorem cf_sum (n) (c : ℕ → R) (j) : cf R j (∑ i ∈ range n, C (c i) * (Xp i).map (algebraMap F2 R)) = if j < n then c j else 0 := by
  simp [← smul_eq_C_mul, cf_Xp]
theorem nov_deg (n) (c : ℕ → R) : (∑ i ∈ range n, C (c i) * (Xp i).map (algebraMap F2 R)).degree < n :=
  mem_degreeLT.mp (Submodule.sum_mem _ fun i m => by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (by rw [Xp_deg]; exact_mod_cast mem_range.mp m)))
theorem nov_expand {n : ℕ} {g : R[X]} (h : g.degree < n) : g = ∑ i ∈ range n, C (cf R i g) * (Xp i).map (algebraMap F2 R) := by
  suffices ∃ c : ℕ → R, g = ∑ i ∈ range n, C (c i) * (Xp i).map (algebraMap F2 R) by
    obtain ⟨c, rfl⟩ := this
    exact sum_congr rfl fun i m => by rw [cf_sum, if_pos (mem_range.mp m)]
  induction n generalizing g with
  | zero => exact ⟨0, by simpa using h⟩
  | succ n ih =>
    have m : ((Xp n).map (algebraMap F2 R)).coeff n = 1 := by
      rw [coeff_map, ← map_one (algebraMap F2 R), ← (Xp_monic n).1.coeff_natDegree, (Xp_monic n).2]
    obtain ⟨c, e⟩ := ih (g := g - C (g.coeff n) * (Xp n).map (algebraMap F2 R)) ((degree_lt_iff_coeff_zero _ _).mpr fun k l => by
      rw [coeff_sub, coeff_C_mul]
      rcases l.eq_or_lt with rfl | l
      · rw [m, mul_one, sub_self]
      · rw [(degree_lt_iff_coeff_zero _ _).mp h k l, coeff_eq_zero_of_degree_lt (n := k) (by rw [Xp_deg]; exact_mod_cast l), mul_zero, sub_zero])
    refine ⟨Function.update c n (g.coeff n), ?_⟩
    rw [sum_range_succ, Function.update_self, ← sub_eq_iff_eq_add, e]
    exact sum_congr rfl fun i k => by rw [Function.update_of_ne (mem_range.mp k).ne]
theorem cf_ge {n j : ℕ} {g : R[X]} (h : g.degree < n) (l : n ≤ j) : cf R j g = 0 := by rw [nov_expand h, cf_sum, if_neg l.not_gt]
end
end ByteValidator

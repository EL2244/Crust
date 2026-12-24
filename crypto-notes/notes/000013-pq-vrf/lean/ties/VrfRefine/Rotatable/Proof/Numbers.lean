import VrfRefine.Rotatable.Proof.Abs
/-! # Numbers and their bits -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)

theorem eq_of_bit {x y : ℕ} (h : ∀ i, bit x i = bit y i) : x = y := Nat.eq_of_testBit_eq fun i => by
  have := h i
  simp only [bit] at this
  revert this; cases x.testBit i <;> cases y.testBit i <;> simp
theorem bit_zero (i : ℕ) : bit 0 i = 0 := by simp [bit]
theorem bit_val (x i : ℕ) : (bit x i).val = x / 2 ^ i % 2 := by
  rw [← Nat.toNat_testBit, bit]; cases x.testBit i <;> rfl
theorem bit_mod (x n i : ℕ) : bit (x % 2 ^ n) i = if i < n then bit x i else 0 := by
  by_cases h : i < n <;> simp [bit, Nat.testBit_mod_two_pow, h]
theorem bit_div (x a i : ℕ) : bit (x / 2 ^ a) i = bit x (a + i) := by rw [bit, Nat.testBit_div_two_pow, Nat.add_comm]; rfl
theorem bit_field (x a n i : ℕ) : bit (field x a n) i = if i < n then bit x (a + i) else 0 := by rw [field, bit_mod, bit_div]
theorem bit_mul_pow (x a i : ℕ) : bit (x * 2 ^ a) i = if a ≤ i then bit x (i - a) else 0 := by
  by_cases h : a ≤ i <;> simp [bit, Nat.testBit_mul_two_pow, h]
theorem bit_and (x y i : ℕ) : bit (x &&& y) i = bit x i * bit y i := by
  unfold bit; rw [Nat.testBit_and]; cases x.testBit i <;> cases y.testBit i <;> rfl
theorem bit_val_self (v : F2) (i : ℕ) : bit v.val i = if i = 0 then v else 0 := by
  split
  · subst_vars; revert v; decide
  · exact bit_of_lt (k := 1) v.val_lt (by omega)
theorem bit_single (v : F2) (a i : ℕ) : bit (v.val * 2 ^ a) i = if i = a then v else 0 := by
  rw [bit_mul_pow, bit_val_self]; split_ifs <;> first | rfl | omega
theorem bit_add {a k : ℕ} (h : a < 2 ^ k) (b i : ℕ) : bit (a + 2 ^ k * b) i = if i < k then bit a i else bit b (i - k) := by
  rw [Nat.add_comm, bit, Nat.testBit_two_pow_mul_add _ h]; split_ifs <;> simp_all [bit]
theorem lt_of_bit {x n : ℕ} (h : ∀ i, n ≤ i → bit x i = 0) : x < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun i l => by
  have := h i l
  rw [bit] at this; revert this; cases x.testBit i <;> simp
theorem add_eq_xor {x y : ℕ} (h : ∀ i, bit x i = 0 ∨ bit y i = 0) : x + y = x ^^^ y := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit a x ih =>
    cases y using Nat.binaryRec with
    | zero => simp
    | bit b y =>
      have := ih (y := y) fun i => by simpa [bit, Nat.testBit_bit_succ] using h (i + 1)
      have h0 := h 0
      rw [Nat.xor_bit, ← this]
      cases a <;> cases b <;> simp_all [bit, Nat.bit_val] <;> omega
theorem bit_sum {ι : Type} {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι) (s : Finset ι) (i : ℕ) :
    bit (∑ k ∈ s, (b k).val * 2 ^ pos k) i = ∑ k ∈ s, if i = pos k then b k else 0 := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [bit]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, add_eq_xor, bit_xor, ih, bit_single]
    intro j
    rw [bit_single, ih]
    by_cases c : j = pos a
    · exact .inr (Finset.sum_eq_zero fun k hk => if_neg fun e => n (h (c.symm.trans e) ▸ hk))
    · exact .inl (if_neg c)
theorem bit_numb {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι) (k : ι) : bit (numb pos b) (pos k) = b k := by
  rw [numb, bit_sum h, Finset.sum_eq_single k (fun j _ n => if_neg fun e => n (h e).symm) (by simp), if_pos rfl]
theorem bit_numb_of_not {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι) {i : ℕ} (n : ∀ k, pos k ≠ i) :
    bit (numb pos b) i = 0 := by
  rw [numb, bit_sum h]; exact Finset.sum_eq_zero fun k _ => if_neg (n k).symm
/-- A number below 2^n is fixed by its bits at places that fill the range below n. -/
theorem numb_bits {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) {n x : ℕ} (onto : ∀ i < n, ∃ k, pos k = i)
    (into : ∀ k, pos k < n) : numb pos (bits pos x) = x % 2 ^ n := eq_of_bit fun i => by
  rw [bit_mod]; split
  · obtain ⟨k, rfl⟩ := onto i ‹_›
    rw [bit_numb h]; rfl
  · exact bit_numb_of_not h _ fun k e => by have := into k; omega
theorem numb_lt {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) {n : ℕ} (into : ∀ k, pos k < n) (b : Bits ι) :
    numb pos b < 2 ^ n := lt_of_bit fun i l => bit_numb_of_not h _ fun k e => by have := into k; omega
theorem bits_numb {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι) : bits pos (numb pos b) = b :=
  funext (bit_numb h b)

/-! ## Digits -/
theorem bit_ofDigits {w : ℕ} (hw : 0 < w) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    bit (Nat.ofDigits (2 ^ w) l) i = bit (l.getD (i / w) 0) (i % w) := by
  induction l generalizing i with
  | nil => simp [bit]
  | cons a l ih =>
    rw [Nat.ofDigits_cons, bit_add (h a (by simp)), ih fun x m => h x (by simp [m])]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [Nat.div_eq_sub_div (a := i) hw (by omega), Nat.mod_eq_sub_mod (a := i) (by omega)]; rfl
theorem ofDigits_lt {w : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ w) : Nat.ofDigits (2 ^ w) l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x m => h x (by simp [m])
    have := h a (by simp)
    rw [Nat.ofDigits_cons, List.length_cons, Nat.mul_succ, pow_add]; nlinarith
theorem nats_lt {ty} (l : List (UScalar ty)) : ∀ x ∈ nats l, x < 2 ^ ty.numBits := fun x m => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
  exact y.hBounds
theorem nats_getD {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l).getD i 0 = l[i]!.val := by
  simp only [nats, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> simp
theorem bit_num (l : List U64) (i : ℕ) : bit (num l) i = bit l[i / 64]!.val (i % 64) := by
  rw [num, bit_ofDigits (w := 64) (by omega) _ (nats_lt l), nats_getD]
theorem num_lt (l : List U64) : num l < 2 ^ (64 * l.length) := by simpa only [num, Rust.nats_length] using ofDigits_lt (w := 64) _ (nats_lt l)
@[simp] theorem num_nil : num [] = 0 := rfl
theorem num_cons (a : U64) (l : List U64) : num (a :: l) = a.val + 2 ^ 64 * num l := Nat.ofDigits_cons
theorem num_append (a b : List U64) : num (a ++ b) = num a + 2 ^ (64 * a.length) * num b := by
  simp [num, Nat.ofDigits_append, pow_mul]
theorem num_word (l : List U64) (j : ℕ) : l[j]!.val = field (num l) (64 * j) 64 := eq_of_bit fun i => by
  rw [bit_field, bit_num]; split
  · rw [show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega]
  · exact bit_of_lt (k := 64) l[j]!.hBounds (by omega)
theorem num_inj {a b : List U64} (l : a.length = b.length) (h : num a = num b) : a = b := by
  refine List.ext_getElem l fun i h1 h2 => UScalar.eq_of_val_eq ?_
  rw [← getElem!_pos a i, ← getElem!_pos b i, num_word, num_word, h]
theorem bit_word (x : U64) {i : ℕ} (h : 64 ≤ i) : bit x.val i = 0 := bit_of_lt (k := 64) x.hBounds h
theorem bit_num_set (l : List U64) {j : ℕ} (h : j < l.length) (y : U64) (i : ℕ) :
    bit (num (l.set j y)) i = if i / 64 = j then bit y.val (i % 64) else bit (num l) i := by
  rw [bit_num, bit_num]; split
  · subst_vars; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem num_set_xor (l : List U64) {j : ℕ} (h : j < l.length) {y : U64} {v : ℕ} (hv : v < 2 ^ 64) (e : y.val = l[j].val ^^^ v) :
    num (l.set j y) = num l ^^^ v * 2 ^ (64 * j) := eq_of_bit fun i => by
  rw [bit_num_set l h, bit_xor, bit_mul_pow, e, bit_xor]
  by_cases c : i / 64 = j
  · rw [if_pos c, if_pos (by omega), bit_num, c, getElem!_pos l j h, show i - 64 * j = i % 64 by omega]
  · rw [if_neg c]; split
    · rw [bit_of_lt hv (by omega), add_zero]
    · rw [add_zero]
theorem num_take (l : List U64) (n : ℕ) : num (l.take n) = num l % 2 ^ (64 * n) := eq_of_bit fun i => by
  rw [bit_mod, bit_num, bit_num]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take]
  by_cases c : i < 64 * n
  · rw [if_pos c, if_pos (by omega)]
  · rw [if_neg c, if_neg (by omega)]; simp [bit]
theorem num_drop (l : List U64) (n : ℕ) : num (l.drop n) = num l / 2 ^ (64 * n) := eq_of_bit fun i => by
  rw [bit_div, bit_num, bit_num, show (64 * n + i) / 64 = n + i / 64 by omega, show (64 * n + i) % 64 = i % 64 by omega]
  simp [List.getElem!_eq_getElem?_getD]
theorem num_zeros (n : ℕ) : num (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, num_cons, ih]; rfl
/-- One more bit of a remainder. -/
theorem mod_succ_xor (x n : ℕ) : x % 2 ^ (n + 1) = x % 2 ^ n ^^^ (bit x n).val * 2 ^ n := eq_of_bit fun i => by
  rw [bit_xor, bit_mod, bit_mod, bit_single]
  split_ifs <;> first | omega | simp [*]
theorem xor_mul_pow (x y a : ℕ) : (x ^^^ y) * 2 ^ a = x * 2 ^ a ^^^ y * 2 ^ a := eq_of_bit fun i => by
  simp only [bit_xor, bit_mul_pow]; split <;> simp
theorem number_eq : number = Rust.number := rfl
theorem le_eq : le = Rust.le := rfl
theorem bit_number (b : Bytes) (i : ℕ) : bit (number b) i = bit (b.getD (i / 8) 0).val (i % 8) := by
  refine (bit_ofDigits (w := 8) (by omega) (b.map Fin.val) (by simp) i).trans ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases b[i / 8]? <;> rfl
theorem number_lt (b : Bytes) : number b < 2 ^ (8 * b.length) := by rw [pow_mul]; exact Rust.number_lt b
@[simp] theorem le_length (n k : ℕ) : (le n k).length = n := Rust.le_length n k
theorem number_le (n k : ℕ) : number (le n k) = k % 2 ^ (8 * n) := by rw [pow_mul]; exact Rust.number_le n k
theorem number_byte (l : Bytes) (j : ℕ) : (l.getD j 0).val = field (number l) (8 * j) 8 := eq_of_bit fun i => by
  rw [bit_field, bit_number]; split
  · rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]
  · exact bit_of_lt (k := 8) (l.getD j 0).2 (by omega)
theorem number_inj {a b : Bytes} (l : a.length = b.length) (h : number a = number b) : a = b := by
  refine List.ext_getElem l fun i h1 h2 => Fin.ext ?_
  rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0, number_byte, number_byte, h]
theorem le_number (b : Bytes) : le b.length (number b) = b :=
  number_inj (le_length ..) (by rw [number_le, Nat.mod_eq_of_lt (number_lt b)])
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 2 ^ (8 * a.length) * number b := by
  simp [number, Nat.ofDigits_append, pow_mul]
theorem number_part (b : Bytes) (a n : ℕ) : number ((b.drop a).take n) = field (number b) (8 * a) (8 * n) := eq_of_bit fun i => by
  rw [bit_field, bit_number, bit_number]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  by_cases c : i < 8 * n
  · rw [if_pos c, if_pos (by omega), show (8 * a + i) / 8 = a + i / 8 by omega, show (8 * a + i) % 8 = i % 8 by omega]
  · rw [if_neg c, if_neg (by omega)]; exact bit_zero _
theorem le_mod (n k : ℕ) : le n (k % 2 ^ (8 * n)) = le n k := number_inj (by simp) (by simp [number_le])
theorem le_add (m n k : ℕ) : le (m + n) k = le m k ++ le n (k / 2 ^ (8 * m)) := number_inj (by simp) <| by
  rw [number_append, number_le, number_le, number_le, le_length, Nat.mul_add, pow_add, Nat.mod_mul]
theorem field_lt (x a n : ℕ) : field x a n < 2 ^ n := Nat.mod_lt _ (by positivity)
theorem field_field (x a n b m : ℕ) (h : b + m ≤ n) : field (field x a n) b m = field x (a + b) m := eq_of_bit fun i => by
  simp only [bit_field]; split
  · rw [if_pos (by omega), Nat.add_assoc]
  · rfl
end VrfRefine.Rotatable

import Validator.ValidatorProofs.Bits
/-! Fields of bit rows as numbers and strings; adders, comparisons, one-hot words. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
def fld (y : ℕ → F2) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => fld y s n + 2 ^ n * (y (s + n)).val
variable {y y' : ℕ → F2} {s t m n : ℕ}
theorem fld_succ (y s n) : fld y s (n + 1) = fld y s n + 2 ^ n * (y (s + n)).val := rfl
theorem fld_one (y s) : fld y s 1 = (y s).val := by simp [fld]
theorem fld_lt (y s) : ∀ n, fld y s n < 2 ^ n
  | 0 => one_pos
  | n + 1 => by have := fld_lt y s n; have := (y (s + n)).val_lt; rw [fld_succ, pow_succ]; nlinarith
theorem fld_add (y s m) : ∀ n, fld y s (m + n) = fld y s m + 2 ^ m * fld y (s + m) n
  | 0 => rfl
  | n + 1 => by rw [← add_assoc, fld_succ, fld_add y s m n, fld_succ, add_assoc s]; ring
theorem fld_ext : ∀ {n}, (∀ j < n, y (s + j) = y' (t + j)) → fld y s n = fld y' t n
  | 0, _ => rfl
  | n + 1, h => by rw [fld_succ, fld_succ, h n n.lt_succ_self, fld_ext fun j l => h j (l.trans n.lt_succ_self)]
theorem tb_val (N j) : (tb N j).val = N / 2 ^ j % 2 := by
  rw [tb, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ j) with e | e <;> rw [e] <;> rfl
theorem fld_tb (N s) : ∀ n, fld (tb N) s n = N / 2 ^ s % 2 ^ n
  | 0 => (Nat.mod_one _).symm
  | n + 1 => by rw [fld_succ, fld_tb N s n, tb_val, Nat.mod_pow_succ, Nat.div_div_eq_div_mul, pow_add]
theorem fld_sub (o) (h : o + m ≤ n) : fld y (s + o) m = fld y s n / 2 ^ o % 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, fld_add, fld_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (fld_lt ..), zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (fld_lt ..)]
theorem tb_fld {j} (h : j < n) : tb (fld y s n) j = y (s + j) := ZMod.val_injective 2 (by
  rw [tb_val, ← fld_one, fld_sub (n := n) j h, pow_one])
theorem fld_bit {j} (e : fld y s n = fld y' t n) (h : j < n) : y (s + j) = y' (t + j) := by rw [← tb_fld (y := y) h, e, tb_fld h]
theorem fld_zero (h : ∀ j < n, y (s + j) = 0) : fld y s n = 0 :=
  (fld_ext (y' := tb 0) (t := 0) fun j l => (h j l).trans (by simp [tb, b2])).trans (by simp [fld_tb])
theorem fld_k {w} (h : ∀ j < n, y (s + j) = tb w j) : fld y s n = w % 2 ^ n :=
  (fld_ext (y' := tb w) (t := 0) fun j l => (h j l).trans (by simp)).trans (by simp [fld_tb])
theorem fld_pad (e : fld y (s + m) n = 0) : fld y s (m + n) = fld y s m := by rw [fld_add, e]; rfl
theorem tb_xor (a b j) : tb (a ^^^ b) j = tb a j + tb b j := by rw [tb, Nat.testBit_xor, b2_xor]; rfl
theorem tb_ones {j} (h : j < n) : tb (2 ^ n - 1) j = 1 := by rw [tb, Nat.testBit_two_pow_sub_one, decide_eq_true h]; rfl
theorem adder {P Q G x z : ℕ → F2} : ∀ {n}, (∀ j < n, G j = P j * Q j ∧ x j = P j + ∑ i ∈ range j, G i ∧ y j = Q j + ∑ i ∈ range j, G i ∧
    z j = P j + (Q j + ∑ i ∈ range j, G i)) → fld x 0 n + fld y 0 n = fld z 0 n + 2 ^ n * (∑ i ∈ range n, G i).val
  | 0, _ => rfl
  | n + 1, h => by
    have ih := adder fun j l => h j (l.trans n.lt_succ_self)
    obtain ⟨a, b, c, d⟩ := h n n.lt_succ_self
    have : ∀ p q c : F2, (p + c).val + (q + c).val + c.val = (p + (q + c)).val + 2 * (c + p * q).val := by decide
    have := congrArg (2 ^ n * ·) (this (P n) (Q n) (∑ i ∈ range n, G i))
    simp only [fld_succ, zero_add, sum_range_succ, a, b, c, d, pow_succ] at this ⊢
    linarith
theorem fld_not : ∀ n, fld (fun j => y j + 1) 0 n + fld y 0 n + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have ih := fld_not n
    have := congrArg (2 ^ n * ·) ((by decide : ∀ p : F2, (p + 1).val + p.val = 1) (y n))
    simp only [fld_succ, zero_add, pow_succ] at this ⊢
    linarith
theorem less {P Q G x : ℕ → F2} (h : ∀ j < n, G j = P j * Q j ∧ x j + 1 = P j + ∑ i ∈ range j, G i ∧ y j = Q j + ∑ i ∈ range j, G i) :
    ∑ i ∈ range n, G i = 1 ↔ fld x 0 n < fld y 0 n := by
  have a := adder (x := fun j => x j + 1) (z := fun j => P j + (Q j + ∑ i ∈ range j, G i)) fun j l => ⟨(h j l).1, (h j l).2.1, (h j l).2.2, rfl⟩
  have b := fld_not (y := x) n
  have c := fld_lt (fun j => P j + (Q j + ∑ i ∈ range j, G i)) 0 n
  rcases (by decide : ∀ p : F2, (p = 1 ∧ p.val = 1) ∨ (p ≠ 1 ∧ p.val = 0)) (∑ i ∈ range n, G i) with ⟨d, e⟩ | ⟨d, e⟩ <;> rw [e] at a <;>
    simp only [d, true_iff, false_iff] <;> omega
theorem onehot {e : ℕ → F2} : ∀ {n}, (∀ x < n, e x * ∑ i ∈ range x, e i = 0) → (∑ i ∈ range n, e i = 0 → ∀ f : ℕ → F2, ∑ i ∈ range n, f i * e i = 0) ∧
    (∑ i ∈ range n, e i = 1 → ∃ x < n, ∀ f : ℕ → F2, ∑ i ∈ range n, f i * e i = f x)
  | 0, _ => ⟨fun _ _ => rfl, nofun⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := onehot fun j l => h j (l.trans n.lt_succ_self)
    have c := h n n.lt_succ_self
    simp only [sum_range_succ]
    rcases (by decide : ∀ p : F2, p = 0 ∨ p = 1) (e n) with d | d <;> simp only [d, add_zero, mul_zero, mul_one, one_mul] at c ⊢
    · exact ⟨a, fun s => (b s).imp fun x k => ⟨k.1.trans n.lt_succ_self, k.2⟩⟩
    · exact ⟨fun s => by rw [c] at s; exact absurd s (by decide), fun _ => ⟨n, n.lt_succ_self, fun f => by rw [a c, zero_add]⟩⟩
attribute [irreducible] fld
/-- k bytes from bit s. -/
def bs (y : ℕ → F2) (s k : ℕ) : Str := le k (fld y s (8 * k))
theorem p256 (k) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; rfl
@[simp] theorem bs_len (y s k) : (bs y s k).length = k := le_len ..
theorem val_bs (y s k) : val (bs y s k) = fld y s (8 * k) := by rw [bs, val_le, p256, Nat.mod_eq_of_lt (fld_lt ..)]
theorem eq_bs {a : Str} {k} (l : a.length = k) (e : val a = fld y s (8 * k)) : a = bs y s k := val_inj (by simp [l]) (e.trans (val_bs ..).symm)
theorem bs_ext {k} (e : fld y s (8 * k) = fld y' t (8 * k)) : bs y s k = bs y' t k := congrArg _ e
theorem val_cat {a b : Str} (l : 8 * a.length = m) (e : val a = fld y s m) (e' : val b = fld y (s + m) n) : val (a ++ b) = fld y s (m + n) := by
  rw [val_append, fld_add, p256, l, e, e']
theorem take_bs (k) {k'} (h : k ≤ k') : (bs y s k').take k = bs y s k := eq_bs (by simp [h]) (by
  rw [val_take, val_bs, p256]; exact ((fld_sub (n := 8 * k') 0 (by omega)).trans (by simp)).symm)
theorem le_bs (N s k) : le k (N / 2 ^ s) = bs (tb N) s k := eq_bs (le_len ..) (by rw [val_le, fld_tb, p256])
theorem flat_fld (L : List Str) : ∀ i, fld (tb (val L.flatten)) (8 * ((L.map List.length).take i).sum) (8 * (L.map List.length).getD i 0) = val (L.getD i []) := by
  induction L with
  | nil => intro i; simp [fld_tb, val]
  | cons a L ih =>
    have := val_lt a
    rintro (_ | i)
    · simp [fld_tb, val_append, ← p256, Nat.mod_eq_of_lt this]
    · rw [List.getD_cons_succ, ← ih i, fld_tb, fld_tb, List.flatten_cons, val_append, List.map_cons, List.take_succ_cons, List.sum_cons, mul_add, pow_add,
        ← p256, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add, List.getD_cons_succ]
theorem val_xor : ∀ a b : Str, a.length = b.length → val (List.zipWith (· ^^^ ·) a b) = val a ^^^ val b
  | [], [], _ => rfl
  | x :: a, z :: b, h => Nat.eq_of_testBit_eq fun j => by
    have e : ∀ (x : Byte) N, (x.1 + 256 * N).testBit j = if j < 8 then x.1.testBit j else N.testBit (j - 8) := fun x N => by
      rw [add_comm]; exact Nat.testBit_two_pow_mul_add N (i := 8) x.2 j
    rw [List.zipWith_cons_cons, val, val, val, Nat.testBit_xor, e, e, e, val_xor a b (Nat.succ.inj h)]
    split
    · exact (Nat.testBit_mod_two_pow (x.1 ^^^ z.1) 8 j).trans (by simp [*])
    · exact Nat.testBit_xor ..
theorem val_nmf {X : Str} (e : val (X.take 32) = fld y s 256) : val (nmf X) = fld (fun j => y (s + max j 1) + tb 1 j) 0 256 := by
  have a := fld_add y s 1 255
  have b := fld_add y (s + 1) 1 254
  have c := fld_add (fun j => y (s + max j 1) + tb 1 j) 0 1 255
  rw [fld_ext (s := 0 + 1) (y' := y) (t := s + 1) fun j _ => by
    rw [max_eq_left (by omega), tb, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega)), zero_add, add_assoc]; exact add_zero _] at c
  have d := fld_lt y (s + 1) 255
  have f := (by decide : ∀ p : F2, (p + 1).val + p.val = 1) (y (s + 1))
  have g := (y s).val_lt
  rw [fld_one] at a b c
  rw [nmf, val_le, e, c]
  change _ = (y (s + 1) + 1).val + _
  change fld y s 256 = _ at a
  change fld y (s + 1) 255 = _ at b
  omega
variable {ν : Row → ℕ → F2} {r r' r'' : Row} {u w : ℕ}
theorem c2 {a b : F2} : a + b = 0 → a = b := CharTwo.add_eq_zero.mp
theorem Holds.z (h : Holds ν (n, [.cp r s])) : fld (ν r) s n = 0 := fld_zero fun j l => by simpa [Src.ev] using h j l
theorem Holds.cp (h : Holds ν (cpy n r s r' t)) : fld (ν r) s n = fld (ν r') t n := fld_ext fun j l => c2 (by simpa [Src.ev, cpy] using h j l)
theorem Holds.k (h : Holds ν (n, [.cp r s, .k w])) : fld (ν r) s n = w % 2 ^ n := fld_k fun j l => c2 (by simpa [Src.ev] using h j l)
theorem Holds.ck (h : Holds ν (n, [.cp r s, .cp r' t, .k w])) : fld (ν r) s n = (fld (ν r') t n ^^^ w) % 2 ^ n :=
  fld_k fun j l => c2 (by simpa [Src.ev, tb_xor, tb_fld l] using h j l)
/-- The number that a list of sources gives. -/
def num' (ν : Row → ℕ → F2) (l : List Src) : ℕ := fld (fun j => (l.map (·.ev ν j)).sum) 0 64
theorem num_cp : num' ν [.cp r s] = fld (ν r) s 64 := fld_ext fun j _ => by simp [Src.ev]
theorem num_cut (h : n ≤ 64) : num' ν [.cut r s n] = fld (ν r) s n := by
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le h
  rw [num', e, fld_pad (fld_zero fun j _ => by simp [Src.ev])]
  exact fld_ext fun j l => by simp [Src.ev, l]
theorem Holds.num {l l'} (h : Holds ν (64, l ++ l')) : num' ν l = num' ν l' := fld_ext fun j g => c2 (by simpa using h j g)
def And8 (y : ℕ → F2) : Prop := ∀ n < 512, y (1024 + n) = y n * y (512 + n)
theorem ad_ok {a x z} (A : And8 (ν (an a))) (hs : s + 64 ≤ 512) (h : ∀ f ∈ ad a s x z, Holds ν f) : num' ν (sm a s) = (num' ν x + num' ν z) % 2 ^ 64 := by
  simp only [ad, List.forall_mem_cons] at h
  rw [num', num', num', adder (P := fun j => ν (an a) (s + j)) (Q := fun j => ν (an a) (512 + s + j)) (G := fun j => ν (an a) (1024 + s + j))
    (z := fun j => ((sm a s).map (·.ev ν j)).sum) fun j l => ⟨by simp only [add_assoc]; exact A _ (by omega),
      (c2 (by simpa [Src.ev, add_assoc] using h.1 j l)).symm, (c2 (by simpa [Src.ev, add_assoc] using h.2.1 j l)).symm, by simp [sm, Src.ev]⟩,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fld_lt ..)]
/-- A gate: the first input is the bit b. -/
theorem gate {b : F2} (A : And8 y) (hn : n ≤ 512) (h : ∀ j < n, y j = b) : fld y 1024 n = if b = 1 then fld y 512 n else 0 := by
  split
  · exact fld_ext fun j l => by rw [A j (by omega), h j l]; simp [*]
  · exact fld_zero fun j l => by rw [A j (by omega), h j l, (by decide : ∀ p : F2, p ≠ 1 → p = 0) b ‹_›, zero_mul]
end ByteValidator

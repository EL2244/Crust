import SatTimeSpace.Background.Programs
/-!
# The sizes of pairs, lists and numbers

A number below 2^k has size at most 2 k, and a number of size k is below 2^k.
-/
namespace SatTimeSpace

variable {α β : Type} [Enc α] [Enc β]

/-! ## Pairs and lists -/

theorem sz_pair (a : α) (b : β) : sz (a, b) = sz a + sz b + 1 := rfl

theorem sz_nil : sz ([] : List α) = 0 := rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

theorem sz_bool (b : Bool) : sz b ≤ 1 := by cases b <;> decide

theorem length_le_sz (l : List α) : l.length ≤ sz l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [sz_cons, List.length_cons]; omega

theorem sz_append (l m : List α) : sz (l ++ m) = sz l + sz m := by
  induction l with
  | nil => rw [List.nil_append, sz_nil, Nat.zero_add]
  | cons a l ih => rw [List.cons_append, sz_cons, sz_cons, ih]; omega

theorem sz_mem {l : List α} {a : α} (mem : a ∈ l) : sz a ≤ sz l := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  rw [sz_append, sz_cons]; omega

theorem sz_drop (l : List α) (k : ℕ) : sz (l.drop k) ≤ sz l := by
  have := sz_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  omega

theorem sz_list_le {l : List α} {B : ℕ} (short : ∀ a ∈ l, sz a ≤ B) :
    sz l ≤ l.length * (B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 short
    have := ih rest
    rw [sz_cons, List.length_cons, Nat.succ_mul]; omega

theorem sz_bools (l : List Bool) : sz l ≤ 2 * l.length := by
  have := sz_list_le (l := l) fun b _ => sz_bool b
  omega

theorem sz_replicate (k : ℕ) (a : α) : sz (List.replicate k a) ≤ k * (sz a + 1) := by
  have := sz_list_le (l := List.replicate k a) (B := sz a) fun b mem =>
    List.eq_of_mem_replicate mem ▸ le_rfl
  rwa [List.length_replicate] at this

/-! ## Binary digits -/

/-- The number with the given binary digits, lowest first. -/
def ofBits (l : List Bool) : ℕ := Nat.ofDigits 2 (l.map Bool.toNat)

theorem ofBits_cons (b : Bool) (l : List Bool) : ofBits (b :: l) = Nat.bit b (ofBits l) := by
  rw [Nat.bit_val, add_comm]; rfl

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits]; rfl
  | bit b n top ih => rw [Nat.bits_append_bit n b top, ofBits_cons, ih]

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  simpa [ofBits] using Nat.ofDigits_lt_base_pow_length (l := l.map Bool.toNat) one_lt_two
    (List.forall_mem_map.2 fun b _ => b.toNat_lt)

theorem bits_of_ne_zero {n : ℕ} (positive : n ≠ 0) : n.bits = n.bodd :: (n / 2).bits := by
  cases n using Nat.bitCasesOn with | bit b n =>
  rw [Nat.bits_append_bit n b (Nat.bit_ne_zero_iff.1 positive), Nat.bodd_bit, Nat.bit_div_two]

theorem length_bits_le {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  rw [Nat.size_eq_bits_len, Nat.size_le]

/-! ## Numbers -/

theorem sz_nat_le {n k : ℕ} (small : n < 2 ^ k) : sz n ≤ 2 * k :=
  (sz_bools n.bits).trans (Nat.mul_le_mul_left 2 (length_bits_le.2 small))

theorem lt_two_pow_sz (n : ℕ) : n < 2 ^ sz n := length_bits_le.1 (length_le_sz n.bits)

theorem sz_nat_le_self (n : ℕ) : sz n ≤ 2 * n := sz_nat_le Nat.lt_two_pow_self

theorem sz_nat_mono {m n : ℕ} (le : m ≤ n) : sz m ≤ 2 * sz n :=
  sz_nat_le (le.trans_lt (lt_two_pow_sz n))

/-- The size of a list of at most `S` numbers of `k` bits. -/
theorem sz_numbers {l : List ℕ} {S k : ℕ} (few : l.length ≤ S) (short : ∀ i ∈ l, i < 2 ^ k) :
    sz l ≤ S * (2 * k + 1) :=
  (sz_list_le fun i mem => sz_nat_le (short i mem)).trans (Nat.mul_le_mul_right _ few)

end SatTimeSpace

import RamSpace.Background.Terms

/-!
# Data as numbers

A value is stored as its number, and its `size` is the count of the bits of that number. The elements of a finite type are
numbered without gaps, a table is a string of digits, and a pair takes a constant times the bits of its parts. Mathlib's
`Encodable` would not do, since its pairing doubles the length at each level, and a stack is a deep nest of pairs.
-/

namespace RamSpace

open Finset

/-! ## The length `Nat.size` of a number -/

theorem log2_eq_natSize_sub_one (n : ℕ) : n.log2 = Nat.size n - 1 := by
  rcases eq_or_ne n 0 with rfl | pos
  · rfl
  · exact eq_of_forall_ge_iff fun k => by rw [← Nat.lt_succ_iff, Nat.log2_lt pos, Nat.sub_le_iff_le_add, Nat.size_le]

theorem natSize_le_succ {n w : ℕ} (h : n ≤ 2 ^ w) : Nat.size n ≤ w + 1 := (Nat.size_le_size h).trans_eq Nat.size_pow

theorem natSize_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem natSize_add_le (m n : ℕ) : Nat.size (m + n) ≤ Nat.size m + Nat.size n := by
  rw [Nat.size_le, pow_add]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul (Nat.lt_size_self m) (Nat.lt_size_self n))
  rw [Nat.succ_mul_succ]
  omega

theorem natSize_mul_le (m n : ℕ) : Nat.size (m * n) ≤ Nat.size m + Nat.size n := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem natSize_pow_le (m n : ℕ) : Nat.size (m ^ n) ≤ n * Nat.size m + 1 :=
  natSize_le_succ ((Nat.pow_le_pow_left (Nat.lt_size_self m).le n).trans (pow_mul' ..).ge)

/-! ## Pairs and strings of digits -/

/-- From the least significant end: the length of `x` in unary, then `x`, then `y`. -/
def pairNumber (x y : ℕ) : ℕ := 2 ^ Nat.size x * (2 * (2 ^ Nat.size x * y + x) + 1)

/-- The second part counts only once, so the size of a nest of pairs is linear in the sizes of its entries. -/
theorem natSize_pairNumber_le (x y : ℕ) : Nat.size (pairNumber x y) ≤ 2 * Nat.size x + 1 + Nat.size y := by
  have hx := Nat.lt_size_self x
  have hy := Nat.mul_le_mul_left (2 ^ Nat.size x) (Nat.lt_size_self y)
  rw [Nat.mul_succ] at hy
  rw [Nat.size_le, show 2 ^ (2 * Nat.size x + 1 + Nat.size y) =
    2 ^ Nat.size x * (2 * (2 ^ Nat.size x * 2 ^ Nat.size y)) by ring]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem pairNumber_odd_iff {x i : ℕ} (y : ℕ) (h : i ≤ Nat.size x) : pairNumber x y / 2 ^ i % 2 = 1 ↔ i = Nat.size x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [pairNumber]
  generalize 2 ^ Nat.size x * y + x = z
  rw [hd, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
  cases d with
  | zero => simp
  | succ d => rw [pow_succ', mul_assoc]; omega

theorem pairNumber_div (x y : ℕ) : pairNumber x y / 2 ^ Nat.size x / 2 = 2 ^ Nat.size x * y + x := by
  rw [pairNumber, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  omega

theorem pairNumber_left (x y : ℕ) : pairNumber x y / 2 ^ Nat.size x / 2 % 2 ^ Nat.size x = x := by
  rw [pairNumber_div, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_size_self x)]

theorem pairNumber_right (x y : ℕ) : pairNumber x y / 2 ^ Nat.size x / 2 / 2 ^ Nat.size x = y := by
  rw [pairNumber_div, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.lt_size_self x), add_zero]

theorem pairNumber_inj {x y x' y' : ℕ} (h : pairNumber x y = pairNumber x' y') : x = x' ∧ y = y' := by
  have same : Nat.size x = Nat.size x' := by
    rcases le_total (Nat.size x) (Nat.size x') with le | le
    · exact (pairNumber_odd_iff y' le).1 (h ▸ (pairNumber_odd_iff y le_rfl).2 rfl)
    · exact ((pairNumber_odd_iff y le).1 (h ▸ (pairNumber_odd_iff y' le_rfl).2 rfl)).symm
  exact ⟨(pairNumber_left x y).symm.trans (by rw [h, same, pairNumber_left]),
    (pairNumber_right x y).symm.trans (by rw [h, same, pairNumber_right])⟩

/-- The number with the given digits, the least significant first. For digits below the base this is `finFunctionFinEquiv`. -/
def ofDigits (base : ℕ) {n : ℕ} (d : Fin n → ℕ) : ℕ := ∑ i, d i * base ^ (i : ℕ)

theorem ofDigits_succ (base : ℕ) {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ofDigits base d = base * ofDigits base (fun i : Fin n => d i.succ) + d 0 := by
  rw [ofDigits, Fin.sum_univ_succ, add_comm, ofDigits, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun i _ => by rw [Fin.val_succ]; ring) (by simp)

theorem ofBits_eq_ofDigits {n : ℕ} (b : Fin n → Bool) : Nat.ofBits b = ofDigits 2 fun i => (b i).toNat := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.ofBits_succ, ofDigits_succ, ih]; rfl

theorem ofDigits_lt {base n : ℕ} {d : Fin n → ℕ} (h : ∀ i, d i < base) : ofDigits base d < base ^ n :=
  (finFunctionFinEquiv fun i => (⟨d i, h i⟩ : Fin base)).isLt

theorem ofDigits_digit {base n : ℕ} {d : Fin n → ℕ} (h : ∀ i, d i < base) (i : Fin n) :
    ofDigits base d / base ^ (i : ℕ) % base = d i :=
  congrArg (fun f => (f i).val) (finFunctionFinEquiv.symm_apply_apply fun i => (⟨d i, h i⟩ : Fin base))

theorem ofDigits_digits (base n m : ℕ) : ofDigits base (fun i : Fin n => m / base ^ (i : ℕ) % base) = m % base ^ n := by
  rw [ofDigits, Fin.sum_univ_eq_sum_range fun i => m / base ^ i % base * base ^ i]
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]

/-! ## Numbered types -/

class Numbered (β : Type) where
  num : β → ℕ
  num_injective : Function.Injective num

export Numbered (num num_injective)

/-- The number of bits that a value occupies. -/
def size {β : Type} [Numbered β] (b : β) : ℕ := Nat.size (num b)

/-- The numbers of the elements are `0, …, count - 1`. -/
class Counted (β : Type) [Numbered β] where
  count : ℕ
  num_lt (b : β) : num b < count
  exists_num {i : ℕ} : i < count → ∃ b : β, num b = i

export Counted (count num_lt)

variable {β γ : Type} [Numbered β] [Numbered γ] {n : ℕ}

/-- The element with a given number. -/
noncomputable def nth [Counted β] (i : Fin (count β)) : β := (Counted.exists_num i.2).choose

theorem num_nth [Counted β] (i : Fin (count β)) : num (nth i) = i.val := (Counted.exists_num i.2).choose_spec

theorem nth_bijective [Counted β] : Function.Bijective (nth (β := β)) :=
  ⟨fun i j h => Fin.ext (by rw [← num_nth i, h, num_nth]), fun b => ⟨⟨num b, num_lt b⟩, num_injective (num_nth _)⟩⟩

theorem size_le_of_count_le [Counted β] {k : ℕ} (b : β) (h : count β ≤ 2 ^ k) : size b ≤ k :=
  Nat.size_le.2 ((num_lt b).trans_le h)

instance : Numbered ℕ := ⟨fun n => n, fun _ _ h => h⟩

instance : Numbered Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩

instance : Numbered Bool := ⟨Bool.toNat, by rintro (_ | _) (_ | _) <;> simp⟩

instance : Counted Bool where
  count := 2
  num_lt := Bool.toNat_lt
  exists_num {i} h := match i, h with
    | 0, _ => ⟨false, rfl⟩
    | 1, _ => ⟨true, rfl⟩

instance : Numbered (Fin n) := ⟨Fin.val, fun _ _ => Fin.ext⟩

instance : Counted (Fin n) := ⟨n, Fin.isLt, fun h => ⟨⟨_, h⟩, rfl⟩⟩

instance : Numbered (BitVec n) := ⟨BitVec.toNat, fun _ _ => BitVec.eq_of_toNat_eq⟩

instance : Counted (BitVec n) := ⟨2 ^ n, BitVec.isLt, fun h => ⟨.ofNatLT _ h, rfl⟩⟩

instance [NeZero n] : Numbered (ZMod n) := ⟨ZMod.val, ZMod.val_injective n⟩

instance [NeZero n] : Counted (ZMod n) := ⟨n, ZMod.val_lt, fun h => ⟨_, ZMod.val_natCast_of_lt h⟩⟩

instance : Numbered (Option β) where
  num o := o.elim 0 fun b => num b + 1
  num_injective := by rintro (_ | a) (_ | b) <;> simp [num_injective.eq_iff]

instance [Counted β] : Counted (Option β) where
  count := count β + 1
  num_lt
    | none => Nat.succ_pos _
    | some b => Nat.succ_lt_succ (num_lt b)
  exists_num {i} h := match i, h with
    | 0, _ => ⟨none, rfl⟩
    | i + 1, h => ⟨some (nth ⟨i, by omega⟩), congrArg (· + 1) (num_nth _)⟩

instance {p : β → Prop} : Numbered {b // p b} := ⟨fun b => num b.1, fun _ _ h => Subtype.ext (num_injective h)⟩

instance : Numbered (List Bool) where
  num := stringNumber
  num_injective l := by
    induction l with
    | nil => rintro (_ | _) h; exacts [rfl, nomatch h]
    | cons a l ih =>
      rintro (_ | ⟨b, l'⟩) h
      · exact nomatch h
      · have := a.toNat_lt; have := b.toNat_lt
        simp only [stringNumber] at h
        exact congrArg₂ _ (num_injective (β := Bool) (show a.toNat = b.toNat by omega)) (ih (by omega))

instance : Numbered (β × γ) where
  num p := pairNumber (num p.1) (num p.2)
  num_injective _ _ h := Prod.ext (num_injective (pairNumber_inj h).1) (num_injective (pairNumber_inj h).2)

theorem size_pair_le (b : β) (c : γ) : size (b, c) ≤ 2 * size b + 1 + size c := natSize_pairNumber_le ..

@[simp] theorem size_unit (u : Unit) : size u = 0 := rfl

instance [Counted β] : Numbered (Fin n → β) where
  num f := ofDigits (count β) fun i => num (f i)
  num_injective f g h := funext fun i => num_injective <| by
    rw [← ofDigits_digit (fun i => num_lt (f i)) i, ← ofDigits_digit (fun i => num_lt (g i)) i]
    exact congrArg (· / _ % _) h

instance [Counted β] : Counted (Fin n → β) where
  count := count β ^ n
  num_lt f := ofDigits_lt fun i => num_lt (f i)
  exists_num {m} h := by
    have pos (i : Fin n) : 0 < count β :=
      Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.zero_pow i.pos] at h; omega
    refine ⟨fun i => nth ⟨m / count β ^ (i : ℕ) % count β, Nat.mod_lt _ (pos i)⟩, ?_⟩
    show ofDigits _ _ = m
    simp only [num_nth]
    rw [ofDigits_digits, Nat.mod_eq_of_lt h]

end RamSpace

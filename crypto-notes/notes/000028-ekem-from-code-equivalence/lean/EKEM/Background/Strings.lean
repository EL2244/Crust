import EKEM.Definitions.Strings

/-! # Bit strings -/

noncomputable section
namespace EKEM

variable {a b i : ℕ} {s s' : ℕ → Bool} {x y : List Bool}

/-! ## Prefixes of infinite strings -/

@[simp] theorem length_first : (first a s).length = a := by simp [first]

@[simp] theorem getElem_first (h : i < (first a s).length) : (first a s)[i] = s i := by simp [first]

@[simp] theorem first_zero : first 0 s = [] := rfl

theorem first_eq_ofFn : first a s = .ofFn fun i : Fin a => s i := List.ext_getElem (by simp) (by simp)

theorem first_eq_first : first a s = first a s' ↔ ∀ i < a, s i = s' i := by simp [first]

theorem first_add : first (a + b) s = first a s ++ first b fun i => s (a + i) := by
  simp [first, List.range_add, Function.comp_def]

theorem take_first : (first a s).take b = first (min b a) s := List.ext_getElem (by simp) (by simp)

theorem drop_first : (first a s).drop b = first (a - b) fun i => s (b + i) := List.ext_getElem (by simp) (by simp)

/-! ## Strings continued with zeros -/

@[simp] theorem padded_nil : padded [] i = false := rfl

@[simp] theorem padded_cons_zero (c : Bool) : padded (c :: x) 0 = c := rfl

@[simp] theorem padded_cons_succ (c : Bool) : padded (c :: x) (i + 1) = padded x i := rfl

theorem padded_of_lt (h : i < x.length) : padded x i = x[i] := by simp [padded, h]

theorem padded_of_le (h : x.length ≤ i) : padded x i = false := by simp [padded, h]

theorem padded_first : padded (first a s) i = (decide (i < a) && s i) := by
  by_cases h : i < a
  · simp [padded_of_lt (x := first a s) (i := i) (by simpa using h), h]
  · simp [padded_of_le (x := first a s) (i := i) (by simpa using h), h]

theorem padded_ofFn (v : Fin a → Bool) : padded (.ofFn v) i = if h : i < a then v ⟨i, h⟩ else false := by
  split_ifs with h
  · rw [padded_of_lt (by simpa using h), List.getElem_ofFn]
  · exact padded_of_le (by simpa using h)

theorem padded_append : padded (x ++ y) i = if i < x.length then padded x i else padded y (i - x.length) := by
  unfold padded
  grind

theorem first_padded (h : x.length = a) : first a (padded x) = x :=
  List.ext_getElem (by simp [h]) fun _ _ hi => by rw [getElem_first, padded_of_lt hi]

/-! ## Numbers -/

@[simp] theorem length_binary : (binary a i).length = a := length_first

@[simp] theorem number_nil : number [] = 0 := rfl

theorem number_cons (c : Bool) : number (c :: x) = c.toNat + 2 * number x := rfl

theorem number_append (x y : List Bool) : number (x ++ y) = number x + 2 ^ x.length * number y := by
  simp [number, Nat.ofDigits_append]

theorem number_lt (x : List Bool) : number x < 2 ^ x.length :=
  x.length_map Bool.toNat ▸ Nat.ofDigits_lt_base_pow_length one_lt_two (List.forall_mem_map.2 fun c _ => c.toNat_lt)

theorem testBit_number (x : List Bool) (i : ℕ) : (number x).testBit i = padded x i := by
  induction x generalizing i with
  | nil => simp
  | cons c x ih =>
    cases i with
    | zero => cases c <;> simp [number_cons]
    | succ i =>
      have := c.toNat_le
      rw [Nat.testBit_succ, number_cons, padded_cons_succ, ← ih]
      congr 1
      omega

theorem binary_number (h : x.length = a) : binary a (number x) = x := by
  rw [binary, funext (testBit_number x), first_padded h]

theorem number_binary_eq_mod : number (binary a i) = i % 2 ^ a :=
  Nat.eq_of_testBit_eq fun j => by rw [testBit_number, binary, padded_first, Nat.testBit_mod_two_pow]

theorem number_binary (h : i < 2 ^ a) : number (binary a i) = i := by rw [number_binary_eq_mod, Nat.mod_eq_of_lt h]

theorem number_inj (h : x.length = y.length) (eq : number x = number y) : x = y := by
  rw [← binary_number h, eq, binary_number rfl]

theorem binary_inj {j : ℕ} (hi : i < 2 ^ a) (hj : j < 2 ^ a) (eq : binary a i = binary a j) : i = j := by
  rw [← number_binary hi, eq, number_binary hj]

end EKEM

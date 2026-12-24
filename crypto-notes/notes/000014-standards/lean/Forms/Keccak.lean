import Standards.Fips202.Lemmas

/-!
# FIPS 202 in the forms in which the notes write it

The steps of KECCAK-p[1600, n] on functions of natural numbers with the two tables, and the sponge on whole
bytes over any representation of the state.
-/
namespace Agree.Keccak
open Standards Standards.Fips202

/-! ## The permutation -/

/-- `A x y z` is `A[x, y, z]`. -/
abbrev Cube := Nat → Nat → Nat → Bool

def arr (A : Cube) : StateArray 1600 := array fun x y z => A x y z

theorem get_arr (A : Cube) (x y z) : (arr A)[x, y, z] = A x y z := get_array ..

theorem arr_congr {A A' : Cube} (h : ∀ x < 5, ∀ y < 5, ∀ z < 64, A x y z = A' x y z) : arr A = arr A' :=
  StateArray.ext fun x y z => by rw [get_arr, get_arr, h _ x.isLt _ y.isLt _ z.isLt]

/-- Entry `x + 5 y` is the offset of lane `(x, y)`, modulo 64. -/
def offsets : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def constants : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def parity (A : Cube) (x z : Nat) : Bool := A x 0 z ^^ A x 1 z ^^ A x 2 z ^^ A x 3 z ^^ A x 4 z
def theta (A : Cube) : Cube := fun x y z =>
  A x y z ^^ (parity A ((x + 4) % 5) z ^^ parity A ((x + 1) % 5) ((z + 64 - 1) % 64))
def rho (A : Cube) : Cube := fun x y z => A x y ((z + 64 - offsets.getD (x + 5 * y) 0) % 64)
def pi (A : Cube) : Cube := fun x y z => A ((x + 3 * y) % 5) x z
def chi (A : Cube) : Cube := fun x y z => A x y z ^^ (!A ((x + 1) % 5) y z && A ((x + 2) % 5) y z)
def iota (c : Nat) (A : Cube) : Cube := fun x y z => if x = 0 ∧ y = 0 then A x y z ^^ c.testBit z else A x y z

theorem offsets_lt : ∀ i < 25, offsets.getD i 0 < 64 := by decide

theorem val_mod_w (m : Int) : (m mod w 1600).val = (m % 64).toNat := rfl

theorem theta_eq (A : Cube) : arr (theta A) = θ (arr A) := by
  refine StateArray.ext fun x y z => ?_
  have hz : z.val < 64 := z.isLt
  have e1 : ((x - 1) mod 5).val = (x + 4) % 5 := by rw [val_mod]; omega
  have e2 : ((x + 1) mod 5).val = (x + 1) % 5 := by rw [val_mod]; omega
  have e3 : ((z - 1) mod w 1600).val = (z + 64 - 1) % 64 := by rw [val_mod_w]; omega
  simp only [θ, get_array, get_arr, e1, e2, e3]; rfl

theorem rho_eq (A : Cube) : arr (rho A) = ρ (arr A) := by
  refine StateArray.ext fun x y z => ?_
  have hz : z.val < 64 := z.isLt
  have e : ∀ x y : Fin 5, offset x y % 64 = offsets.getD (x + 5 * y) 0 := by decide
  have := e x y
  rw [get_ρ, get_arr, get_arr, rho, val_mod_w]; congr 1; omega

theorem pi_eq (A : Cube) : arr (pi A) = π (arr A) := by
  refine StateArray.ext fun x y z => ?_
  have e : ((x + 3 * y) mod 5).val = (x + 3 * y) % 5 := by rw [val_mod]; omega
  simp only [π, get_array, get_arr, e]; rfl

theorem chi_eq (A : Cube) : arr (chi A) = χ (arr A) := by
  refine StateArray.ext fun x y z => ?_
  have e1 : ((x + 1) mod 5).val = (x + 1) % 5 := by rw [val_mod]; omega
  have e2 : ((x + 2) mod 5).val = (x + 2) % 5 := by rw [val_mod]; omega
  simp only [χ, get_array, get_arr, e1, e2, bit_one, Bool.xor_true]; rfl

theorem iota_eq (A : Cube) {i : Nat} (hi : i < 24) : arr (iota (constants.getD i 0) A) = ι (arr A) i := by
  refine StateArray.ext fun x y z => ?_
  have e : ∀ i < 24, ∀ z < 64, RC 1600 (i : Nat) z = (constants.getD i 0).testBit z := by decide +kernel
  rw [get_ι, get_arr, get_arr, e i hi z z.isLt, iota]
  simp only [Fin.ext_iff]; rfl

theorem round_eq (A : Cube) {i : Nat} (hi : i < 24) :
    arr (iota (constants.getD i 0) (chi (pi (rho (theta A))))) = Rnd (arr A) i := by
  rw [iota_eq _ hi, chi_eq, pi_eq, rho_eq, theta_eq, Rnd]

/-- The string of a state: bit `i` is bit `i mod 64` of lane `⌊i / 64⌋ = x + 5 y`. -/
def string (A : Cube) : Vector Bool 1600 := .ofFn fun i => A (i / 64 % 5) (i / 320) (i % 64)

theorem getElem_string (A : Cube) (i : Nat) (h : i < 1600) : (string A)[i] = A (i / 64 % 5) (i / 320) (i % 64) :=
  Vector.getElem_ofFn ..

theorem string_eq (A : Cube) : string A = toBitString (arr A) := by
  ext i h
  rw [getElem_toBitString _ ⟨i / 64 % 5, by omega⟩ ⟨i / 320, by omega⟩ ⟨i % 64, Nat.mod_lt _ (by decide)⟩ i
    (by simp only [w]; omega),
    get_arr, getElem_string]

/-- The last `n` of the 24 rounds, on a representation `σ` whose states in use have the property `I`. -/
theorem rounds_eq {σ : Type} (view : σ → Cube) (I : σ → Prop) (round : σ → Nat → σ)
    (h : ∀ s, I s → ∀ i < 24, I (round s i) ∧ arr (view (round s i)) = Rnd (arr (view s)) i)
    {n : Nat} (hn : n ≤ 24) (s : σ) (hs : I s) :
    let s' := (List.range n).foldl (fun s i => round s (24 - n + i)) s
    I s' ∧ string (view s') = KECCAK_p 1600 n (string (view s)) := by
  have r : fromTo (12 + 2 * l 1600 - n) (12 + 2 * l 1600 - 1) = (List.range n).map fun i => ((24 - n + i : Nat) : Int) := by
    rw [fromTo, show l 1600 = 6 by decide, show (12 + 2 * (6 : Nat) - 1 + 1 - (12 + 2 * (6 : Nat) - n : Int)).toNat = n by omega]
    exact List.map_congr_left fun i _ => by omega
  have key (L : List Nat) (hL : ∀ i ∈ L, i < n) (s : σ) (hs : I s) :
      I (L.foldl (fun s i => round s (24 - n + i)) s) ∧ arr (view (L.foldl (fun s i => round s (24 - n + i)) s)) =
        L.foldl (fun A i => Rnd A ((24 - n + i : Nat) : Int)) (arr (view s)) := by
    induction L generalizing s with
    | nil => exact ⟨hs, rfl⟩
    | cons i L ih =>
      obtain ⟨hi, hL⟩ := List.forall_mem_cons.1 hL
      obtain ⟨h1, h2⟩ := h s hs (24 - n + i) (by omega)
      rw [List.foldl_cons, List.foldl_cons, ← h2]; exact ih hL _ h1
  obtain ⟨k1, k2⟩ := key _ (fun _ => List.mem_range.1) s hs
  refine ⟨k1, ?_⟩
  rw [KECCAK_p_eq, r, string_eq, string_eq, toStateArray_toBitString, List.foldl_map, k2]

/-- The 24 rounds as a loop over the table of constants, in any form `g`. -/
theorem foldl_constants {σ κ : Type} (g : Nat → κ) (round : σ → κ → σ) (s : σ) :
    (constants.map g).foldl round s =
      (List.range 24).foldl (fun s i => round s (g (constants.getD (24 - 24 + i) 0))) s := by
  have : constants = (List.range 24).map fun i => constants.getD (24 - 24 + i) 0 := by decide
  conv => lhs; rw [this, List.map_map, List.foldl_map]
  rfl

theorem getLsbD_rotateLeft (v : BitVec 64) {r z : Nat} (hr : r < 64) (hz : z < 64) :
    (v.rotateLeft r).getLsbD z = v.getLsbD ((z + 64 - r) % 64) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr]
  by_cases h : z < r <;> simp [h, hz, -BitVec.getLsbD_eq_getElem] <;> congr 1 <;> omega

/-! ## The sponge on bytes -/

theorem getD_bits (X : Bytes) (i : Nat) : (bitsOfBytesLsb X).getD i false = (X.getD (i / 8) 0).getLsbD (i % 8) := by
  induction X generalizing i with
  | nil => simp [bitsOfBytesLsb]
  | cons b X ih =>
    have e : bitsOfBytesLsb (b :: X) = (bitsLsb b).toList ++ bitsOfBytesLsb X := rfl
    by_cases h : i < 8
    · simp [e, List.getElem?_append_left, h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have := ih (i - 8)
      rw [show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]
      simpa [e, List.getElem?_append_right, Nat.not_lt.1 h] using this

theorem testBit_natOfBytesLE (X : Bytes) (k : Nat) :
    (natOfBytesLE X).testBit k = (X.getD (k / 8) 0).getLsbD (k % 8) := by
  induction X generalizing k with
  | nil => simp [natOfBytesLE]
  | cons x X ih =>
    rw [show natOfBytesLE (x :: X) = 2 ^ 8 * natOfBytesLE X + x.toNat from Nat.add_comm ..,
      Nat.testBit_two_pow_mul_add _ x.isLt]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [ih, show k / 8 = (k - 8) / 8 + 1 by omega, show k % 8 = (k - 8) % 8 by omega]; rfl

theorem bits_append (X Y : Bytes) : bitsOfBytesLsb (X ++ Y) = bitsOfBytesLsb X ++ bitsOfBytesLsb Y :=
  List.flatMap_append

theorem bits_zeros (k : Nat) : bitsOfBytesLsb (.replicate k 0) = .replicate (8 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', bits_append, ih, Nat.mul_succ, ← List.replicate_append_replicate]; rfl

/-- The padded message. The byte `d` holds the suffix and the first bit of the padding. -/
def pad (r : Nat) (d : Byte) (M : Bytes) : Bytes :=
  M ++ if r - M.length % r = 1 then [d ||| 0x80] else d :: List.replicate (r - M.length % r - 2) 0 ++ [0x80]

/-- The byte `d` is the suffix `t`, a one and zeros, and its last bit is free. -/
abbrev Suffix (d : Byte) (t : Bits) : Prop :=
  t.length ≤ 6 ∧ bitsOfBytesLsb [d] = t ++ [true] ++ .replicate (7 - t.length) false ∧
    bitsOfBytesLsb [d ||| 0x80] = t ++ [true] ++ .replicate (6 - t.length) false ++ [true]

theorem bits_pad (r : Nat) [NeZero (8 * r)] {d : Byte} {t : Bits} (h : Suffix d t) (M : Bytes) :
    bitsOfBytesLsb (pad r d M) =
      (bitsOfBytesLsb M ++ t) ++ pad10s1 (8 * r) (bitsOfBytesLsb M ++ t).length := by
  obtain ⟨ht, h1, h2⟩ := h
  have hr : 0 < r := by have := NeZero.ne (8 * r); omega
  have hm := Nat.mod_lt M.length hr
  have j : ((-((bitsOfBytesLsb M ++ t).length : Nat) - 2) mod (8 * r)).val =
      8 * (r - M.length % r - 1) + (6 - t.length) := by
    have := Nat.div_add_mod M.length r
    have e : (-((bitsOfBytesLsb M ++ t).length : Nat) - 2 : Int) =
        (8 * (r - M.length % r - 1) + (6 - t.length) : Nat) + ((8 * r : Nat) : Int) * (-(M.length / r : Nat) - 1) := by
      simp only [List.length_append, length_bitsOfBytesLsb, Int.mul_sub, Int.mul_neg, Int.natCast_mul, Int.mul_assoc]
      rw [← Int.natCast_mul r]; omega
    rw [val_mod, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega
  simp only [pad, pad10s1, j, bits_append, Vector.toList_replicate, List.append_assoc, bit_one, bit_zero]
  split
  next h => rw [h2, h]; simp
  next h =>
    rw [← List.singleton_append, bits_append, bits_append, bits_zeros, h1,
      show 8 * (r - M.length % r - 1) + (6 - t.length) = (7 - t.length) + (8 * (r - M.length % r - 2) + 7) by omega]
    simp only [← List.replicate_append_replicate, List.append_assoc]; rfl

/-- A block that is added byte by byte. -/
theorem add_bytes {σ β : Type} (byte : β → Byte) (string : σ → Vector Bool 1600) (I : σ → Prop) {add : σ → β × Nat → σ}
    (h : ∀ s, I s → ∀ b, ∀ p < 200, I (add s (b, p)) ∧ ∀ i (h : i < 1600),
      (string (add s (b, p)))[i] = ((string s)[i] ^^ (i / 8 = p && (byte b).getLsbD (i % 8))))
    (s : σ) (hs : I s) (X : List β) (hX : X.length ≤ 200) : I (X.zipIdx.foldl add s) ∧ ∀ i (h : i < 1600),
      (string (X.zipIdx.foldl add s))[i] = ((string s)[i] ^^ ((X.map byte).getD (i / 8) 0).getLsbD (i % 8)) := by
  suffices ∀ k, k + X.length ≤ 200 → I ((X.zipIdx k).foldl add s) ∧ ∀ i (h : i < 1600),
      (string ((X.zipIdx k).foldl add s))[i] =
        ((string s)[i] ^^ (k ≤ i / 8 && ((X.map byte).getD (i / 8 - k) 0).getLsbD (i % 8))) by
    simpa using this 0 (by omega)
  clear hX
  induction X generalizing s with
  | nil => exact fun _ _ => ⟨hs, by simp⟩
  | cons b X ih =>
    intro k hk
    obtain ⟨h1, h2⟩ := h s hs b k (by simp at hk; omega)
    obtain ⟨h3, h4⟩ := ih _ h1 (k + 1) (by simp at hk; omega)
    refine ⟨h3, fun i hi => (h4 i hi).trans ?_⟩
    rw [h2]
    rcases Nat.lt_trichotomy (i / 8) k with c | c | c
    · simp [show ¬ i / 8 = k by omega, show ¬ k ≤ i / 8 by omega, show ¬ k + 1 ≤ i / 8 by omega]
    · simp [c, show ¬ k + 1 ≤ k by omega]
    · rw [show i / 8 - k = i / 8 - (k + 1) + 1 by omega]
      simp [show ¬ i / 8 = k by omega, show k ≤ i / 8 by omega, show k + 1 ≤ i / 8 by omega]

/-- A sponge at a rate of `r` bytes over a representation `σ` of the state and `β` of bytes: bit `j` of byte `i` of the
output is bit `8 (i mod r) + j` of the state after the blocks of the padded message `P` and `⌊i / r⌋` more calls. -/
theorem sponge_eq {σ β : Type} {F : Vector Bool 1600 → Vector Bool 1600} {r : Nat} (hr : 0 < r ∧ r < 200)
    (byte : β → Byte) (string : σ → Vector Bool 1600) (I : σ → Prop) {f : σ → σ} {add : σ → List β → σ} {zero : σ}
    (hzero : I zero ∧ string zero = zeros 1600)
    (hf : ∀ s, I s → I (f s) ∧ string (f s) = F (string s))
    (hadd : ∀ s, I s → ∀ X : List β, X.length = r → I (add s X) ∧ ∀ i (h : i < 1600),
      (string (add s X))[i] = ((string s)[i] ^^ ((X.map byte).getD (i / 8) 0).getLsbD (i % 8)))
    {d : Byte} {t : Bits} (h : Suffix d t) (M : Bytes) (P : List β) (hP : P.map byte = pad r d M) (i : Nat) :
    let s := Nat.repeat f (i / r)
      ((List.range (P.length / r)).foldl (fun s i => f (add s ((P.drop (r * i)).take r))) zero)
    I s ∧ ∀ n (hi : i < n) j (hj : j < 8), (string s)[8 * (i % r) + j]'(by have := Nat.mod_lt i hr.1; omega) =
      (SPONGE F pad10s1 (8 * r) (bitsOfBytesLsb M ++ t) (8 * n))[8 * i + j] := by
  have : NeZero (8 * r) := ⟨by omega⟩
  have len : (bitsOfBytesLsb (P.map byte)).length / (8 * r) = P.length / r := by
    rw [length_bitsOfBytesLsb, List.length_map, Nat.mul_div_mul_left _ _ (by decide)]
  have blocks (L : List (Fin ((bitsOfBytesLsb (P.map byte)).length / (8 * r)))) (s : σ) (hs : I s) :
      let s' := (L.map (·.val)).foldl (fun s i => f (add s ((P.drop (r * i)).take r))) s
      I s' ∧ string s' = L.foldl (fun S i =>
        F (S ^^^ (block (8 * r) _ i ++ zeros (1600 - 8 * r)).cast (by omega))) (string s) := by
    induction L generalizing s with
    | nil => exact ⟨hs, rfl⟩
    | cons k L ih =>
      have hk : r * k + r ≤ P.length := by
        have := Nat.mul_le_mul_left r (show k + 1 ≤ P.length / r from len ▸ k.isLt)
        have := Nat.mul_div_le P.length r
        simp only [Nat.mul_succ] at *; omega
      obtain ⟨h1, h2⟩ := hadd s hs ((P.drop (r * k)).take r) (by simp; omega)
      obtain ⟨h3, h4⟩ := hf _ h1
      have e : string (add s ((P.drop (r * k)).take r)) =
          string s ^^^ (block (8 * r) _ k ++ zeros (1600 - 8 * r)).cast (by omega) := by
        ext i hi
        rw [h2, getElem_xor, Vector.getElem_cast, Vector.getElem_append]; congr 1
        split
        next c =>
          have := getD_bits (P.map byte) (8 * r * k + i)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Nat.mul_assoc]; omega),
            show (8 * r * k + i) / 8 = r * k + i / 8 by rw [Nat.mul_assoc]; omega,
            show (8 * r * k + i) % 8 = i % 8 by rw [Nat.mul_assoc]; omega] at this
          simpa [block, List.getElem?_take, show i / 8 < r by omega] using this.symm
        next c => simp [List.getElem?_take, show ¬ i / 8 < r by omega]
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← e, ← h4]; exact ih _ h3
  have calls (k : Nat) (s : σ) (hs : I s) :
      I (Nat.repeat f k s) ∧ string (Nat.repeat f k s) = Nat.repeat F k (string s) := by
    induction k with
    | zero => exact ⟨hs, rfl⟩
    | succ k ih => exact ⟨(hf _ ih.1).1, (hf _ ih.1).2.trans (congrArg F ih.2)⟩
  obtain ⟨h1, h2⟩ := blocks (List.finRange _) zero hzero.1
  rw [show (List.finRange _).map (·.val) = List.range (P.length / r) from
    List.ext_getElem (by simpa using len) (by simp)] at h1 h2
  refine ⟨(calls _ _ h1).1, fun n hi j hj => ?_⟩
  have hm := Nat.mod_lt i hr.1
  have e : 8 * i + j = 8 * (i % r) + j + 8 * r * (i / r) := by
    have := Nat.div_add_mod i r; rw [Nat.mul_assoc]; omega
  have e1 : (8 * i + j) / (8 * r) = i / r := by
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have e2 : (8 * i + j) % (8 * r) = 8 * (i % r) + j := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [getElem_SPONGE, ← bits_pad r h, ← hP, (calls _ _ h1).2, h2, hzero.2]
  simp only [e1, e2, absorb]

/-- The first `n` bytes of a stream are those of the string that has their bits. -/
theorem take_eq {n : Nat} (s : Nat → Byte) (X : Vector Bool (8 * n))
    (h : ∀ i (hi : i < n) j (hj : j < 8), (s i).getLsbD j = X[8 * i + j]) :
    (List.range n).map s = (bytesOfBitsLsb X).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi : i < n := by simpa using hi
  ext j hj
  simp [bytesOfBitsLsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj, h i hi j hj]

end Agree.Keccak

import Standards.Modes.Lemmas
import Standards.Rfc3394
import Standards.Rfc3394Second

/-! The two texts of RFC 3394 define the same functions. The first works on strings of bits and the second on
numbers, which `bitsMsb` writes as strings. Each theorem has the name of the definitions that it equates, with
the first text on the left. The first text asks for `6n < 2^64`, and the second is defined for larger `n` too. -/
namespace Standards.Rfc3394Second.Agree
open Fips197 (Combination)
variable {Nk Nr n : Nat} [Combination Nk Nr] (K : Vector Byte (4 * Nk))

/-- Every string is the writing of one number. -/
theorem bitsMsb_bijective {w : Nat} (X : Vector Bool w) : ∃ x, bitsMsb x = X ∧ ∀ y, bitsMsb y = X → y = x :=
  ⟨_, bitsMsb_ofNat_natOfBitsMsb X, fun _ h => bitsMsb_inj (h.trans (bitsMsb_ofNat_natOfBitsMsb X).symm)⟩

theorem onBits (f : Vector Byte n → Vector Byte n) (W : BitVec (8 * n)) :
    onBits f (bitsMsb W) = bitsMsb (.ofNat _ (natOfBytesBE (f (bytesBE W)))) := by
  have : bytesOfBitsMsb (bitsMsb W) = bytesBE W := Vector.toList_inj.1 (bitsOfBytesMsb_inj (by
    rw [bitsOfBytesMsb_bytesOfBitsMsb, bitsOfBytesMsb_bytesBE]))
  simp only [Standards.onBits, this]
  rw [← bitsMsb_ofNat_natOfBitsMsb (first ..), ← natOfBitsMsb_bitsOfBytesMsb, toList_first,
    List.take_of_length_le (by simp)]

theorem AES (W) : Rfc3394.AES K (bitsMsb W) = bitsMsb (AES K W) := onBits (n := 16) ..
theorem AES' (W) : Rfc3394.AES_1 K (bitsMsb W) = bitsMsb (AES' K W) := onBits (n := 16) ..

theorem MSB {w : Nat} (j) (W : BitVec w) (h) : Standards.MSB j (bitsMsb W) h = bitsMsb (MSB j W (by simpa using h)) := by
  ext i hi
  have : j ≤ w := by simpa using h
  simp [Rfc3394Second.MSB, show j - 1 - i < j by omega, ← BitVec.getLsbD_eq_getElem]; congr 1; omega

theorem LSB {w : Nat} (j) (W : BitVec w) (h) : Standards.LSB j (bitsMsb W) h = bitsMsb (LSB j W (by simpa using h)) := by
  ext i hi
  have : j ≤ w := by simpa using h
  simp [Rfc3394Second.LSB, show j - 1 - i < j by omega, ← BitVec.getLsbD_eq_getElem]; congr 1; omega

theorem xor {w : Nat} (x y : BitVec w) : bitsMsb x ^^^ bitsMsb y = bitsMsb (x ^^^ y) := by ext; simp

theorem binary (t s h) : binary t s h = bitsMsb (.ofNat s t) := by rw [Standards.binary, BitVec.ofNatLT_eq_ofNat]

theorem append (x y : BitVec 64) : (bitsMsb x ++ bitsMsb y : Vector Bool 128) = bitsMsb (x ++ y) := (bitsMsb_append ..).symm

theorem defaultIV : Rfc3394.defaultIV = bitsMsb defaultIV := rfl

/-- The registers as strings. -/
abbrev written (s : BitVec 64 × Vector (BitVec 64) n) : Vector Bool 64 × Vector (Vector Bool 64) n :=
  (bitsMsb s.1, s.2.map bitsMsb)

theorem loop {ι : Type} {l : List ι} {f g} {s : BitVec 64 × Vector (BitVec 64) n} {t} (start : t = written s)
    (step : ∀ s i, f (written s) i = written (g s i)) : l.foldl f t = written (l.foldl g s) :=
  by subst start; exact List.foldl_hom written step

/-- A loop that sets registers. -/
theorem sets {ι : Type} (l : List ι) (k : ι → Nat) (hk : ∀ i, k i < n) (g : ι → BitVec 64)
    (R : Vector (BitVec 64) n) :
    l.foldl (fun R i => R.set (k i) (bitsMsb (g i)) (hk i)) (R.map bitsMsb) =
      (l.foldl (fun R i => R.set (k i) (g i) (hk i)) R).map bitsMsb :=
  List.foldl_hom _ fun _ _ => Vector.map_set.symm

theorem zero : Vector.replicate n (zeros 64) = (Vector.replicate n 0).map (bitsMsb (n := 64)) := by
  rw [Vector.map_replicate]; congr 1; ext; simp

theorem output {s : BitVec 64 × Vector (BitVec 64) (n + 1)} {t} (h : t = written s) :
    (Vector.ofFn fun i : Fin (n + 1) => if i.val = 0 then t.1 else t.2[i]) = (s.2.set 0 s.1).map bitsMsb := by
  subst h; ext1 i; cases i <;> simp

theorem wrap (P : Vector _ n) (IV h) :
    Rfc3394.wrap K (bitsMsb IV) (P.map bitsMsb) h = (wrap K P IV h.1).map bitsMsb := by
  simp only [Rfc3394.wrap, Rfc3394Second.wrap, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    Vector.getElem_map, zero, sets]
  refine output (loop rfl fun _ _ => ?_)
  simp only [Vector.getElem_map, append, AES, MSB, LSB, binary, xor, sets, written, Vector.map_set]

theorem Indexed.wrap (P : Vector _ n) (IV h) :
    Rfc3394.Indexed.wrap K (bitsMsb IV) (P.map bitsMsb) h = (Indexed.wrap K P IV h.1).map bitsMsb := by
  simp only [Rfc3394.Indexed.wrap, Rfc3394Second.Indexed.wrap, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    Id.run_pure, Vector.getElem_map, zero, sets]
  refine output (loop rfl fun _ _ => loop rfl fun _ _ => ?_)
  simp only [Vector.getElem_map, append, AES, MSB, LSB, binary, xor, written, Vector.map_set]

theorem registers (C : Vector _ (n + 1)) (h) :
    Rfc3394.unwrapRegisters K (C.map bitsMsb) h = written (registers K C h.1) := by
  simp only [Rfc3394.unwrapRegisters, Rfc3394Second.registers, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    Id.run_pure, Vector.getElem_map, zero, sets]
  refine loop rfl fun _ _ => ?_
  simp only [Vector.getElem_map, append, AES', MSB, LSB, binary, xor, sets, ← Vector.map_set]

theorem plaintext (R : Vector (BitVec 64) (n + 1)) :
    (Vector.ofFn fun i : Fin n => (R.map bitsMsb)[i.val + 1]) = (plaintext R).map bitsMsb := by
  ext1; simp [Rfc3394Second.plaintext]

theorem check {s : BitVec 64 × Vector (BitVec 64) (n + 1)} {t} (e : t = written s) (IV) :
    (if t.1 = bitsMsb IV then some (Vector.ofFn fun i : Fin n => t.2[i.val + 1]) else none) =
      (if s.1 = IV then some (Rfc3394Second.plaintext s.2) else none).map (·.map bitsMsb) := by
  subst e
  by_cases h : s.1 = IV
  · simp only [h, plaintext, ite_true, Option.map_some]
  · rw [if_no h, if_no fun e => h (bitsMsb_inj e)]; rfl

theorem unwrap (C : Vector _ (n + 1)) (IV h) :
    Rfc3394.unwrap K (bitsMsb IV) (C.map bitsMsb) h = (unwrap K C IV h.1).map (·.map bitsMsb) :=
  check (registers K C h) IV

theorem Indexed.unwrap (C : Vector _ (n + 1)) (IV h) :
    Rfc3394.Indexed.unwrap K (bitsMsb IV) (C.map bitsMsb) h = (Indexed.unwrap K C IV h.1).map (·.map bitsMsb) := by
  simp only [Rfc3394.Indexed.unwrap, Rfc3394Second.Indexed.unwrap, Indexed.registers, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure, Vector.getElem_map, zero, sets]
  refine check ?_ IV
  refine loop rfl fun _ _ => loop rfl fun _ _ => ?_
  simp only [Vector.getElem_map, append, AES', MSB, LSB, binary, xor, written, Vector.map_set]

theorem aes : Rfc3394.aes = aes := rfl
theorem id_aes128_wrap : Rfc3394.id_aes128_wrap = id_aes128_wrap := rfl
theorem id_aes192_wrap : Rfc3394.id_aes192_wrap = id_aes192_wrap := rfl
theorem id_aes256_wrap : Rfc3394.id_aes256_wrap = id_aes256_wrap := rfl

end Standards.Rfc3394Second.Agree

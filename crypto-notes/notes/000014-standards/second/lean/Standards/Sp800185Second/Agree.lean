import Standards.Sp800185
import Standards.Sp800185Second.Fast

/-! The two texts of SP 800-185 define the same functions on the same domains. Each theorem has the name of the
definitions that it equates, with the first text on the left. -/
namespace Standards.Sp800185Second.Agree
set_option exponentiation.threshold 2040

theorem enc8 (i h) : Sp800185.enc8 i h = Sp800185Second.enc8 ⟨i, by omega⟩ := rfl
theorem chars (s h) : Sp800185.ascii s h = Sp800185Second.chars s.toList h := rfl
theorem Name.KMAC : Sp800185.ascii "KMAC" = Sp800185Second.Name.KMAC := by decide
theorem Name.TupleHash : Sp800185.ascii "TupleHash" = Sp800185Second.Name.TupleHash := by decide
theorem Name.ParallelHash : Sp800185.ascii "ParallelHash" = Sp800185Second.Name.ParallelHash := by decide

theorem smallest : Sp800185.smallest = Sp800185Second.smallest := by
  funext x n; fun_induction Sp800185.smallest x n <;> rw [Sp800185Second.smallest] <;> simp [*]

/-- Steps 2 and 3 of both encodings. -/
theorem digits {x n m} (e : n = m) (h h') (hd : ∀ i : Fin n, (bytesBE (n := n) (.ofNatLT x h))[i].toNat ≤ 255) :
    (List.finRange n).flatMap (fun i : Fin n => (Sp800185.enc8 (bytesBE (n := n) (.ofNatLT x h))[i].toNat (hd i)).toList) =
    (bytesBE (n := m) (.ofNatLT x h')).toList.flatMap fun b => (Sp800185Second.enc8 b.toFin).toList := by
  subst e
  have (v : Vector Byte n) : v.toList = (List.finRange n).map (v[·]) := List.ext_getElem (by simp) (by simp)
  rw [this, List.flatMap_map]; rfl

theorem right_encode : @Sp800185.right_encode = @Sp800185Second.right_encode := by
  funext x h
  simp only [Sp800185.right_encode, Sp800185Second.right_encode, List.flatMap_append, List.flatMap_map]
  rw [digits (by rw [smallest]) _ (lt_smallest x 1)]; simp [enc8, smallest]

theorem left_encode : @Sp800185.left_encode = @Sp800185Second.left_encode := by
  funext x h
  simp only [Sp800185.left_encode, Sp800185Second.left_encode, List.flatMap_append, List.flatMap_map]
  rw [digits (by rw [smallest]) _ (lt_smallest x 1)]; simp [enc8, smallest]

theorem encode_string : @Sp800185.encode_string = @Sp800185Second.encode_string := by
  funext S h; rw [Sp800185.encode_string, left_encode]; rfl

theorem bytepad.bits : Sp800185.padToByte = Sp800185Second.bytepad.bits := by
  funext z; fun_induction Sp800185.padToByte z <;> rw [Sp800185Second.bytepad.bits] <;>
    simp only [*, ↓reduceIte, ne_eq, not_false_eq_true]

theorem bytepad.bytes : @Sp800185.padToBlock = @Sp800185Second.bytepad.bytes := by
  funext w _ z; fun_induction Sp800185.padToBlock w z <;> rw [Sp800185Second.bytepad.bytes] <;>
    simp only [*, ↓reduceIte, ne_eq, not_false_eq_true]

theorem bytepad : @Sp800185.bytepad = @Sp800185Second.bytepad := by
  funext X w _ h; rw [Sp800185.bytepad, left_encode, bytepad.bits, bytepad.bytes]; rfl

theorem substring : Sp800185.substring = Sp800185Second.substring := rfl

/-- The loop of TupleHash, which the first text runs from 0 and the second from 1. -/
theorem encodeTuple (X : List Bits) (h) : Sp800185Second.encodeTuple X h = (List.finRange X.length).foldl
    (fun z (i : Fin X.length) => z ++ Sp800185Second.encode_string X[i] (h _ (List.getElem_mem _))) [] := by
  simp [Sp800185Second.encodeTuple, between, List.foldl_map]

/-- Unfolds both definitions and rewrites the first with the theorems above. -/
local macro "agree " f:ident g:ident : tactic => `(tactic| (
  delta $f $g
  simp only [right_encode, left_encode, encode_string, bytepad, substring, Name.KMAC, Name.TupleHash, Name.ParallelHash,
    hashBlocks, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, encodeTuple]))

theorem cSHAKE128 : @Sp800185.cSHAKE128 = @Sp800185Second.cSHAKE128 := by
  funext X L N S h; agree Sp800185.cSHAKE128 Sp800185Second.cSHAKE128

theorem cSHAKE256 : @Sp800185.cSHAKE256 = @Sp800185Second.cSHAKE256 := by
  funext X L N S h; agree Sp800185.cSHAKE256 Sp800185Second.cSHAKE256

theorem KMAC128 : @Sp800185.KMAC128 = @Sp800185Second.KMAC128 := by
  funext K X L S h; agree Sp800185.KMAC128 Sp800185Second.KMAC128; rw [cSHAKE128]

theorem KMAC256 : @Sp800185.KMAC256 = @Sp800185Second.KMAC256 := by
  funext K X L S h; agree Sp800185.KMAC256 Sp800185Second.KMAC256; rw [cSHAKE256]

theorem KMACXOF128 : @Sp800185.KMACXOF128 = @Sp800185Second.KMACXOF128 := by
  funext K X L S h; agree Sp800185.KMACXOF128 Sp800185Second.KMACXOF128; rw [cSHAKE128]

theorem KMACXOF256 : @Sp800185.KMACXOF256 = @Sp800185Second.KMACXOF256 := by
  funext K X L S h; agree Sp800185.KMACXOF256 Sp800185Second.KMACXOF256; rw [cSHAKE256]

theorem TupleHash128 : @Sp800185.TupleHash128 = @Sp800185Second.TupleHash128 := by
  funext X L S h; agree Sp800185.TupleHash128 Sp800185Second.TupleHash128; rw [cSHAKE128]

theorem TupleHash256 : @Sp800185.TupleHash256 = @Sp800185Second.TupleHash256 := by
  funext X L S h; agree Sp800185.TupleHash256 Sp800185Second.TupleHash256; rw [cSHAKE256]

theorem TupleHashXOF128 : @Sp800185.TupleHashXOF128 = @Sp800185Second.TupleHashXOF128 := by
  funext X L S h; agree Sp800185.TupleHashXOF128 Sp800185Second.TupleHashXOF128; rw [cSHAKE128]

theorem TupleHashXOF256 : @Sp800185.TupleHashXOF256 = @Sp800185Second.TupleHashXOF256 := by
  funext X L S h; agree Sp800185.TupleHashXOF256 Sp800185Second.TupleHashXOF256; rw [cSHAKE256]

theorem ParallelHash128 (X B) [NeZero B] (L S h) :
    Sp800185.ParallelHash128 X B L S h = Sp800185Second.ParallelHash128 X B L S (and_assoc.2 h) := by
  agree Sp800185.ParallelHash128 Sp800185Second.ParallelHash128; rw [cSHAKE128]

theorem ParallelHash256 (X B) [NeZero B] (L S h) :
    Sp800185.ParallelHash256 X B L S h = Sp800185Second.ParallelHash256 X B L S (and_assoc.2 h) := by
  agree Sp800185.ParallelHash256 Sp800185Second.ParallelHash256; rw [cSHAKE256]

theorem ParallelHashXOF128 (X B) [NeZero B] (L S h) :
    Sp800185.ParallelHashXOF128 X B L S h = Sp800185Second.ParallelHashXOF128 X B L S (and_assoc.2 h) := by
  agree Sp800185.ParallelHashXOF128 Sp800185Second.ParallelHashXOF128; rw [cSHAKE128]

theorem ParallelHashXOF256 (X B) [NeZero B] (L S h) :
    Sp800185.ParallelHashXOF256 X B L S h = Sp800185Second.ParallelHashXOF256 X B L S (and_assoc.2 h) := by
  agree Sp800185.ParallelHashXOF256 Sp800185Second.ParallelHashXOF256; rw [cSHAKE256]

theorem A.KMAC128 : @Sp800185.A.KMAC128 = @Sp800185Second.A.KMAC128 := by
  funext K X L S h; agree Sp800185.A.KMAC128 Sp800185Second.A.KMAC128

theorem A.KMAC256 : @Sp800185.A.KMAC256 = @Sp800185Second.A.KMAC256 := by
  funext K X L S h; agree Sp800185.A.KMAC256 Sp800185Second.A.KMAC256

theorem A.KMACXOF128 : @Sp800185.A.KMACXOF128 = @Sp800185Second.A.KMACXOF128 := by
  funext K X L S h; agree Sp800185.A.KMACXOF128 Sp800185Second.A.KMACXOF128

theorem A.KMACXOF256 : @Sp800185.A.KMACXOF256 = @Sp800185Second.A.KMACXOF256 := by
  funext K X L S h; agree Sp800185.A.KMACXOF256 Sp800185Second.A.KMACXOF256

theorem A.TupleHash128 : @Sp800185.A.TupleHash128 = @Sp800185Second.A.TupleHash128 := by
  funext X L S h; agree Sp800185.A.TupleHash128 Sp800185Second.A.TupleHash128

theorem A.TupleHash256 : @Sp800185.A.TupleHash256 = @Sp800185Second.A.TupleHash256 := by
  funext X L S h; agree Sp800185.A.TupleHash256 Sp800185Second.A.TupleHash256

theorem A.TupleHashXOF128 : @Sp800185.A.TupleHashXOF128 = @Sp800185Second.A.TupleHashXOF128 := by
  funext X L S h; agree Sp800185.A.TupleHashXOF128 Sp800185Second.A.TupleHashXOF128

theorem A.TupleHashXOF256 : @Sp800185.A.TupleHashXOF256 = @Sp800185Second.A.TupleHashXOF256 := by
  funext X L S h; agree Sp800185.A.TupleHashXOF256 Sp800185Second.A.TupleHashXOF256

theorem A.ParallelHash128 (X B) [NeZero B] (L S h) :
    Sp800185.A.ParallelHash128 X B L S h = Sp800185Second.A.ParallelHash128 X B L S (and_assoc.2 h) := by
  agree Sp800185.A.ParallelHash128 Sp800185Second.A.ParallelHash128

theorem A.ParallelHash256 (X B) [NeZero B] (L S h) :
    Sp800185.A.ParallelHash256 X B L S h = Sp800185Second.A.ParallelHash256 X B L S (and_assoc.2 h) := by
  agree Sp800185.A.ParallelHash256 Sp800185Second.A.ParallelHash256

theorem A.ParallelHashXOF128 (X B) [NeZero B] (L S h) :
    Sp800185.A.ParallelHashXOF128 X B L S h = Sp800185Second.A.ParallelHashXOF128 X B L S (and_assoc.2 h) := by
  agree Sp800185.A.ParallelHashXOF128 Sp800185Second.A.ParallelHashXOF128

theorem A.ParallelHashXOF256 (X B) [NeZero B] (L S h) :
    Sp800185.A.ParallelHashXOF256 X B L S h = Sp800185Second.A.ParallelHashXOF256 X B L S (and_assoc.2 h) := by
  agree Sp800185.A.ParallelHashXOF256 Sp800185Second.A.ParallelHashXOF256

theorem ceilLg (R) [NeZero R] : Sp800185.ceilLg R = Sp800185Second.ceilLg R := by
  have := Nat.pos_of_neZero R
  have le (e) : Sp800185.ceilLg R ≤ e ↔ R ≤ 2 ^ e := by
    rw [Sp800185.ceilLg, ← Nat.lt_succ_iff, Nat.log2_lt (by omega), Nat.pow_succ]; omega
  have (e) (h : e ≤ Sp800185.ceilLg R) : Sp800185.ceilLg R = Sp800185Second.ceilLg R e := by
    fun_induction Sp800185Second.ceilLg R e with
    | case1 e he => exact Nat.le_antisymm ((le e).2 he) h
    | case2 e he ih => exact ih (Nat.lt_of_not_le (mt (le e).1 he))
  exact this 0 (Nat.zero_le _)

theorem bits_to_integer : Sp800185.bits_to_integer = Sp800185Second.bits_to_integer := by
  funext b
  simp only [Sp800185.bits_to_integer, Sp800185Second.bits_to_integer, between, List.map_map, natOfBitsMsb]
  induction b with
  | nil => rfl
  | cons c b ih =>
    rw [List.reverse_cons, natOfBitsLsb_append, ih]
    simp [List.finRange_succ, Function.comp_def, natOfBitsLsb, Nat.add_comm]

/-- The first text takes the bits requested beyond `k`, and the second the whole length. The first asks for `H` on the
valid lengths only, and each such function is the restriction of one on all lengths. -/
theorem intoRange {Valid : Nat → Prop} (H : (L : Nat) → Vector Bool L) (R) [NeZero R] (extra h) :
    Sp800185.hashIntoRange (fun L (_ : Valid L) => H L) R extra h =
      Sp800185Second.intoRange H R (intoRange.k R + extra) := by
  simp only [Sp800185.hashIntoRange, Sp800185Second.intoRange, intoRange.k, bits_to_integer]; rw [ceilLg]

end Standards.Sp800185Second.Agree

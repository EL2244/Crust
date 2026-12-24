import Forms.Keccak

/-! A round of KECCAK-p[1600, n] with the lanes numbered `j = x + 5 y`, and rotations as pairs of shifts. -/
namespace Agree.Lanes
open Standards Standards.Fips202 Keccak

/-- `a j z` is bit `z` of lane `j`. -/
abbrev Lanes := Nat → Nat → Bool

/-- The string of 1600 bits. -/
def str (a : Lanes) : Vector Bool 1600 := .ofFn fun i => a (i / 64) (i % 64)

theorem getElem_str (a : Lanes) (i : Nat) (h : i < 1600) : (str a)[i] = a (i / 64) (i % 64) := Vector.getElem_ofFn ..

def column (a : Lanes) (x z : Nat) : Bool := a x z ^^ a (x + 5) z ^^ a (x + 10) z ^^ a (x + 15) z ^^ a (x + 20) z
def theta (a : Lanes) : Lanes := fun j z => a j z ^^ column a ((j + 4) % 5) z ^^ column a ((j + 1) % 5) ((z + 64 - 1) % 64)
/-- The lane that π moves to lane `j`. -/
def source (j : Nat) : Nat := (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5)
def rhoPi (a : Lanes) : Lanes := fun j z => a (source j) ((z + 64 - offsets.getD (source j) 0) % 64)
def chi (a : Lanes) : Lanes := fun j z => a j z ^^ (!a (j / 5 * 5 + (j + 1) % 5) z && a (j / 5 * 5 + (j + 2) % 5) z)
def round (a : Lanes) (c : Nat) : Lanes := fun j z => chi (rhoPi (theta a)) j z ^^ (j == 0 && c.testBit z)

theorem source_lt (j : Nat) : source j < 25 := by unfold source; omega

def cube (a : Lanes) : Cube := fun x y z => a (x + 5 * y) z

theorem string_cube (a : Lanes) : string (cube a) = str a := by
  ext i h; rw [getElem_string, getElem_str, cube]; congr 1; omega

theorem round_eq (a : Lanes) {i : Nat} (hi : i < 24) :
    arr (cube (round a (constants.getD i 0))) = Rnd (arr (cube a)) i := by
  have t : arr (Keccak.theta (cube a)) = arr (cube (theta a)) := arr_congr fun x _ y _ z _ => by
    simp only [Keccak.theta, theta, parity, column, cube, Bool.xor_assoc,
      show ∀ d, (x + 5 * y + d) % 5 = (x + d) % 5 by omega]; rfl
  have r (a) : arr (pi (rho (cube a))) = arr (cube (rhoPi a)) := arr_congr fun x _ y _ z _ => by
    simp only [pi, rho, rhoPi, cube, show source (x + 5 * y) = (x + 3 * y) % 5 + 5 * x by unfold source; omega]
  have c (a) : arr (Keccak.chi (cube a)) = arr (cube (chi a)) := arr_congr fun x _ y _ z _ => by
    simp only [Keccak.chi, chi, cube,
      show ∀ d, (x + 5 * y) / 5 * 5 + (x + 5 * y + d) % 5 = (x + d) % 5 + 5 * y by omega]
  rw [Rnd, ← theta_eq, t, ← rho_eq, ← pi_eq, r, ← chi_eq, c, ← iota_eq _ hi]
  refine arr_congr fun x _ y _ z _ => ?_
  by_cases h : x = 0 ∧ y = 0
  · simp [iota, cube, round, h]
  · simp [iota, cube, round, h, show (x + 5 * y == 0) = false by simp; omega]

/-- A round from its three layers, each known on the lanes and bits of a state only. -/
theorem round_of {a t b o : Lanes} {k : Nat} (ht : ∀ j < 25, ∀ z < 64, t j z = theta a j z)
    (hb : ∀ j < 25, ∀ z < 64, b j z = rhoPi t j z)
    (ho : ∀ j < 25, ∀ z < 64, o j z = (chi b j z ^^ (j == 0 && k.testBit z))) :
    ∀ j < 25, ∀ z < 64, o j z = round a k j z := fun j hj z hz => by
  have e : ∀ j < 25, b j z = rhoPi (theta a) j z := fun j hj => by
    rw [hb j hj z hz]; exact ht _ (source_lt j) _ (by omega)
  rw [ho j hj z hz, round, chi, chi, e _ hj, e _ (by omega), e _ (by omega)]

/-- The last `n` rounds as a loop over their constants, on a type `σ` of states and `κ` of constants. `I` is
what a round needs of a state, and keeps. -/
theorem foldl_eq {σ κ : Type} (v : σ → Lanes) (k : κ → Nat) (step : σ → κ → σ) (I : σ → Prop)
    (h : ∀ s c, I s → k c < 2 ^ 64 → I (step s c) ∧ ∀ j < 25, ∀ z < 64, v (step s c) j z = round (v s) (k c) j z)
    {n : Nat} (hn : n ≤ 24) {cs : List κ} (hc : cs.map k = constants.drop (24 - n)) (s : σ) (hs : I s) :
    I (cs.foldl step s) ∧ str (v (cs.foldl step s)) = KECCAK_p 1600 n (str (v s)) := by
  have fold (cs : List κ) (s : σ) (hs : I s) (i : Nat) (hi : i ≤ 24) (hc : cs.map k = constants.drop i) :
      I (cs.foldl step s) ∧ arr (cube (v (cs.foldl step s))) =
        ((List.range' i (24 - i)).map Int.ofNat).foldl Rnd (arr (cube (v s))) := by
    have len : constants.length = 24 := rfl
    have := congrArg List.length hc
    induction cs generalizing s i with
    | nil => simp [len] at this; simp [show 24 - i = 0 by omega, hs]
    | cons c cs ih =>
      simp [len] at this
      rw [List.drop_eq_getElem_cons (by omega), List.map_cons, List.cons.injEq] at hc
      have lt : ∀ i (h : i < constants.length), constants[i] < 2 ^ 64 := by decide
      replace h := h s c hs (hc.1 ▸ lt i _)
      have e : arr (cube (v (step s c))) = Rnd (arr (cube (v s))) i := by
        rw [← round_eq _ (by omega), ← List.getElem_eq_getD (h := by omega), ← hc.1]
        exact arr_congr fun _ _ _ _ _ hz => h.2 _ (by omega) _ hz
      rw [show 24 - i = 24 - (i + 1) + 1 by omega, List.range'_succ, List.map_cons, List.foldl_cons, List.foldl_cons]
      exact e ▸ ih _ h.1 (i + 1) (by omega) hc.2 (congrArg _ hc.2)
  have r : fromTo (12 + 2 * l 1600 - n) (12 + 2 * l 1600 - 1) =
      (List.range' (24 - n) (24 - (24 - n))).map Int.ofNat := by
    rw [fromTo, show l 1600 = 6 by decide]
    refine List.ext_getElem (by simp; omega) fun i _ _ => by simp; omega
  refine ⟨(fold cs s hs _ (by omega) hc).1, ?_⟩
  rw [KECCAK_p_eq, r, ← string_cube, ← string_cube, string_eq, string_eq, toStateArray_toBitString,
    (fold cs s hs _ (by omega) hc).2]

theorem testBit_rot {x : Nat} (hx : x < 2 ^ 64) {r z : Nat} (hr : r < 64) (hz : z < 64) :
    (x <<< r ||| x >>> (64 - r)).testBit z = x.testBit ((z + 64 - r) % 64) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : z < r
  · simp [show ¬ r ≤ z by omega]; congr 1; omega
  · rw [Nat.testBit_lt_two_pow (i := 64 - r + z) (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show r ≤ z by omega]; congr 1; omega

/-- Bit `z` of a machine word. -/
def ubit (x : UInt64) (z : Nat) : Bool := x.toBitVec.getLsbD z

@[simp] theorem ubit_xor (x y z) : ubit (x ^^^ y) z = (ubit x z ^^ ubit y z) := by simp [ubit]
@[simp] theorem ubit_and (x y z) : ubit (x &&& y) z = (ubit x z && ubit y z) := by simp [ubit]
theorem ubit_not (x) {z} (h : z < 64) : ubit (~~~x) z = !ubit x z := by simp [ubit, h]
theorem ubit_eq (x z) : ubit x z = x.toNat.testBit z := rfl

/-- Shifts of machine words are modulo 64, so that no case is needed for `r = 0`. -/
theorem ubit_rot (x : UInt64) {r r' : UInt64} (hr : r.toNat < 64) (h' : r'.toNat % 64 = (64 - r.toNat) % 64)
    {z : Nat} (hz : z < 64) : ubit (x <<< r ||| x >>> r') z = ubit x ((z + 64 - r.toNat) % 64) := by
  simp only [ubit, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.toNat_umod, UInt64.toNat_toBitVec, show BitVec.toNat (64 : BitVec 64) = 64 from rfl, h',
    Nat.mod_eq_of_lt hr, hz, decide_true, Bool.true_and]
  by_cases h0 : r.toNat = 0
  · simp [h0, Nat.mod_eq_of_lt hz]
  · rw [Nat.mod_eq_of_lt (show 64 - r.toNat < 64 by omega)]
    by_cases h : z < r.toNat
    · simp [h]; congr 1; omega
    · rw [BitVec.getLsbD_of_ge _ (64 - r.toNat + z) (by omega)]; simp [h]; congr 1; omega

theorem ubit_rot_ofNat (x : UInt64) {r' : UInt64} {r : Nat} (hr : r < 64) (h' : r'.toNat % 64 = (64 - r) % 64)
    {z : Nat} (hz : z < 64) : ubit (x <<< .ofNat r ||| x >>> r') z = ubit x ((z + 64 - r) % 64) := by
  have e : (UInt64.ofNat r).toNat = r := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  rw [ubit_rot x (by omega) (by rw [e, h']) hz, e]

theorem toNat_sub {r : Nat} (hr : r < 64) : (64 - UInt64.ofNat r).toNat % 64 = (64 - r) % 64 := by
  revert r; decide

theorem getElem!_ofFn {n j : Nat} (f : Fin n → UInt64) (h : j < n) : (Array.ofFn f)[j]! = f ⟨j, h⟩ := by simp [h]

theorem getElem!_map_range {n j : Nat} (f : Nat → UInt64) (h : j < n) : ((Array.range n).map f)[j]! = f j := by simp [h]

theorem getElem!_modify (a : Array UInt64) (k : UInt64) {j : Nat} (h : j < a.size) :
    (a.modify 0 (· ^^^ k))[j]! = a[j]! ^^^ if j = 0 then k else 0 := by
  cases j <;> simp [h, Array.getElem_modify]

/-- A round on machine words, as several folders of note 000012 write it. -/
theorem word_round {a c b o : Nat → UInt64} {k : UInt64} (rot : UInt64 → Nat → UInt64)
    (hr : ∀ x, ∀ r < 64, ∀ z < 64, ubit (rot x r) z = ubit x ((z + 64 - r) % 64))
    (hc : ∀ x < 5, c x = a x ^^^ a (x + 5) ^^^ a (x + 10) ^^^ a (x + 15) ^^^ a (x + 20))
    (hb : ∀ j < 25, b j = rot (a (source j) ^^^ c ((source j + 4) % 5) ^^^ rot (c ((source j + 1) % 5)) 1)
      (offsets.getD (source j) 0))
    (ho : ∀ j < 25, o j = b j ^^^ (~~~b (j / 5 * 5 + (j + 1) % 5) &&& b (j / 5 * 5 + (j + 2) % 5)) ^^^
      if j = 0 then k else 0) :
    ∀ j < 25, ∀ z < 64, ubit (o j) z = round (fun j => ubit (a j)) k.toNat j z := by
  refine round_of (b := fun j => ubit (b j)) (fun _ _ _ _ => rfl) (fun j hj z hz => ?_) fun j hj z hz => ?_
  · rw [hb j hj, hr _ _ (offsets_lt _ (source_lt j)) _ hz, ubit_xor, ubit_xor, hr _ _ (by omega) _ (by omega),
      hc _ (by omega), hc _ (by omega)]
    simp only [ubit_xor]; rfl
  · rw [ho j hj, ubit_xor, ubit_xor, ubit_and, ubit_not _ hz, chi]
    cases j <;> simp [ubit_eq]

/-! ## The state as one number -/

/-- Bit `z` of lane `j` of a number. -/
def nat (s : Nat) : Lanes := fun j z => s.testBit (64 * j + z)

theorem getElem_str_nat (s i : Nat) (h : i < 1600) : (str (nat s))[i] = s.testBit i := by
  rw [getElem_str, nat, Nat.div_add_mod]

theorem testBit_lane (s j : Nat) {z : Nat} (hz : z < 64) : (s >>> (64 * j) % 2 ^ 64).testBit z = nat s j z := by
  simp only [Nat.testBit_mod_two_pow, hz, decide_true, Bool.true_and, Nat.testBit_shiftRight, nat]

theorem testBit_rotl {x : Nat} (hx : x < 2 ^ 64) {r z : Nat} (hr : r < 64) (hz : z < 64) :
    ((x <<< r ||| x >>> (64 - r)) % 2 ^ 64).testBit z = x.testBit ((z + 64 - r) % 64) := by
  rw [Nat.testBit_mod_two_pow, testBit_rot hx hr hz, decide_eq_true hz, Bool.true_and]

/-- Lanes below `2 ^ 64` put together, the first lowest, by any `g` that does so for one more lane. -/
theorem nat_foldr {g : Nat → Nat → Nat} {f : Nat → Nat} {n : Nat} (hf : ∀ i < n, f i < 2 ^ 64)
    (hg : ∀ i < n, ∀ s, g i s = 2 ^ 64 * s + f i) {j z : Nat} (hj : j < n) (hz : z < 64) :
    nat ((List.range n).foldr g 0) j z = (f j).testBit z := by
  induction n generalizing g f j with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, hg 0 (by omega), nat,
      Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases j with
    | zero => simp [hz]
    | succ j =>
      rw [if_neg (by omega), show 64 * (j + 1) + z - 64 = 64 * j + z by omega]
      exact ih (fun i _ => hf _ (by omega)) (fun i _ => hg _ (by omega)) (by omega)

theorem nat_xor_constant (s : Nat) {c : Nat} (hc : c < 2 ^ 64) (j z : Nat) :
    nat (s ^^^ c) j z = (nat s j z ^^ (j == 0 && c.testBit z)) := by
  rw [nat, Nat.testBit_xor]
  cases j with
  | zero => simp [nat]
  | succ j =>
    rw [Nat.testBit_lt_two_pow (x := c) (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [nat]

theorem testBit_natOfBytesLE (X : Bytes) (i : Nat) :
    (natOfBytesLE X).testBit i = (X.getD (i / 8) 0).getLsbD (i % 8) := by
  induction X generalizing i with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    rw [natOfBytesLE, List.foldr_cons, Nat.add_comm]
    refine (Nat.testBit_two_pow_mul_add (i := 8) _ b.isLt i).trans ?_
    split
    next h => rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    next h => rw [show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; exact ih _

theorem natOfBytesLE_append (X Y : Bytes) :
    natOfBytesLE (X ++ Y) = natOfBytesLE X + natOfBytesLE Y <<< (8 * X.length) := by
  induction X with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    show b.toNat + 256 * natOfBytesLE (X ++ Y) = b.toNat + 256 * natOfBytesLE X + _
    rw [ih, List.length_cons, Nat.mul_succ, Nat.shiftLeft_add, Nat.shiftLeft_eq (_ <<< _)]; omega

theorem natOfBytesLE_zeros (k : Nat) : natOfBytesLE (.replicate k 0) = 0 := by
  induction k <;> simp_all [natOfBytesLE, List.replicate_succ]

/-- A number is that of `n` bytes if it has their bits and no others. -/
theorem eq_natOfBytesLE {n x : Nat} {X : Vector Byte n} (hx : x < 2 ^ (8 * n))
    (h : ∀ i (hi : i < n), ∀ j < 8, X[i].getLsbD j = x.testBit (8 * i + j)) : x = natOfBytesLE X := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_natOfBytesLE]
  by_cases c : i / 8 < n
  · rw [← List.getElem_eq_getD (h := by simpa using c), Vector.getElem_toList, h _ c _ (by omega), Nat.div_add_mod]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [c]

/-! ## Lanes as bytes, and sponges on one block -/

/-- The bytes of a list of lanes, the least significant first. -/
def bytes (l : List (BitVec 64)) : Bytes := l.flatMap fun x => bytesLE (n := 8) x

theorem length_bytes (l : List (BitVec 64)) : (bytes l).length = 8 * l.length := by
  induction l <;> simp_all [bytes]; omega

theorem getD_bytes (l : List (BitVec 64)) (i : Nat) {j : Nat} (hj : j < 8) :
    ((bytes l).getD i 0).getLsbD j = (l.getD (i / 8) 0).getLsbD (8 * (i % 8) + j) := by
  induction l generalizing i with
  | nil => simp [bytes]
  | cons x l ih =>
    have e : bytes (x :: l) = (bytesLE (n := 8) x).toList ++ bytes l := rfl
    by_cases h : i < 8
    · simp [e, List.getElem?_append_left, h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, bytesLE, hj,
        -BitVec.getLsbD_eq_getElem]
    · have := ih (i - 8)
      rw [show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]
      simpa [e, List.getElem?_append_right, Nat.not_lt.1 h] using this

/-- The bytes of `l` are `X` if they have its bits. -/
theorem bytes_eq {l : List (BitVec 64)} {n : Nat} {X : Vector Byte n} (hn : n = 8 * l.length)
    (h : ∀ i (hi : i < n), ∀ j < 8, X[i].getLsbD j = (l.getD (i / 8) 0).getLsbD (8 * (i % 8) + j)) :
    bytes l = X.toList :=
  List.ext_getElem (by simp [length_bytes, hn]) fun i _ hi => BitVec.eq_of_getLsbD_eq fun j hj => by
    rw [List.getElem_eq_getD 0, getD_bytes _ _ hj, ← h i (by simpa using hi) j hj, Vector.getElem_toList]

/-- The string of a list of lanes, with zeros after it. -/
def lanes (l : List (BitVec 64)) : Vector Bool 1600 := str fun j => (l.getD j 0).getLsbD

theorem getElem_lanes (l : List (BitVec 64)) (i : Nat) (h : i < 1600) :
    (lanes l)[i] = ((bytes l).getD (i / 8) 0).getLsbD (i % 8) := by
  rw [getD_bytes _ _ (by omega), lanes, getElem_str]; congr 2 <;> omega

/-- Machine words as lanes. -/
abbrev bv (l : List UInt64) : List (BitVec 64) := l.map (·.toBitVec)

theorem lanes_bv (l : List UInt64) : lanes (bv l) = str fun j => ubit (l.getD j 0) := by
  ext i hi
  simp only [lanes, getElem_str, ubit, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i / 64]? <;> rfl

theorem str_congr {a a' : Lanes} (h : ∀ j < 25, ∀ z < 64, a j z = a' j z) : str a = str a' := by
  ext i hi; rw [getElem_str, getElem_str, h _ (by omega) _ (by omega)]

/-- If the lanes `l` are the padded message, one block, the first block of output is that of one call. -/
theorem one_block {F : Vector Bool 1600 → Vector Bool 1600} {r : Nat} (hr : 0 < r ∧ r < 200) {d : Byte} {t : Bits}
    (h : Suffix d t) {M : Bytes} {l : List (BitVec 64)} (hl : bytes l = pad r d M) (len : 8 * l.length = r)
    {n i j : Nat} (hi : i < n) (hi' : i < r) (hj : j < 8) :
    (SPONGE F pad10s1 (8 * r) (bitsOfBytesLsb M ++ t) (8 * n))[8 * i + j] = (F (lanes l))[8 * i + j] := by
  have := (sponge_eq (F := F) hr id id (fun _ => True) (f := F) (zero := zeros 1600)
    (add := fun S X => .ofFn fun i => S[i] ^^ (X.getD (i / 8) 0).getLsbD (i % 8)) ⟨trivial, rfl⟩
    (fun _ _ => ⟨trivial, rfl⟩) (fun _ _ _ _ => ⟨trivial, fun _ _ => by simp⟩) h M (bytes l)
    (by rw [List.map_id, hl]) i).2 n hi j hj
  rw [← this]
  have e : (bytes l).take r = bytes l := List.take_of_length_le (by rw [length_bytes]; omega)
  simp only [Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', length_bytes, len, Nat.div_self hr.1, Nat.repeat, id,
    List.range_one, List.foldl, Nat.mul_zero, List.drop_zero, e]
  refine congrArg (fun S => (F S)[8 * i + j]) (Vector.ext fun i hi => ?_)
  rw [getElem_lanes]; simp

/-- SHA3-256 of sixteen lanes is one call. -/
theorem SHA3_256_sixteen {l o : List (BitVec 64)} (hl : l.length = 16) (ho : o.length = 4)
    (h : ∀ i (hi : i < 256), (o.getD (i / 64) 0).getLsbD (i % 64) =
      (KECCAK_p 1600 24 (lanes (l ++ [0x8000000000000006])))[i]) :
    bytes o = (bytesOfBitsLsb (n := 32) (SHA3_256 (bitsOfBytesLsb (bytes l)))).toList := by
  refine bytes_eq (by omega) fun i hi j hj => ?_
  have e : bytes (l ++ [0x8000000000000006]) = pad 136 0x06 (bytes l) := by
    rw [pad, length_bytes, hl, bytes, List.flatMap_append]; rfl
  have := one_block (F := KECCAK_p 1600 24) (r := 136) (by omega) (t := [false, true]) (by decide) e (by simp [hl])
    hi (by omega) hj
  rw [← h _ (by omega), show (8 * i + j) / 64 = i / 8 by omega, show (8 * i + j) % 64 = 8 * (i % 8) + j by omega] at this
  rw [← this]
  simp [bytesOfBitsLsb, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj, -BitVec.getLsbD_eq_getElem]; rfl

end Agree.Lanes

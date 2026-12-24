import Standards.Fips202.Fast

/-!
# RFC 9861, KangarooTwelve and TurboSHAKE (October 2025), second text

In the notation of 1.1, `|s|` is `s.length`, `||` is `++`, `^` is `^^^`, `&` is `&&&` and `**` is `^`.
The pseudocode of Appendix A is in the namespace `A`.
-/
namespace Standards.Rfc9861Second

/-! ## 1.1 Conventions -/

/-- 1.1: `00^b`. -/
abbrev zeroBytes (b : Nat) : Vector Byte b := .replicate b 0x00

/-- 1.1: `s[n:m]`. -/
def slice (s : Bytes) (n m : Nat) (h : n ≤ m ∧ m ≤ s.length := by bound) : Vector Byte (m - n) :=
  first (m - n) (s.drop n)

/-- 1.1: `s[n:]`. -/
def sliceFrom (s : Bytes) (n : Nat) (h : n ≤ s.length := by bound) : Vector Byte (s.length - n) :=
  slice s n s.length

/-- 1.1: `x & y`, and the `not` of A.1. -/
scoped instance {n : Nat} : AndOp (Vector Byte n) := ⟨Vector.zipWith (· &&& ·)⟩
scoped instance {n : Nat} : Complement (Vector Byte n) := ⟨Vector.map (~~~ ·)⟩

/-! ## 2 TurboSHAKE -/

/-- 2.1: the range of the domain separation byte. -/
abbrev IsDomain (D : Byte) : Prop := 0x01 ≤ D ∧ D ≤ 0x7F

/-- 2.2. -/
def KP (state : Vector Byte 200) : Vector Byte 200 :=
  bytesOfBitsLsb (n := 200) (Fips202.KECCAK_p 1600 12 (first 1600 (bitsOfBytesLsb state)))

/-- Table 1, in bytes. -/
abbrev TurboSHAKE128.rate : Nat := 168
abbrev TurboSHAKE128.capacity : Nat := 32
abbrev TurboSHAKE256.rate : Nat := 136
abbrev TurboSHAKE256.capacity : Nat := 64

/-- 2.2: the padded input. `M'` is not empty. -/
def pad (rate : Nat) [NeZero rate] (M' : Bytes) (h : 0 < M'.length) : Bytes :=
  let P := M' ++ zeroBytes (-M'.length mod rate)
  let last := P.length - 1
  P.set last (P[last]'(by bound) ^^^ 0x80)

/-- 2.2: the squeezing phase. The recursion ends because each call owes `rate` fewer bytes. -/
def squeeze (rate : Nat) [NeZero rate] (h : rate ≤ 200) (state : Vector Byte 200) (L : Nat) : Vector Byte L :=
  if hL : L ≤ rate then first L state
  else (first rate state.toList ++ squeeze rate h (KP state) (L - rate)).cast (by omega)
termination_by L
decreasing_by have := NeZero.ne rate; omega

/-- 2.2: the steps of both instances. -/
def TurboSHAKE (rate capacity : Nat) [NeZero rate] (M : Bytes) (D : Byte) (L : Nat)
    (h : rate + capacity = 200) : Vector Byte L := Id.run do
  let M' := M ++ [D]
  let P := pad rate M' (by bound)
  let mut state := zeroBytes 200
  for i in List.finRange (P.length / rate) do
    state := KP (state ^^^ (block rate P i ++ zeroBytes capacity).cast h)
  return squeeze rate (by omega) state L

/-- 2.1, 2.2. -/
def TurboSHAKE128 (M : Bytes) (D : Byte := 0x1F) (L : Nat) (_ : IsDomain D := by decide) : Vector Byte L :=
  TurboSHAKE TurboSHAKE128.rate TurboSHAKE128.capacity M D L rfl

def TurboSHAKE256 (M : Bytes) (D : Byte := 0x1F) (L : Nat) (_ : IsDomain D := by decide) : Vector Byte L :=
  TurboSHAKE TurboSHAKE256.rate TurboSHAKE256.capacity M D L rfl

/-! ## 3 KangarooTwelve -/

/-- 3.3. -/
def length_encode (x : Nat) (h : x < 256 ^ 255 := by bound) : Bytes :=
  let n := (List.range 256).findIdx fun n => x < 256 ^ n
  have hn : n < (List.range 256).length := List.findIdx_lt_length_of_exists ⟨255, by simp, by simpa⟩
  have hx : x < 2 ^ (8 * n) := by simpa [Nat.pow_mul] using List.findIdx_getElem (w := hn)
  (bytesBE (BitVec.ofNatLT x hx)).toList ++ [BitVec.ofNatLT n (by simpa using hn)]

/-- The bound that the count of chunks needs. -/
theorem length_encode_le (x : Nat) (h : x < 256 ^ 255) : (length_encode x h).length ≤ 257 := by
  simpa [length_encode] using List.findIdx_le_length (xs := List.range 256)

/-- 3.3: the loop of the pseudocode and the lines after it. It ends because `x` falls. -/
def Pseudocode.loop (x : Nat) (S : Bytes) (h : S.length ≤ 255 ∧ x < 256 ^ (255 - S.length)) : Bytes :=
  if hx : x > 0 then
    loop (x / 256) ([BitVec.ofFin (x mod 256)] ++ S) (by
      have : 255 - S.length ≠ 0 := fun e => by simp [e] at h; omega
      have : 255 - S.length = 254 - S.length + 1 := by omega
      have := h.2; rw [‹255 - _ = _›, Nat.pow_succ] at this
      simp [show 255 - (S.length + 1) = 254 - S.length by omega]; omega)
  else S ++ [BitVec.ofNatLT S.length (by omega)]
termination_by x

/-- 3.3: the pseudocode version. -/
def Pseudocode.length_encode (x : Nat) (h : x < 256 ^ 255 := by bound) : Bytes :=
  loop x (zeroBytes 0) (by simpa)

/-- Table 2. -/
abbrev Domain.SingleNode : Byte := 0x07
abbrev Domain.IntermediateNode : Byte := 0x0B
abbrev Domain.FinalNode : Byte := 0x06

/-- 3.1: inputs short enough for both calls of `length_encode`. -/
abbrev Fits (M C : Bytes) : Prop := M.length + C.length < 256 ^ 255

/-- 3.2, for an inner function and a length of chaining values, the two things that 3.4 changes. -/
def KT (TurboSHAKE : (M : Bytes) → (D : Byte) → (L : Nat) → IsDomain D → Vector Byte L) (cv : Nat)
    (M C : Bytes) (L : Nat) (h : Fits M C) : Vector Byte L :=
  let S := M ++ C ++ length_encode C.length
  let n := ceilDiv S.length 8192
  have hn : 0 < n ∧ n - 1 < 256 ^ 255 := by
    have := length_encode_le C.length (by omega); simp +zetaDelta [ceilDiv, length_encode] at *; omega
  let chunk (i : Fin n) := slice S (8192 * i) (min (8192 * (i + 1)) S.length) (by
    have := i.isLt; simp +zetaDelta only [ceilDiv] at *; omega)
  let CV (i : Fin n) := TurboSHAKE (chunk i) Domain.IntermediateNode cv (by decide)
  if S.length ≤ 8192 then
    let FinalNode := S
    TurboSHAKE FinalNode Domain.SingleNode L (by decide)
  else
    let FinalNode := (chunk ⟨0, hn.1⟩).toList ++ [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    let FinalNode := FinalNode ++ (List.finRange (n - 1)).flatMap fun i : Fin (n - 1) => CV ⟨i + 1, by omega⟩
    let FinalNode := FinalNode ++ length_encode (n - 1) hn.2
    let FinalNode := FinalNode ++ [0xFF, 0xFF]
    TurboSHAKE FinalNode Domain.FinalNode L (by decide)

/-- 3.1, 3.2. -/
def KT128 (M : Bytes) (C : Bytes := []) (L : Nat) (h : Fits M C := by bound) : Vector Byte L :=
  KT @TurboSHAKE128 32 M C L h

/-- 3.4. -/
def KT256 (M : Bytes) (C : Bytes := []) (L : Nat) (h : Fits M C := by bound) : Vector Byte L :=
  KT @TurboSHAKE256 64 M C L h

/-! ## 4 Message authentication codes -/

/-- 4. -/
def HopMAC128 (Key M C : Bytes) (L : Nat) (h : Fits M C ∧ Key.length + 32 < 256 ^ 255 := by bound) :=
  KT128 Key (KT128 M C 32 h.1) L

def HopMAC256 (Key M C : Bytes) (L : Nat) (h : Fits M C ∧ Key.length + 64 < 256 ^ 255 := by bound) :=
  KT256 Key (KT256 M C 64 h.1) L

/-! ## 5 Test vectors -/

/-- 5: the pattern has the `0xFB` bytes from `00` to `FA`. -/
def ptn (n : Nat) : Vector Byte n := .ofFn fun i => .ofNat 8 (i mod 0xFB)

/-! ## 6 IANA considerations -/

/-- 6. -/
def k12_256 (M : Bytes) (h : Fits M [] := by bound) := KT128 M (L := 32) (h := h)
def k12_512 (M : Bytes) (h : Fits M [] := by bound) := KT256 M (L := 64) (h := h)

/-! ## A Pseudocode -/
namespace A

/-- A.1. -/
abbrev Lane := Vector Byte 8

def ROL64 (x : Lane) (y : Nat) : Lane := bytesLE ((BitVec.ofNat 64 (natOfBytesLE x)).rotateLeft y)

def RC : Vector Lane 12 := #v[
  #v[0x8B, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00],
  #v[0x8B, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x89, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x03, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x02, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x0A, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  #v[0x0A, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80],
  #v[0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80],
  #v[0x80, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x01, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00],
  #v[0x08, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80]]

/-- A.1: `lanes[x][y]`. -/
abbrev Lanes := Vector (Vector Lane 5) 5

/-- A.1: the lanes after `lanes[x][y] = v`. -/
def setLane (lanes : Lanes) (x y : Fin 5) (v : Lane) : Lanes := lanes.set x (lanes[x].set y v)

/-- A.1: the four parts of the loop over rounds. -/
def theta (lanes : Lanes) : Lanes := Id.run do
  let mut lanes := lanes
  let C : Vector Lane 5 := .ofFn fun x =>
    lanes[x][0] ^^^ lanes[x][1] ^^^ lanes[x][2] ^^^ lanes[x][3] ^^^ lanes[x][4]
  let D : Vector Lane 5 := .ofFn fun x => C[(x + 4) mod 5] ^^^ ROL64 C[(x + 1) mod 5] 1
  for y in List.finRange 5 do
    for x in List.finRange 5 do
      lanes := setLane lanes x y (lanes[x][y] ^^^ D[x])
  return lanes

def rhoPi (lanes : Lanes) : Lanes := Id.run do
  let mut lanes := lanes
  let mut (x, y) : Fin 5 × Fin 5 := (1, 0)
  let mut current := lanes[x][y]
  for t in List.finRange 24 do
    (x, y) := (y, (2 * x + 3 * y) mod 5)
    (current, lanes) := (lanes[x][y], setLane lanes x y (ROL64 current ((t.val + 1) * (t.val + 2) / 2)))
  return lanes

def chi (lanes : Lanes) : Lanes := Id.run do
  let mut lanes := lanes
  for y in List.finRange 5 do
    let T : Vector Lane 5 := .ofFn fun x => lanes[x][y]
    for x in List.finRange 5 do
      lanes := setLane lanes x y (T[x] ^^^ (~~~T[(x + 1) mod 5] &&& T[(x + 2) mod 5]))
  return lanes

def iota (lanes : Lanes) (round : Fin 12) : Lanes :=
  setLane lanes 0 0 (lanes[0][0] ^^^ RC[round])

/-- A.1. -/
def KP (state : Vector Byte 200) : Vector Byte 200 := Id.run do
  let mut lanes : Lanes := .ofFn fun x => .ofFn fun y =>
    (slice state (8 * (x + 5 * y)) (8 * (x + 5 * y) + 8)).cast (by omega)
  for round in List.finRange 12 do
    lanes := iota (chi (rhoPi (theta lanes))) round
  return (Vector.ofFn fun y : Fin 5 => (Vector.ofFn fun x : Fin 5 => lanes[x][y]).flatten).flatten

namespace TurboSHAKE128

/-- A.2: the first loop and the last block. The loop ends because `offset` grows. -/
def absorb (input : Bytes) (offset : Nat) (state : Vector Byte 200) (h : offset ≤ input.length) :
    Vector Byte 200 :=
  if hw : (offset : Int) < input.length - 168 then
    let state := state ^^^ (slice input offset (offset + 168) ++ zeroBytes 32).cast (by omega)
    absorb input (offset + 168) (KP state) (by omega)
  else
    let LastBlockLength := input.length - offset
    let state := state ^^^ (sliceFrom input offset ++ zeroBytes (200 - LastBlockLength)).cast (by omega)
    let state := state ^^^ (zeroBytes 167 ++ #v[(0x80 : Byte)] ++ zeroBytes 32)
    KP state
termination_by input.length - offset

/-- A.2: the second loop and the line after it. The loop ends because `outputByteLen` falls. -/
def squeeze {k : Nat} (output : Vector Byte k) (outputByteLen : Nat) (state : Vector Byte 200) :
    Vector Byte (k + outputByteLen) :=
  if hw : outputByteLen > 168 then
    (squeeze (output ++ slice state 0 168) (outputByteLen - 168) (KP state)).cast (by omega)
  else output ++ slice state 0 outputByteLen
termination_by outputByteLen
decreasing_by omega

end TurboSHAKE128

/-- A.2. -/
def TurboSHAKE128 (message : Bytes) (separationByte : Byte) (outputByteLen : Nat) : Vector Byte outputByteLen :=
  let input := message ++ [separationByte]
  let state := TurboSHAKE128.absorb input 0 (zeroBytes 200) (by omega)
  (TurboSHAKE128.squeeze (zeroBytes 0) outputByteLen state).cast (by omega)

namespace TurboSHAKE256

/-- A.3, as in A.2. -/
def absorb (input : Bytes) (offset : Nat) (state : Vector Byte 200) (h : offset ≤ input.length) :
    Vector Byte 200 :=
  if hw : (offset : Int) < input.length - 136 then
    let state := state ^^^ (slice input offset (offset + 136) ++ zeroBytes 64).cast (by omega)
    absorb input (offset + 136) (KP state) (by omega)
  else
    let LastBlockLength := input.length - offset
    let state := state ^^^ (sliceFrom input offset ++ zeroBytes (200 - LastBlockLength)).cast (by omega)
    let state := state ^^^ (zeroBytes 135 ++ #v[(0x80 : Byte)] ++ zeroBytes 64)
    KP state
termination_by input.length - offset

def squeeze {k : Nat} (output : Vector Byte k) (outputByteLen : Nat) (state : Vector Byte 200) :
    Vector Byte (k + outputByteLen) :=
  if hw : outputByteLen > 136 then
    (squeeze (output ++ slice state 0 136) (outputByteLen - 136) (KP state)).cast (by omega)
  else output ++ slice state 0 outputByteLen
termination_by outputByteLen
decreasing_by omega

end TurboSHAKE256

/-- A.3. -/
def TurboSHAKE256 (message : Bytes) (separationByte : Byte) (outputByteLen : Nat) : Vector Byte outputByteLen :=
  let input := message ++ [separationByte]
  let state := TurboSHAKE256.absorb input 0 (zeroBytes 200) (by omega)
  (TurboSHAKE256.squeeze (zeroBytes 0) outputByteLen state).cast (by omega)

/-- A.4: the loop and the line after it. The loop ends because `offset` grows. -/
def KT128.hop (S FinalNode : Bytes) (offset numBlock : Nat)
    (h : numBlock + 8192 ≤ offset ∧ offset ≤ S.length ∧ S.length < 256 ^ 255 + 8192) : Bytes :=
  if hw : offset < S.length then
    let blockSize := min (S.length - offset) 8192
    let CV := TurboSHAKE128 (slice S offset (offset + blockSize)) 0x0B 32
    hop S (FinalNode ++ CV) (offset + blockSize) (numBlock + 1) (by omega)
  else FinalNode ++ length_encode numBlock ++ [0xFF, 0xFF]
termination_by S.length - offset

/-- A.4. -/
def KT128 (inputMessage customString : Bytes) (outputByteLen : Nat)
    (h : Fits inputMessage customString := by bound) : Vector Byte outputByteLen :=
  let S := inputMessage ++ customString
  let S := S ++ length_encode customString.length
  if hS : S.length ≤ 8192 then TurboSHAKE128 S 0x07 outputByteLen
  else
    let FinalNode := slice S 0 8192 ++ #v[(0x03 : Byte)] ++ zeroBytes 7
    let FinalNode := KT128.hop S FinalNode 8192 0 (by
      have := length_encode_le customString.length (by omega)
      refine ⟨by omega, by omega, ?_⟩; simp +zetaDelta; omega)
    TurboSHAKE128 FinalNode 0x06 outputByteLen

/-- A.5, as in A.4. -/
def KT256.hop (S FinalNode : Bytes) (offset numBlock : Nat)
    (h : numBlock + 8192 ≤ offset ∧ offset ≤ S.length ∧ S.length < 256 ^ 255 + 8192) : Bytes :=
  if hw : offset < S.length then
    let blockSize := min (S.length - offset) 8192
    let CV := TurboSHAKE256 (slice S offset (offset + blockSize)) 0x0B 64
    hop S (FinalNode ++ CV) (offset + blockSize) (numBlock + 1) (by omega)
  else FinalNode ++ length_encode numBlock ++ [0xFF, 0xFF]
termination_by S.length - offset

/-- A.5. -/
def KT256 (inputMessage customString : Bytes) (outputByteLen : Nat)
    (h : Fits inputMessage customString := by bound) : Vector Byte outputByteLen :=
  let S := inputMessage ++ customString
  let S := S ++ length_encode customString.length
  if hS : S.length ≤ 8192 then TurboSHAKE256 S 0x07 outputByteLen
  else
    let FinalNode := slice S 0 8192 ++ #v[(0x03 : Byte)] ++ zeroBytes 7
    let FinalNode := KT256.hop S FinalNode 8192 0 (by
      have := length_encode_le customString.length (by omega)
      refine ⟨by omega, by omega, ?_⟩; simp +zetaDelta; omega)
    TurboSHAKE256 FinalNode 0x06 outputByteLen

end A
end Standards.Rfc9861Second

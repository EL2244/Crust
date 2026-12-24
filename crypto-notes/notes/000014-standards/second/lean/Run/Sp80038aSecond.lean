import Run.Modes
import Standards.Sp80038aSecond

/-! Strings may be given as bits or as bytes, and a result has the form of the last string among the arguments.
The cipher is AES if it is given as a key. An odd number `a` stands for a cipher on blocks as long as the IV, and
its inverse modulo `2^b` for the inverse cipher. A part of a block is given as a mask. An operation outside the domain
of a definition gives `fail`. Each name begins with `second.`. -/
namespace Run.Sp80038aSecond
open Standards Standards.Sp80038aSecond
open Run.Modes (bits like aes aesInverse)

def affine {b : Nat} (a c : Int) (X : Block b) : Block b :=
  bitsMsb (.ofInt b a * .ofNat b (natOfBitsMsb X) + .ofInt b c)

def forward (b : Nat) : Value → Option (Block b → Block b)
  | .bytes key => if h : b = 128 then h ▸ aes key else none
  | .int a => some fun X => affine a 1 (affine a 1 X).reverse
  | _ => none

def inverse (b : Nat) : Value → Option (Block b → Block b)
  | .bytes key => if h : b = 128 then h ▸ aesInverse key else none
  | .int a => some fun X => affine a (-a) (affine a (-a) X).reverse
  | _ => none

def pieces (s : Nat) (X : Bits) : Option (Vector (Vector Bool s) (X.length / s)) :=
  if s ∣ X.length then some (.ofFn (block s X)) else none

def cbc (name : String) (cipher : (b : Nat) → Value → Option (Block b → Block b))
    (f : {b n : Nat} → (Block b → Block b) → Block b → Vector (Block b) n → 1 ≤ n → Vector (Block b) n) : Op :=
  (name, fun
    | [k, iv, x] => do
      let IV ← bits iv
      let X ← bits x
      if h : _ then some [← like x (f (← cipher _ k) (← vector? IV.length IV) (← pieces _ X) h).flatten]
      else some [.fail]
    | _ => none)

def cfb (name : String) (f : {b s n : Nat} → (Block b → Block b) → Block b → Vector (Segment s) n →
    (1 ≤ n ∧ 1 ≤ s ∧ s ≤ b) → Vector (Segment s) n) : Op :=
  (name, fun
    | [k, .int (.ofNat s), iv, x] => do
      let (IV, X) := (← bits iv, ← bits x)
      if h : _ then some [← like x (f (← forward _ k) (← vector? IV.length IV) (← pieces s X) h).flatten]
      else some [.fail]
    | _ => none)

/-- The part with the given positions, if there are any and they increase. -/
def part (b : Nat) (positions : List Nat) : Option (Part b positions.length) := do
  let position ← vector? _ (← positions.mapM fun p => if h : p < b then some (⟨p, h⟩ : Fin b) else none)
  if h : _ then if h' : _ then some ⟨position, h, h'⟩ else none else none

def mask (M : Bits) : Option ((m : Nat) × Part M.length m) := do
  some ⟨_, ← part _ ((List.range M.length).filter (M.getD · 0))⟩

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) [
  cbc "CBC-Encrypt" forward @CBC_Encrypt, cbc "CBC-Decrypt" inverse @CBC_Decrypt,
  cfb "CFB-Encrypt" @CFB_Encrypt, cfb "CFB-Decrypt" @CFB_Decrypt,
  ("increment", fun
    | [x] => do let X ← bits x; some [← like x (increment (← vector? X.length X))]
    | _ => none),
  -- Whether the positions form a part of a block of b bits.
  ("part", fun
    | .int (.ofNat b) :: ps => do
      let ps ← ps.mapM fun | .int (.ofNat p) => some p | _ => none
      some [.bits [(part b ps).isSome]]
    | _ => none),
  ("least", fun
    | [.int (.ofNat b), .int (.ofNat m)] =>
      if h : _ then some ((Part.least (b := b) m h).position.toList.map fun p : Fin b => .int p) else some [.fail]
    | _ => none),
  ("counters", fun
    | [M, .int (.ofNat n), T₁] => do
      let ⟨_, part⟩ ← mask (← bits M)
      if h : _ then (counters part.increment (← vector? _ (← bits T₁)) n h).toList.mapM fun T : Block _ => like T₁ T
      else some [.fail]
    | _ => none),
  ("nextInitial", fun
    | M :: T => do
      let ⟨_, part⟩ ← mask (← bits M)
      let T ← vector? T.length (← T.mapM fun t => do vector? _ (← bits t))
      if h : _ then some [← like M (nextInitial part T h)] else some [.fail]
    | _ => none),
  ("nonceCounters", fun
    | [.int (.ofNat b), .int (.ofNat n), N] => do
      if h : _ then (nonceCounters (b := b) (← vector? _ (← bits N)) n h).toList.mapM fun T : Block b => like N T else some [.fail]
    | _ => none),
  -- The sum of a plaintext of len bits and its CTR ciphertext, when the m least significant bits are incremented.
  ("keystream", fun
    | [k, .int (.ofNat m), .int (.ofNat len), T₁] => do
      if h : _ ∧ _ then
        let T := counters (Part.least m h.1).increment (← vector? 128 (← bits T₁)) (ceilDiv len 128) h.2
        some [.bits ((T.map (← forward _ k)).flatten.toList.take len)]
      else none
    | _ => none)]

end Run.Sp80038aSecond

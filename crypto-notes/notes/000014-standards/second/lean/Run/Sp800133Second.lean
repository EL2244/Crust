import Run.Fips198
import Standards.Sp800133Second

/-! Strings are given as bits, and a salt as bytes. A proposition gives a bit. -/
namespace Run.Sp800133Second
open Standards Standards.Fips180 Standards.Fips202 Standards.Sp800133Second

def string (x : Bits) : BitString := ⟨x.length, number (first x.length x)⟩
def out {n : Nat} (x : BitVec n) : Value := .bits (bitsMsb x)
def holds (p : Prop) [Decidable p] : Value := .bits [decide p]
def sized (n : Nat) (x : Bits) : Option (BitVec n) := number <$> vector? n x
def nats (n : Nat) (x : List Value) : Option (Vector Nat n) := do
  vector? n (← x.mapM fun | .int (.ofNat i) => some i | _ => none)
def strings (n : Nat) (x : List Value) : Option (Vector BitString n) := do
  vector? n (← x.mapM fun | .bits x => some (string x) | _ => none)

/-- The keys and then the data. -/
def combine {n m : Nat} (M : Method n m) (kLen : Nat) (items : List Value) : Option (List Value) := do
  let (K, D) := (← strings n (items.take n), ← strings m (items.drop n))
  some [if h : _ then out (M.combine K D kLen h) else .fail]

def family (name : String) (f : HashFunction) : List Op := [
  ("hashedV-" ++ name, fun
    | [.bits V', .int (.ofNat bLen)] => some [if h : _ then out (hashedV f (string V') bLen h) else .fail]
    | _ => none),
  ("extract-" ++ name, fun
    | .int (.ofNat kLen) :: .bytes salt :: .int (.ofNat n) :: .int (.ofNat m) :: items =>
      combine (.extract (n := n) (m := m) f salt) kLen items
    | _ => none),
  ("extract-ordered-" ++ name, fun
    | .int (.ofNat kLen) :: .bytes salt :: .int (.ofNat n) :: .int (.ofNat m) :: rest => do
      let order ← (← nats (n + m) (rest.take (n + m))).mapM fun i => if h : i < n + m then some (Fin.mk i h) else none
      combine (.extract f salt order) kLen (rest.drop (n + m))
    | _ => none)]

def ops : List Op :=
  family "SHA-1" ⟨64, 20, bitsMsb, @SHA1⟩ ++ family "SHA-224" ⟨64, 28, bitsMsb, @SHA224⟩ ++
  family "SHA-256" ⟨64, 32, bitsMsb, @SHA256⟩ ++ family "SHA-384" ⟨128, 48, bitsMsb, @SHA384⟩ ++
  family "SHA-512" ⟨128, 64, bitsMsb, @SHA512⟩ ++ family "SHA-512/224" ⟨128, 28, bitsMsb, @SHA512_224⟩ ++
  family "SHA-512/256" ⟨128, 32, bitsMsb, @SHA512_256⟩ ++
  family "SHA3-224" ⟨SHA3_224.B, 28, bitsLsb, fun M _ => SHA3_224 M⟩ ++
  family "SHA3-256" ⟨SHA3_256.B, 32, bitsLsb, fun M _ => SHA3_256 M⟩ ++
  family "SHA3-384" ⟨SHA3_384.B, 48, bitsLsb, fun M _ => SHA3_384 M⟩ ++
  family "SHA3-512" ⟨SHA3_512.B, 64, bitsLsb, fun M _ => SHA3_512 M⟩ ++
  family "small-8-3" ⟨8, 3, bitsMsb, @Fips198.small 8 3⟩ ++ family "small-8-9" ⟨8, 9, bitsMsb, @Fips198.small 8 9⟩ ++
  family "small-6-2" ⟨6, 2, bitsMsb, @Fips198.small 6 2⟩ ++ [
  ("concatenate", fun
    | .int (.ofNat kLen) :: .int (.ofNat n) :: .int (.ofNat m) :: items =>
      combine (.concatenate (n := n) (m := m)) kLen items
    | _ => none),
  ("xor", fun
    | .int (.ofNat kLen) :: .int (.ofNat n) :: .int (.ofNat m) :: items => combine (.xor (n := n) (m := m)) kLen items
    | _ => none),
  ("T", fun
    | [.bits x, .int (.ofNat l)] => some [if h : _ then out (T (string x).value l h) else .fail]
    | _ => none),
  ("B", fun
    | [.bits U, .bits V] => do
      let (U, V) := (← sized V.length U, (string V).value)
      some [out (← B (some U) V), out (← directKey (some U) V)]
    | [.fail, .bits V] => some [(B none (string V).value).elim .fail out, (directKey none (string V).value).elim .fail out]
    | _ => none),
  -- Two draws with their values of V, and then the generator fails.
  ("randomValues", fun
    | [.bytes U₀, .bits V₀, .bytes U₁, .bits V₁] => do
      let n := U₀.length
      let (V₀, V₁) := (← sized (8 * n) V₀, ← sized (8 * n) V₁)
      let b := randomValues (fun j => do vector? n (← [U₀, U₁][j]?)) fun j => if j = 0 then V₀ else V₁
      some ([0, 1, 2].map fun j => (b j).elim .fail (.bytes ·))
    | _ => none),
  ("history", fun
    | .int (.ofNat required) :: .int (.ofNat a) :: .int (.ofNat g) :: handling => do
      let k : KeyHistory := ⟨a, g, ← nats handling.length handling⟩
      some [.int k.ss_K, holds (k.Supports required)]
    | _ => none),
  ("uses", fun
    | [.int (.ofNat s), .int (.ofNat bLen)] =>
      some [holds ((Use.AES_key s).Allows bLen), holds ((Use.RSA_seed s).Allows bLen)]
    | _ => none),
  ("generator", fun
    | [.int (.ofNat s), .int (.ofNat e), .int (.ofNat required), .int (.ofNat bLen)] =>
      let g : Generator := ⟨s, e⟩
      some [holds (g.StrongEnough required), holds (g.SeededFor bLen)]
    | _ => none),
  ("password", fun
    | [.int (.ofNat s)] => some [holds (Password.chosen.Bounds s)]
    | [.int (.ofNat a), .int (.ofNat b), .int (.ofNat s)] => some [holds ((Password.generated a b).Bounds s)]
    | _ => none),
  -- The targets, the strength of HMAC, and the strengths and min-entropies of the keys. The three methods, then 3g.
  ("suffices", fun
    | .int (.ofNat s) :: .int (.ofNat e) :: .int (.ofNat hmac) :: .int (.ofNat n) :: rest => do
      let A : Assessment Nat n := ⟨← nats n (rest.take n), ← nats n (rest.drop n), hmac⟩
      some (([.concatenate, .xor, .extract ⟨64, 32, bitsMsb, @SHA256⟩ []].map fun M : Method n 0 =>
        holds (M.Suffices A s e)) ++ [holds (A.Twice e)])
    | _ => none)]

end Run.Sp800133Second

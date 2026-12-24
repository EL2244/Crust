import Run.Curve
import Run.Rfc2104
import Standards.Domain
import Standards.Rfc6979Second

/-! Each signing operation takes the key parameters, `x` and the message, and gives the public key, `k`, `r` and `s`. -/
namespace Run.Rfc6979Second
open Standards Standards.Rfc6979Second Run.Curve Run.Field

/-- Addition does not depend on the coefficient `b`. -/
def binary {m : Nat} {r : BitVec m} (a x y : GF2 m r) : ECDSA (Option (GF2 m r × GF2 m r)) :=
  ⟨BinaryWeierstrass.mul ⟨a, 1⟩, Option.map (·.1.val), some (x, y)⟩

def prime {p : Nat} [NeZero p] (a b x y : Nat) : ECDSA (Option (GF p × GF p)) :=
  ⟨Weierstrass.mul ⟨.ofNat p a, .ofNat p b⟩, Option.map (·.1.val), some (.ofNat p x, .ofNat p y)⟩

def signature (q : Nat) [NeZero q] (H : Hash) (r : GF q → Option (GF q)) (x : GF q) (m : Bytes) : Option (List Value) :=
  if h : _ then do
    let k ← generateK q H r x m [] h
    let (r, s) ← sign q H r x m h
    some [elem k.val, elem r, elem s]
  else some [.fail]

def ops : List Op :=
  Rfc2104.family "DSA" (fun H => fun
    | [.int (.ofNat (p + 1)), .int (.ofNat (q + 1)), .int (.ofNat g), .int (.ofNat x), .bytes m] => do
      let D : DSA := ⟨p + 1, ← GF.ofNat? _ g⟩
      let x ← GF.ofNat? (q + 1) x
      some (elem (D.publicKey _ x) :: (← signature _ H (D.r _) x m))
    | _ => none) ++
  Rfc2104.family "prime" (fun H => fun
    | [.int (.ofNat (p + 1)), .int (.ofNat a), .int (.ofNat b), .int (.ofNat u), .int (.ofNat v), .int (.ofNat (q + 1)),
        .int (.ofNat x), .bytes m] => do
      let E := prime (p := p + 1) a b u v
      let x ← GF.ofNat? (q + 1) x
      some (point (E.publicKey _ x) ++ (← signature _ H (E.r _) x m))
    | _ => none) ++
  Rfc2104.family "binary" (fun H => fun
    | [.int (.ofNat f), .int (.ofNat a), .int (.ofNat u), .int (.ofNat v), .int (.ofNat (q + 1)), .int (.ofNat x),
        .bytes m] => do
      let r := BitVec.ofNat f.log2 f
      let E := binary (← GF2.ofNat? r a) (← GF2.ofNat? r u) (← GF2.ofNat? r v)
      let x ← GF.ofNat? (q + 1) x
      let (Ux, Uy) ← E.publicKey _ x
      some (.int Ux.val :: .int Uy.val :: (← signature _ H (E.r _) x m))
    | _ => none) ++
  -- The value of k with additional data, in the group where r is 1.
  Rfc2104.family "additional" (fun H => fun
    | [.int (.ofNat (q + 1)), .int (.ofNat x), .bytes m, .bytes k'] => do
      if h : _ then some [elem (← generateK (q + 1) H (fun _ => some 1) (← GF.ofNat? _ x) m k' h).val] else some [.fail]
    | _ => none) ++ [
  -- The value of k by 3.3, with the n-th of SHA-1, SHA-224, SHA-256, SHA-384 and SHA-512. The value of r is given.
  ("alternate", fun
    | [.int (.ofNat n), .int (.ofNat (q + 1)), .int (.ofNat r), .int (.ofNat x), .bytes h1] => do
      let H ← [Sp80090a.SHA1, Sp80090a.SHA224, Sp80090a.SHA256, Sp80090a.SHA384, Sp80090a.SHA512][n]?
      let f := GF.ofNat (q + 1)
      if h : _ then some [elem (← Alternate.generateK _ H (fun _ => some (f r)) (f x) (bitsOfBytesMsb h1) h).val] else none
    | _ => none),
  ("conversions", fun
    | [.int (.ofNat (q + 1)), .bits b] =>
      some [.int (qlen (q + 1)), .int (rlen (q + 1)), .int (bits2int (q + 1) b), .int (bits2int' (q + 1) b),
        .bytes (bits2octets (q + 1) b)]
    | _ => none),
  -- The values of r, x and k are given.
  ("signWith", fun
    | [.int (.ofNat (q + 1)), .int (.ofNat r), .int (.ofNat x), .bits h1, .int (.ofNat k)] =>
      let f := GF.ofNat (q + 1)
      some ((signWith _ (fun _ => some (f r)) (f x) h1 (f k)).elim [.fail] pair)
    | _ => none)]

end Run.Rfc6979Second

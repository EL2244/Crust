import Validator.ValidatorParts.Words
/-! Coins from blocks 1-511 of an answer, and the test of plain coins. -/
namespace ByteValidator
def ansOf (y : Str) : Ans := fun i => ⟨(y.drop (64 * (i.1 - 1)) ++ zero 64).take 64, by simp [zero]⟩
def placesS (y : Str) : List Nat := places (ansOf y)
/-- Coefficients on powers of X: of a product, of s^k, of Σ a_(o+i) X_i over i < 2^k. -/
def cvAt (a b : V) (n : Nat) : F := sum (n + 1) fun i => a.getD i 0 * b.getD (n - i) 0
def sV : Nat → V
  | 0 => #[0, 1]
  | k + 1 => let s := sV k; tab (2 ^ (k + 1) + 1) fun n => cvAt s s n + s.getD n 0
def monoV (a : Nat → F) : Nat → Nat → V
  | 0, o => #[a o]
  | k + 1, o => let l := monoV a k o; let h := monoV a k (o + 2 ^ k); let s := sV k; tab (2 ^ (k + 1)) fun n => l.getD n 0 + cvAt s h n
/-- Euclid on lists, highest coefficient first. -/
def subL (c : F) : List F → List F → List F
  | u :: a, v :: b => (v + c * u) :: subL c a b
  | _, b => b
def gcdL : Nat → List F → List F → List F
  | f + 1, x :: a, b => if x = 0 then gcdL f a b else if b.length ≤ a.length then gcdL f b (x :: a) else gcdL f (x :: a) (subL (b.headD 0 * x⁻¹) a b.tail)
  | _, _, b => b
def copr (M S : V) : Bool := let m := monoV (fun i => if i < 640 then M[i]! else if i = 640 then 1 else 0) 10 0
  let s := monoV (fun i => if i < 384 then 0 else S[i - 384]!) 10 0; let p := tab 641 fun n => m[n]! + cvAt m s (n + 1024)
  (((List.range 8).foldr (fun l g => gcdL 2600 g ((List.range 641).map fun n => sy (phiInv (KA[l]! * p[640 - n]!)).toNat)) []).dropWhile (· = 0)).length = 1
def noRoot (M : V) : Bool := (List.range 65536).all fun p => let X := Xt (wt p) 1 10; X[640]! + dot M X 640 != 0
namespace Tables
variable (T : Tables) (cs : List Str)
def coS : Str := cs.zipIdx.flatMap fun z => (T.coin z.2 (ansOf z.1)).getD []
/-- The last coin parses; M has no root; the coordinates are coprime. -/
def plain : Bool := let i := cs.length - 1; let a := ansOf cs[i]!; let M := kws ((ansOf cs[0]!).out 20480 1) 640
  (T.coin i a).isSome && (i != 0 || noRoot M) && (i != 5 || copr M (kws (a.out 10240 8) 640))
end Tables
end ByteValidator

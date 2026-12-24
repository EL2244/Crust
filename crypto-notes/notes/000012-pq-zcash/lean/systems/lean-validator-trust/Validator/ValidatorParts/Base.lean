import Validator.ValidatorParts.Fast
/-! Field helpers. Arrays are read by a[i]! (0 past the end). -/
namespace ByteValidator
namespace F
instance : Neg F := ⟨id⟩
/-- a^(2^n) -/
def frob (a : F) : Nat → F
  | 0 => a
  | n + 1 => frob (a * a) n
def invGo : Nat → F → F → F
  | 0, _, r => r
  | n + 1, s, r => let s := s * s; invGo n s (r * s)
instance : Inv F := ⟨fun a => invGo 127 a 1⟩
def ofNat (n : Nat) : F := ⟨.ofNat n, .ofNat (n >>> 64)⟩
def toNat (a : F) : Nat := a.lo.toNat + 2 ^ 64 * a.hi.toNat
/-- x^i -/
def xb (i : Nat) : F := ofNat (2 ^ i)
def ofBool (b : Bool) : F := if b then 1 else 0
def bytes (a : F) : Str := le 8 a.lo.toNat ++ le 8 a.hi.toNat
def bytesF (a : F) : Str := Fast.le8 8 a.lo ++ Fast.le8 8 a.hi
@[csimp] theorem bytes_fast : @bytes = @bytesF := by funext a; simp only [bytes, bytesF, Fast.le8_eq]
/-- a^n -/
def pow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => pow a n * a
end F
abbrev V := Array F
/-- Σ_(i<n) f i, Π_(i<n) f i, the array of f 0 .. f (n-1). -/
@[inline] def sum (n : Nat) (f : Nat → F) : F := n.fold (fun i _ s => s + f i) 0
@[inline] def prod (n : Nat) (f : Nat → F) : F := n.fold (fun i _ s => s * f i) 1
@[inline] def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := Array.ofFn (n := n) fun i => f i
/-- Σ_(i<n) a_(i+o) b_(i+p) -/
def dotAt (a : V) (o : Nat) (b : V) (p n : Nat) : F := sum n fun i => a[o + i]! * b[p + i]!
def dot (a b : V) (n : Nat) : F := sum n fun i => a[i]! * b[i]!
/-- Entry i < 2^n is c Π_(b<n) (q b if bit b of i, else p b). -/
def tens (p q : Nat → F) (c : F) : Nat → V
  | 0 => #[c]
  | n + 1 => let e := tens p q c n; let x := p n; let y := q n; e.map (· * x) ++ e.map (· * y)
/-- The same with p = 1, and with p = 1 + q. -/
def pwt (q : Nat → F) (c : F) : Nat → V
  | 0 => #[c]
  | n + 1 => let e := pwt q c n; let y := q n; e ++ e.map (· * y)
def eqt (q : Nat → F) (c : F) : Nat → V
  | 0 => #[c]
  | n + 1 => let e := eqt q c n; let y := q n; let t := e.map (· * y); e.zipWith (· + ·) t ++ t
/-- s^n(x), s(x) = x^2 + x; X_j(x) = Π s^b(x) over the bits b of j; the table c X_j(x), j < 2^n. -/
def sb (x : F) : Nat → F
  | 0 => x
  | n + 1 => let y := sb x n; y * y + y
def Xt (x c : F) (n : Nat) : V := let s := tab n (sb x); pwt (s[·]!) c n
/-- The F2-linear map with x^i ↦ im_i, on the low n bits. -/
def linN (im : V) (n : Nat) (a : F) : F := sum n fun i => if a.bit i then im[i]! else 0
def linMap (im : V) (a : F) : F := linN im 128 a
/-- Σ c_i over the bits of q. -/
def span (c : V) (n q : Nat) : F := sum n fun i => if q.testBit i then c[i]! else 0
/-- Inverses of all entries (all nonzero). -/
def binv (a : V) : V := a.map (·⁻¹)
/-- The first n 16-byte words of a string. -/
def wordsGo : Nat → Str → V → V
  | 0, _, o => o
  | n + 1, s, o => wordsGo n (s.drop 16) (o.push (F.word s 0))
def words (s : Str) (n : Nat) : V := wordsGo n s #[]
/-- least k with n ≤ 2^k -/
def lg (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
end ByteValidator

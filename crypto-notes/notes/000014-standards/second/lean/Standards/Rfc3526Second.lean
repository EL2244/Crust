import Standards.Field

/-!
# RFC 3526, More MODP Diffie-Hellman Groups for IKE (May 2003), second text

Each prime is computed from its formula, and the printed hexadecimal values serve as test vectors. The digits of π
come from `π / 4 = 2 arctan (1 / 3) + arctan (1 / 7)`. `Theorems/Rfc3526Second` states the formulas with the real
number π.
-/
namespace Standards.Rfc3526Second

/-- 2: `u / (2n + 1) - u / (x² (2n + 3)) + u / (x⁴ (2n + 5)) - …`, each term rounded down. For `u = s / x` and
`n = 0` this approximates `s arctan (1 / x)`. The terms are zero once `u` is used up. -/
def arctanSeries (x u n : Nat) (h : 2 ≤ x := by decide) : Int :=
  if u = 0 then 0 else (u / (2 * n + 1) : Nat) - arctanSeries x (u / (x * x)) (n + 1) h
termination_by u
decreasing_by exact Nat.div_lt_self (by omega) (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul h h))

/-- 2: an approximation of `s π`. -/
def piTimes (s : Nat) : Int := 8 * arctanSeries 3 (s / 3) 0 + 4 * arctanSeries 7 (s / 7) 0

/-- 2: `[2^k pi]`, from 64 more bits than are kept. -/
def floorPi (k : Nat) : Int := piTimes (2 ^ (k + 64)) / 2 ^ 64

/-- 2: what distinguishes the groups, where the prime has `b = k + 130` bits. -/
structure Group where
  id : Nat
  k : Nat
  offset : Nat
  deriving DecidableEq

def Group.b (G : Group) : Nat := G.k + 130

/-- 2: the formula that sections 2 to 7 share. -/
def Group.prime (G : Group) : Nat :=
  (2 ^ (G.k + 130) - 2 ^ (G.k + 66) - 1 + 2 ^ 64 * (floorPi G.k + G.offset) : Int).natAbs

def generator : Nat := 2

/-- 2. -/
def modp1536 : Group := ⟨5, 1406, 741804⟩
/-- 3. -/
def modp2048 : Group := ⟨14, 1918, 124476⟩
/-- 4. -/
def modp3072 : Group := ⟨15, 2942, 1690314⟩
/-- 5. -/
def modp4096 : Group := ⟨16, 3966, 240904⟩
/-- 6. -/
def modp6144 : Group := ⟨17, 6014, 929484⟩
/-- 7. -/
def modp8192 : Group := ⟨18, 8062, 4743158⟩

/-- 8: the two estimates of strength in bits. -/
def estimates : List (Group × Nat × Nat) :=
  [(modp1536, 90, 120), (modp2048, 110, 160), (modp3072, 130, 210), (modp4096, 150, 240), (modp6144, 170, 270),
   (modp8192, 190, 310)]

/-- 8: the columns “exponent size”, which give where the sizes begin. -/
def exponentSize (strength : Nat) : Nat := 2 * strength

/-- 9: the groups that this document numbers. -/
def groups : List Group := estimates.map (·.1)

end Standards.Rfc3526Second

import Standards.Fips202.Fast
import Standards.Rfc2104
import Standards.Rfc8017
import Standards.Sp800186

/-!
# FIPS 186-5, a second text

The processes of the standard are given by what they compute. A loop is a sequence of trials in closed form and the
first trial that decides. A seed is a position in the sequence of hash values that follows it. Each random draw is
an argument, numbered by the trial that makes it. `Theorems.Fips186Second` states the results in the terms of Mathlib
and proves them equal to those of `Standards.Fips186`.
-/
namespace Standards.Fips186Second
open Rfc8017 (MGF PublicKey PrivateKey DigestInfo)
open Sp800186 (EdwardsDomain)

variable {α β : Type}

/-! ## First trials -/

/-- The least number with a property that some number has. -/
def least (P : Nat → Prop) [DecidablePred P] (h : ∃ n, P n) (i : Nat := 0) (below : ∀ j < i, ¬P j := by omega) : Nat :=
  if hi : P i then i else least P h (i + 1) fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact below j hj
    · exact hi
termination_by h.choose - i
decreasing_by
  have : ¬h.choose < i := fun l => below _ l h.choose_spec
  have : h.choose ≠ i := fun e => hi (e ▸ h.choose_spec)
  omega

theorem least_spec {P : Nat → Prop} [DecidablePred P] {h i below} :
    P (least P h i below) ∧ ∀ j < least P h i below, ¬P j := by
  fun_induction least P h i below with
  | case1 i below hi => exact ⟨hi, below⟩
  | case2 i below hi ih => exact ih

/-- The result of the first trial that has one. A trial gives `some none` if it leaves the question open, and `none`
if it never ends. -/
def search (trial : Nat → IfEnds (Option α)) (i : Nat := 0) : IfEnds α :=
  match trial i with
  | none => none
  | some (some a) => some a
  | some none => search trial (i + 1)
partial_fixpoint

/-- How many numbers below `i` have the property. -/
def count (P : Nat → Bool) (i : Nat) : Nat := (List.range i).countP P

/-- The state after `k` steps. -/
def after (step : α → α) (start : α) : Nat → α
  | 0 => start
  | k + 1 => step (after step start k)

/-! ## 2.3 Symbols -/

/-- 2.3, B.2.1. -/
def len (a : Nat) : Nat := least (a < 2 ^ ·) ⟨a, Nat.lt_two_pow_self⟩

theorem lt_len (a : Nat) : a < 2 ^ len a := (least_spec (P := (a < 2 ^ ·))).1

/-- 6.4: `⌈log₂ n⌉`. -/
def ceilLog (n : Nat) : Nat := least (n ≤ 2 ^ ·) ⟨n, Nat.le_of_lt Nat.lt_two_pow_self⟩

/-- `x ^ k mod n`. -/
def power (x k n : Nat) : Nat := iterate (· * · % n) (1 % n) (x % n) k

/-- The interval `[1, n - 1]`. -/
def Scalar (n : Nat) := {x : Nat // 0 < x ∧ x < n}

def scalar? (n : Nat) (x : Int) : Option (Scalar n) :=
  if h : 0 < x ∧ x < n then some ⟨x.toNat, by omega⟩ else none

/-! ## B.1, B.2 Inverses and conversions -/

/-- B.1, for `z < a` without a common divisor. If `a w = 1 + k z`, then `z (a - k) ≡ 1` modulo `a`. -/
def reciprocal (z a : Nat) : Nat :=
  if z ≤ 1 then z else a - (a * reciprocal (a % z) z - 1) / z
termination_by z
decreasing_by exact Nat.mod_lt _ (by omega)

/-- B.1. -/
def inverse (z a : Int) : Option Nat :=
  if 0 < z ∧ z < a ∧ Int.gcd z a = 1 then some (reciprocal z.toNat a.toNat) else none

/-- B.2.1. -/
def integer (b : Bits) : Nat := (b.reverse.zipIdx.map fun (x, i) => 2 ^ i * x.toNat).sum

/-- B.2.2. -/
def bitString (n C : Nat) (_h : C < 2 ^ n := by bound) : Vector Bool n :=
  .ofFn fun i => C / 2 ^ (n - 1 - i) % 2 = 1

/-- B.2.3. -/
def octetString (L C : Nat) (_h : C < 256 ^ L := by bound) : Vector Byte L :=
  .ofFn fun i => .ofNat 8 (C / 256 ^ (L - 1 - i))

/-- The number that the leftmost `k` bits represent, or all bits if there are fewer. -/
def leftmost (k : Nat) (b : Bits) : Nat := integer b / 2 ^ (b.length - k)

/-- The number of octets for the integers up to `N`. -/
abbrev octets (N : Nat) : Nat := ceilDiv (len N) 8

theorem lt_octets {C N : Nat} (h : C ≤ N) : C < 256 ^ octets N :=
  calc C < 2 ^ len N := Nat.lt_of_le_of_lt h (lt_len N)
    _ ≤ 2 ^ (8 * octets N) := Nat.pow_le_pow_right (by omega) (by have := le_ceilDiv_mul (len N) 8; bound)
    _ = 256 ^ octets N := by rw [Nat.pow_mul]

/-- B.2.4. -/
def reducedOctets (b : Bits) (N : Nat) (h : 0 < N := by bound) : Vector Byte (octets N) :=
  let C := leftmost (len N) b
  octetString _ (if C = N then N else C % N) (lt_octets (by have := Nat.mod_lt C h; split <;> omega))

/-! ## B.3 to B.5, B.7, B.8 Tests of primality -/

/-- An odd integer to be tested. -/
def Candidate := {w : Nat // w % 2 = 1 ∧ 1 < w}

namespace Candidate
variable (w : Candidate)

/-- B.3.1: `w - 1 = 2 ^ a m` with `m` odd. -/
def a : Nat := least (fun a => ¬2 ^ (a + 1) ∣ w.val - 1) ⟨w.val, fun h => by
  have := Nat.le_of_dvd (by have := w.2; omega) h; have := Nat.lt_two_pow_self (n := w.val + 1); omega⟩
def m : Nat := (w.val - 1) / 2 ^ w.a

/-- B.3.1: term `j` of the sequence `b ^ m, b ^ (2 m), …, b ^ (w - 1)` modulo `w`. -/
def term (b j : Nat) : Nat := power b (w.m * 2 ^ j) w.val

/-- B.3.1: `w` survives the round with the base `b`. -/
def survives (b : Nat) : Bool := w.term b 0 = 1 ∨ (List.range w.a).any (w.term b · = w.val - 1)

/-- The strings from the generator. -/
abbrev Draws := Nat → Vector Bool (len w.val)

/-- B.3.1: the first objection to one of the first `iterations` bases, which are the draws in `[2, w - 2]`. -/
def rounds (iterations : Nat) (draws : w.Draws) (objection : Nat → Option α) : IfEnds (Option α) :=
  let base (i : Nat) : Bool := 1 < integer (draws i) ∧ integer (draws i) < w.val - 1
  search fun i => some <|
    if count base i = iterations then some none
    else if base i then (objection (integer (draws i))).map some
    else none

/-- B.3.1: `true` is PROBABLY PRIME. -/
def millerRabin (iterations : Nat) (draws : w.Draws) : IfEnds Bool :=
  (w.rounds iterations draws fun b => if w.survives b then none else some ()).map (·.isNone)

inductive Composite
  | withFactor (g : Nat)
  | notPowerOfPrime
  deriving DecidableEq

/-- B.3.2: the last term that is not 1. -/
def lastTerm (b : Nat) : Nat := w.term b (least (fun j => j = w.a ∨ w.term b (j + 1) = 1) ⟨w.a, .inl rfl⟩)

/-- B.3.2: what the base `b` shows. -/
def evidence (b : Nat) : Option Composite :=
  if 1 < b.gcd w.val then some (.withFactor (b.gcd w.val))
  else if w.survives b then none
  else if 1 < (w.lastTerm b - 1).gcd w.val then some (.withFactor ((w.lastTerm b - 1).gcd w.val))
  else some .notPowerOfPrime

/-- B.3.2: `none` within the result is PROBABLY PRIME. -/
def enhancedMillerRabin (iterations : Nat) (draws : w.Draws) : IfEnds (Option Composite) :=
  w.rounds iterations draws w.evidence

end Candidate

/-- B.4. -/
def perfectSquare (C : Nat) : Bool := C.sqrt ^ 2 = C

/-- B.5, by the rules for a factor 2 and for exchanging odd numbers. -/
def symbol (a n : Nat) : Int :=
  if a = 0 then (if n = 1 then 1 else 0)
  else if a % 2 = 0 then (if n % 8 = 3 ∨ n % 8 = 5 then -1 else 1) * symbol (a / 2) n
  else (if a % 4 = 3 ∧ n % 4 = 3 then -1 else 1) * symbol (n % a) a
termination_by a
decreasing_by
  · omega
  · exact Nat.mod_lt _ (by omega)

/-- B.5. -/
def jacobi (a : Int) (n : Nat) (_odd : n % 2 = 1 := by bound) : Int := symbol (a % n).toNat n

/-- B.3.3: `5, -7, 9, -11, …`. -/
def discriminant (i : Nat) : Int := (-1) ^ i * (5 + 2 * i)

/-- B.3.3: the first term at which step 2 decides. The sequence has `± 5 C`, so there is one. -/
def Candidate.D (C : Candidate) : Int :=
  discriminant <| least
    (fun i => let D := discriminant i
      jacobi D C.val C.2.1 = 0 ∨ jacobi D C.val C.2.1 = -1 ∧ Int.gcd C.val ((1 - D) / 4) = 1)
    ⟨(5 * C.val - 5) / 2, .inl (by
      have := C.2
      have : discriminant ((5 * C.val - 5) / 2) % C.val = 0 := Int.emod_eq_zero_of_dvd <|
        Int.dvd_mul_of_dvd_right ⟨5, by omega⟩
      rw [jacobi, this, symbol]; simp; omega)⟩

/-- B.3.3: the product of `u x + v` and `u' x + v'` modulo `C` and `x² - x + Q`. -/
def product (C Q : Int) : Int × Int → Int × Int → Int × Int
  | (u, v), (u', v') => ((u * u' + u * v' + v * u') % C, (v * v' - Q * u * u') % C)

/-- B.3.3: `U_k` modulo `C` is the coefficient of `x` in `x ^ k`. -/
def U (C Q : Int) (k : Nat) : Int := (iterate (product C Q) (0, 1) (1, 0) k).1

/-- B.3.3, for any odd `C`: `true` is PROBABLY PRIME. -/
def lucas (C : Nat) (odd : C % 2 = 1 := by bound) : Bool :=
  if h : perfectSquare C then false else
    let D := Candidate.D ⟨C, odd, by
      rcases C with _ | _ | _ <;> first | omega | exact absurd (by decide +kernel) h⟩
    jacobi D C ≠ 0 ∧ U C ((1 - D) / 4) (C + 1) = 0

/-- `c` has a divisor in `[2, limit]` other than itself. -/
def smallDivisor (limit c : Nat) : Bool := (List.range (limit + 1)).any fun d => 2 ≤ d ∧ d ≠ c ∧ c % d = 0

/-- B.7: `true` is prime. -/
def trialDivision (c : Nat) : Bool := !smallDivisor c.sqrt c

/-- B.8. -/
def factorBase (L : Nat) : List Nat := (List.range (L + 1)).filter fun p => 2 ≤ p ∧ trialDivision p

/-- B.8: the array for `Y₀, Y₀ + h, …, Y₀ + J h`. Consecutive integers have `h = 1`. -/
def sieve (L Y₀ J : Nat) (h : Nat := 1) : Vector Bool (J + 1) :=
  let base := factorBase L
  .ofFn fun i => base.any fun p => (Y₀ + i * h) % p = 0

/-- One use of a primality test, with its random draws fixed. `true` is PROBABLY PRIME. -/
abbrev Test := Nat → IfEnds Bool

/-- B.3: the choices that the section leaves open. -/
structure Method where
  limit : Option {L : Nat // 10 ^ 3 ≤ L ∧ L ≤ 10 ^ 5}
  enhanced : Bool
  iterations : Nat
  thenLucas : Bool

/-- B.3. -/
def Method.test (M : Method) (w : Candidate) (draws : w.Draws) : IfEnds Bool :=
  if M.limit.any (smallDivisor · w.val) then some false else
    (if M.enhanced then (w.enhancedMillerRabin M.iterations draws).map (·.isNone)
      else w.millerRabin M.iterations draws).map (· && (!M.thenLucas || lucas w.val w.2.1))

/-- Table B.1: a row for each length of `p` and `q`, with the length that the auxiliary primes exceed and, for two error
probabilities `2 ^ -s`, the numbers `s`, rounds for the auxiliary primes and rounds for `p` and `q`. -/
def tableB1 : List (Nat × Nat × List (Nat × Nat × Nat)) := [
  (1024, 140, [(100, 32, 4), (112, 38, 5)]),
  (1536, 170, [(100, 27, 3), (128, 41, 4)]),
  (2048, 200, [(100, 22, 2), (144, 44, 4)])]

/-! ## B.6, B.9, B.10 Constructions of primes -/

/-- `seed + i`, as a string of the same length. -/
def advance {n : Nat} (seed : Vector Bool n) (i : Nat) : Vector Bool n :=
  bitString n ((integer seed + i) % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n))

/-- The integers `Hash(seed + i)`. A later seed is the position `i`. -/
structure Stream where
  hashlen : Nat
  [nonzero : NeZero hashlen]
  word : Nat → Nat

attribute [instance] Stream.nonzero

def Stream.of {n hashlen : Nat} [NeZero hashlen] (Hash : Vector Bool n → Vector Bool hashlen) (seed : Vector Bool n) :
    Stream := { hashlen, word i := integer (Hash (advance seed i)) }

namespace Stream
variable (S : Stream)

/-- B.6: `iterations + 1`. -/
def words (length : Nat) : Nat := ceilDiv length S.hashlen

/-- B.6: the number whose digits in base `2 ^ hashlen` are the words from `position` on, the least significant first. -/
def number (length position : Nat) : Nat :=
  ((List.range (S.words length)).map fun i => S.word (position + i) * 2 ^ (i * S.hashlen)).sum

end Stream

/-- How many natural numbers below `x` are congruent to `r` modulo `m`. -/
def rank (m r x : Nat) : Nat := (x + (m - 1 - r % m)) / m

/-- The natural number congruent to `r` modulo `m` that has the rank `t`. -/
def member (m r t : Nat) : Nat := r % m + m * t

/-- The numbers in `[low + 1, high]` congruent to `r` modulo `m`, in cyclic order from the first above `x`. -/
def cycle (m r low high x k : Nat) : Nat :=
  let first := rank m r (low + 1)
  member m r (first + (rank m r (x + 1) - first + k) % (rank m r (high + 1) - first))

/-- B.6, B.10: Pocklington's criterion for `c`, a prime `c₀` that divides `c - 1` and a base in `[2, c - 2]`. -/
def certified (c c₀ random : Nat) : Bool :=
  let z := power (2 + random % (c - 3)) ((c - 1) / c₀) c
  Int.gcd (z - 1) c = 1 ∧ power z c₀ c = 1

structure Found where
  (prime position counter : Nat)
  deriving DecidableEq

/-- B.6. -/
def Stream.randomPrime (S : Stream) (length start : Nat) : Option Found :=
  if length < 2 then none
  else if length < 33 then
    (List.range (4 * length + 1)).findSome? fun i =>
      let c := (2 ^ (length - 1) + (S.word (start + 2 * i) ^^^ S.word (start + 2 * i + 1)) % 2 ^ (length - 1)) ||| 1
      if trialDivision c then some ⟨c, start + 2 * (i + 1), i + 1⟩ else none
  else
    (S.randomPrime ((length + 1) / 2 + 1) start).bind fun ⟨c₀, position, counter⟩ =>
      let x := 2 ^ (length - 1) + S.number length position % 2 ^ (length - 1)
      (List.range (4 * length)).findSome? fun k =>
        let c := cycle (2 * c₀) 1 (2 ^ (length - 1)) (2 ^ length) x k
        if certified c c₀ (S.number length (position + S.words length * (k + 1))) then
          some ⟨c, position + S.words length * (k + 2), counter + k + 1⟩
        else none
termination_by length
decreasing_by omega

/-- B.6, on strings. -/
def randomPrime {n hashlen : Nat} [NeZero hashlen] (Hash : Vector Bool n → Vector Bool hashlen) (length : Nat)
    (seed : Vector Bool n) : Option (Nat × Vector Bool n × Nat) :=
  ((Stream.of Hash seed).randomPrime length 0).map fun f => (f.prime, advance seed f.position, f.counter)

/-- B.9, B.10: a number that is `1` modulo `2 r₁` and `-1` modulo `r₂`. -/
def residue (r₁ r₂ : Nat) : Nat := 1 + 2 * r₁ * ((r₂ - 1) * reciprocal (r₁ % r₂) r₂)

/-- A.1.1: the integers in `[√2 · 2 ^ (L - 1), 2 ^ L - 1]`. -/
abbrev Large (L x : Nat) : Prop := 2 ^ (2 * L) ≤ 2 * x ^ 2
def Window (L : Nat) := {x : Nat // Large L x ∧ x < 2 ^ L}

/-- A number from `{1, 3, 5, 7}`. -/
def Mod8 := {c : Nat // c % 2 = 1 ∧ c < 8}

/-- B.9: the distance between candidates and their residue. The square of an odd number is `1` modulo 8. -/
def progression (r₁ r₂ : Nat) : Option Mod8 → Nat × Nat
  | none => (2 * r₁ * r₂, residue r₁ r₂)
  | some c => (8 * r₁ * r₂, residue r₁ r₂ + (r₁ * r₂) ^ 2 * (c.val + 7 * residue r₁ r₂))

/-- B.9, with `L = nlen / 2`: the prime and `X`. `test j i` serves candidate `i` after draw `j`. -/
def probablePrimeFactor (r₁ r₂ L e : Nat) (c : Option Mod8) (X : Nat → Window L) (test : Nat → Nat → Test) :
    IfEnds (Option (Nat × Nat)) :=
  if (2 * r₁).gcd r₂ ≠ 1 then some none else
    let (m, r) := progression r₁ r₂ c
    search fun j => search fun i =>
      let Y := member m r (rank m r (X j).val + i)
      if i = 20 * L then some (some (some none))
      else if 2 ^ L ≤ Y then some (some none)
      else if (Y - 1).gcd e ≠ 1 then some none
      else (test j i Y).map fun prime => if prime then some (some (some (Y, (X j).val))) else none

/-- Table A.1, by `L = nlen / 2 ≥ 1024`: the length that auxiliary primes exceed, and the largest sums of two lengths. -/
def minimum (L : Nat) : Nat := if L < 1536 then 140 else if L < 2048 then 170 else 200
def maximumProbable (L : Nat) (c : Option Mod8) : Nat :=
  (if L < 1536 then 1007 else if L < 2048 then 1518 else 2030) - if c.isSome then 3 else 0
def maximumProvable (L : Nat) : Nat := if L < 1536 then 494 else if L < 2048 then 750 else 1005

/-- B.9: the bound on `s = len(r₁) + len(r₂)`, raised to a power of 2. -/
def sizeB9 (L s : Nat) (c : Option Mod8) : Bool := L * 2 ^ (s + if c.isSome then 10 else 7) ≤ 2 ^ L
/-- B.10: the bounds on `s = N₁ + N₂` that are required and recommended. -/
def requiredB10 (L s : Nat) : Bool := s + (L + 1) / 2 + 4 ≤ L
def recommendedB10 (L s : Nat) : Bool := (L * 2 ^ (s + 7)) ^ 2 ≤ 2 ^ L
/-- A.1.1, footnote 9. -/
def footnoteProbable (L s : Nat) : Bool := L * 2 ^ (s + 6) < 2 ^ L
def footnoteProvable (L s : Nat) : Bool := (L * 2 ^ (s + 7)) ^ 2 < 2 ^ L

/-- B.10: acceptable lengths. -/
def acceptable (L N₁ N₂ : Nat) : Bool :=
  1024 ≤ L ∧ (N₁ = 1 ∨ minimum L < N₁) ∧ (N₂ = 1 ∨ minimum L < N₂) ∧ N₁ + N₂ ≤ maximumProvable L

structure Strong where
  (p p₁ p₂ position : Nat)
  deriving DecidableEq

namespace Stream
variable (S : Stream)

/-- B.10: an auxiliary prime, or 1. -/
def auxiliary (N start : Nat) : Option (Nat × Nat) :=
  if N = 1 then some (1, start) else (S.randomPrime N start).map fun f => (f.prime, f.position)

/-- B.10, after its first step. Only the candidates with `GCD(p - 1, e) = 1` use words. -/
def construction (L N₁ N₂ start e : Nat) : Option Strong := do
  let (p₁, position) ← S.auxiliary N₁ start
  let (p₂, position) ← S.auxiliary N₂ position
  let ⟨p₀, position, _⟩ ← S.randomPrime ((L + 1) / 2 + 1) position
  guard ((p₀ * p₁).gcd p₂ = 1)
  let low := (2 ^ (2 * L - 1)).sqrt
  let x := low + S.number L position % (2 ^ L - low)
  let candidates := (List.range (5 * L)).map (cycle (2 * (p₀ * p₁) * p₂) (residue (p₀ * p₁) p₂) low (2 ^ L) x)
  (candidates.filter fun p => (p - 1).gcd e = 1).zipIdx.findSome? fun (p, j) =>
    if certified p p₀ (S.number L (position + S.words L * (j + 1))) then
      some ⟨p, p₁, p₂, position + S.words L * (j + 2)⟩
    else none

/-- B.10. -/
def provablePrime (L N₁ N₂ start e : Nat) : Option Strong :=
  if acceptable L N₁ N₂ then S.construction L N₁ N₂ start e else none

end Stream

/-! ## 5.1, A.1 RSA key pairs, with `nlen = 2 L` -/

/-- 5.1. -/
abbrev ValidLength (nlen : Nat) : Prop := nlen % 2 = 0 ∧ 2048 ≤ nlen

/-- 5.4 (e), A.1.1. -/
abbrev ValidExponent (e : Nat) : Prop := e % 2 = 1 ∧ 2 ^ 16 < e ∧ e < 2 ^ 256

/-- A.1.1: `|x - y| > 2 ^ (L - 100)`. -/
abbrev Apart (L x y : Nat) : Prop := x + 2 ^ (L - 100) < y ∨ y + 2 ^ (L - 100) < x

/-- A.1.1: criteria 1 (b), 2 and 3. -/
abbrev Criteria (L e p q d : Nat) : Prop :=
  ValidExponent e ∧ (p - 1).gcd e = 1 ∧ (q - 1).gcd e = 1 ∧ (Large L p ∧ p < 2 ^ L) ∧ (Large L q ∧ q < 2 ^ L) ∧
    Apart L p q ∧ 2 ^ L < d ∧ d < (p - 1).lcm (q - 1) ∧ e * d % (p - 1).lcm (q - 1) = 1

/-- A.1.1: a key pair. -/
def KeyPair (nlen n e d : Nat) : Prop :=
  ValidLength nlen ∧ ∃ p q, IsPrime p ∧ IsPrime q ∧ n = p * q ∧ Criteria (nlen / 2) e p q d

/-- A.1.1: the conditions of method B on one prime, with the bound of Table A.1. -/
def Conditions (L maximum p p₁ p₂ : Nat) : Prop :=
  IsPrime p₁ ∧ IsPrime p₂ ∧ p₁ ∣ p - 1 ∧ p₂ ∣ p + 1 ∧ minimum L < len p₁ ∧ minimum L < len p₂ ∧ len p₁ + len p₂ ≤ maximum

/-- A.1.1: `d`, if it exists and is large enough. -/
def privateExponent (L e p q : Nat) : Option Nat :=
  (inverse (e % (p - 1).lcm (q - 1) :) ((p - 1).lcm (q - 1) :)).filter (2 ^ L < ·)

/-- A.1.2.1. -/
def getSeed (nlen strength : Nat) {n : Nat} (draw : Vector Bool n) (_h : 2 * strength ≤ n := by bound) :
    Option (Vector Bool n) :=
  if ValidLength nlen then some draw else none

/-- A.1.2.2 to A.1.6, steps 1 and 2. -/
abbrev Request (L e : Nat) : Prop := 1024 ≤ L ∧ ValidExponent e

/-- Attempt `k` begins at the position at which attempt `k - 1` ended. -/
def attempt (make : Nat → Option α) (position : α → Nat) (start k : Nat) : Option α :=
  after (·.bind (make ∘ position)) (make start) k

variable {n hashlen : Nat} [NeZero hashlen] (Hash : Vector Bool n → Vector Bool hashlen)

/-- A.1.4. -/
def provableWithConditions (L e strength : Nat) (seed : Vector Bool n) (bitlen : Fin 4 → Nat) :
    IfEnds (Option (Nat × Nat)) :=
  let S := Stream.of Hash seed
  if ¬(Request L e ∧ 2 * strength ≤ n) then some none else
    match S.provablePrime L (bitlen 0) (bitlen 1) 0 e with
    | none => some none
    | some p => search fun k => some <|
      match attempt (S.provablePrime L (bitlen 2) (bitlen 3) · e) (·.position) p.position k with
      | none => some none
      | some q => if Apart L p.p q.p then some (some (p.p, q.p)) else none

/-- A.1.2.2. -/
def provable (L e strength : Nat) (seed : Vector Bool n) : IfEnds (Option (Nat × Nat)) :=
  provableWithConditions Hash L e strength seed fun _ => 1

/-- A.1.3: a string from the generator, and the value given to its two most significant bits, if any. -/
abbrev Draw (L : Nat) := Vector Bool L × Option (Fin 4)

/-- A.1.3: the least number from the draw on that is odd, or `a` modulo 8. -/
def Draw.candidate {L : Nat} (a : Option Mod8) (draw : Draw L) : Nat :=
  let x := match draw.2 with
    | none => integer draw.1
    | some top => top.val * 2 ^ (L - 2) + integer draw.1 % 2 ^ (L - 2)
  match a with
  | none => member 2 1 (rank 2 1 x)
  | some a => member 8 a.val (rank 8 a.val x)

/-- A.1.3: the first prime among at most `limit` admitted candidates. -/
def firstPrime (e limit : Nat) (c : Nat → Nat) (admitted : Nat → Bool) (test : Nat → Test) : IfEnds (Option Nat) :=
  search fun j =>
    if count (admitted ∘ c) j = limit then some (some none)
    else if admitted (c j) ∧ (c j - 1).gcd e = 1 then
      (test j (c j)).map fun prime => if prime then some (some (c j)) else none
    else some none

/-- A.1.3. -/
def probable (L e : Nat) (a b : Option Mod8) (drawP drawQ : Nat → Draw L) (testP testQ : Nat → Test) :
    IfEnds (Option (Nat × Nat)) :=
  if ¬Request L e then some none else do
    let some p ← firstPrime e (10 * L) (fun j => (drawP j).candidate a) (Large L ·) testP | pure none
    let some q ← firstPrime e (20 * L) (fun j => (drawQ j).candidate b) (fun q => Large L q ∧ Apart L p q) testQ
      | pure none
    return some (p, q)

/-- What B.9 draws. -/
structure Chance (L : Nat) where
  X : Nat → Window L
  test : Nat → Nat → Test

/-- A.1.5, A.1.6: `p`, and the first `q` that is far enough, from their auxiliary primes. -/
def fromAuxiliary (L e : Nat) (a b : Option Mod8) (forP : IfEnds (Option (Nat × Nat)))
    (forQ : Nat → IfEnds (Option (Nat × Nat))) (chanceP : Chance L) (chanceQ : Nat → Chance L) :
    IfEnds (Option (Nat × Nat)) :=
  let factor (r : IfEnds (Option (Nat × Nat))) (c : Option Mod8) (chance : Chance L) : IfEnds (Option (Nat × Nat)) :=
    r.bind fun
      | none => some none
      | some (r₁, r₂) => probablePrimeFactor r₁ r₂ L e c chance.X chance.test
  (factor forP a chanceP).bind fun
    | none => some none
    | some (p, Xp) => search fun k => (factor (forQ k) b (chanceQ k)).map fun
      | none => some none
      | some (q, Xq) => if Apart L p q ∧ Apart L Xp Xq then some (some (p, q)) else none

/-- A.1.5, A.1.6: lengths in accordance with Table A.1 and its footnotes. -/
abbrev Lengths (L : Nat) (a b : Option Mod8) (bitlen : Fin 4 → Nat) : Prop :=
  (∀ i, minimum L < bitlen i) ∧ bitlen 0 + bitlen 1 ≤ maximumProbable L a ∧ bitlen 2 + bitlen 3 ≤ maximumProbable L b

/-- A.1.5: two primes in a row, and the position after them. -/
def Stream.twoPrimes (S : Stream) (N₁ N₂ start : Nat) : Option ((Nat × Nat) × Nat) :=
  (S.randomPrime N₁ start).bind fun f => (S.randomPrime N₂ f.position).map fun g => ((f.prime, g.prime), g.position)

/-- A.1.5. -/
def probableWithProvable (L e strength : Nat) (seed : Vector Bool n) (a b : Option Mod8) (bitlen : Fin 4 → Nat)
    (chanceP : Chance L) (chanceQ : Nat → Chance L) (_h : Lengths L a b bitlen := by bound) :
    IfEnds (Option (Nat × Nat)) :=
  let S := Stream.of Hash seed
  if ¬(Request L e ∧ 2 * strength ≤ n) then some none else
    let forP := S.twoPrimes (bitlen 0) (bitlen 1) 0
    let forQ (k : Nat) := forP.bind fun f => attempt (S.twoPrimes (bitlen 2) (bitlen 3)) (·.2) f.2 k
    fromAuxiliary L e a b (some (forP.map (·.1))) (fun k => some ((forQ k).map (·.1))) chanceP chanceQ

/-- A.1.6: an odd integer of `N` bits, and the tests of it and its successors. -/
structure Start (N : Nat) where
  X : {x : Nat // x % 2 = 1 ∧ len x = N}
  test : Nat → Test

def Start.prime {N : Nat} (s : Start N) : IfEnds Nat :=
  search fun i => (s.test i (s.X.val + 2 * i)).map fun prime => if prime then some (s.X.val + 2 * i) else none

/-- A.1.6. -/
def probableWithProbable (L e : Nat) (a b : Option Mod8) (bitlen : Fin 4 → Nat)
    (startP : Start (bitlen 0) × Start (bitlen 1)) (startQ : Nat → Start (bitlen 2) × Start (bitlen 3))
    (chanceP : Chance L) (chanceQ : Nat → Chance L) (_h : Lengths L a b bitlen := by bound) :
    IfEnds (Option (Nat × Nat)) :=
  let both {N₁ N₂ : Nat} (s : Start N₁ × Start N₂) : IfEnds (Option (Nat × Nat)) :=
    s.1.prime.bind fun r₁ => s.2.prime.map fun r₂ => some (r₁, r₂)
  if ¬Request L e then some none
  else fromAuxiliary L e a b (both startP) (fun k => both (startQ k)) chanceP chanceQ

/-! ## 5.4 PKCS #1 -/

/-- 5.4 (b), 6.4: the extendable-output functions with their fixed lengths. -/
abbrev shake128 (max : Nat) (h : 200 < max := by bound) : Standards.Hash :=
  .ofBitsLsb 168 32 max (fun M _ => Fips202.SHAKE128 M 256) (by omega)
abbrev shake256 (max : Nat) (h : 200 < max := by bound) : Standards.Hash :=
  .ofBitsLsb 136 64 max (fun M _ => Fips202.SHAKE256 M 512) (by omega)

/-- 5.4.1. -/
def mask128 : MGF := fun H length => some (bytesOfBitsLsb (Fips202.SHAKE128 (bitsOfBytesLsb H) (8 * length)))
def mask256 : MGF := fun H length => some (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb H) (8 * length)))

section
variable (H : Standards.Hash)

/-- 5.4 (g): a length of salt. -/
abbrev SaltLength := Fin (H.L + 1)

def pssSign (mgf : MGF) (sLen : SaltLength H) (K : PrivateKey) (M : Bytes) (salt : RBG sLen)
    (h : 8 + 2 * H.L < H.max := by bound) : Option (Vector Byte (Rfc8017.k K.n)) :=
  Rfc8017.RSASSA_PSS_SIGN H mgf sLen K M salt

/-- 5.4 (g), for a verifier that expects a length of salt. -/
def pssVerify (mgf : MGF) (sLen : SaltLength H) (P : PublicKey) (M S : Bytes) (h : 8 + 2 * H.L < H.max := by bound) :
    Bool :=
  Rfc8017.RSASSA_PSS_VERIFY H mgf sLen P M S

/-- 5.4 (g), for a verifier that takes the length from the signature. -/
def pssVerifyAny (mgf : MGF) (P : PublicKey) (M S : Bytes) (h : 8 + 2 * H.L < H.max := by bound) : Bool :=
  (List.finRange _).any fun sLen => pssVerify H mgf sLen P M S

/-- 5.4 (h): the value of `DigestInfo` that PKCS #1 defines. -/
def digestInfo (id : X690.OID) (digest : Vector Byte H.L) : Option Bytes :=
  X690.encode (DigestInfo.mk ⟨id, some .null⟩ digest)

/-- 5.4 (h): the hash value at the end of `EM`, and what precedes its `DigestInfo`. -/
def extract (id : X690.OID) (EM : Bytes) : Option (Vector Byte H.L × Bytes) :=
  if h : H.L ≤ EM.length then
    let digest := first H.L (EM.drop (EM.length - H.L))
    (digestInfo H id digest).bind fun T =>
      if T.isSuffixOf EM then some (digest, EM.take (EM.length - T.length)) else none
  else none

/-- The padding of RFC 8017, 9.2. -/
def padding (X : Bytes) : Bool := 11 ≤ X.length ∧ X = [0x00, 0x01] ++ .replicate (X.length - 3) 0xff ++ [0x00]

/-- 5.4 (h): verification that decodes. -/
def pkcsVerify (id : X690.OID) (P : PublicKey) (M S : Bytes) (h : M.length < H.max := by bound) : Bool :=
  S.length = Rfc8017.k P.n &&
    ((Rfc8017.RSAVP1 P (natOfBytesBE S)).bind (Rfc8017.I2OSP · (Rfc8017.k P.n))).any fun EM =>
      (extract H id EM).any fun (digest, rest) => padding rest ∧ digest = H M h

end

/-! ## A.4 Random values -/

/-- A.4.1. With `ρ = r / (n - 1)`, the condition of step 2 is multiplied by `n - 1`. -/
def byReduction (X : Bits) (n : Nat) (ε : Rat) (h : 2 ≤ n := by bound) : Option (Scalar n) :=
  let (N, m) := (2 ^ X.length, n - 1)
  if n ≤ N ∧ ε ≤ 1 / 2 ^ 64 ∧ (2 * (N % m) * (m - N % m) : Nat) ≤ ε * (N * m : Nat) then
    some ⟨integer X % (n - 1) + 1, by have := Nat.mod_lt (integer X) (show 0 < n - 1 by omega); omega⟩
  else none

/-- A.4.2. -/
def byDiscarding (X : Bits) (n : Nat) : Option (Scalar n) :=
  if n < 2 ^ X.length then scalar? n (integer X + 1) else none

/-! ## 6, A.2, A.3 ECDSA -/

/-- Table 1: the least comparable security strength. -/
def strength (length : Nat) : Option Nat :=
  if length < 224 then none else some (if length < 256 then 112 else if length < 384 then 128
    else if length < 512 then 192 else 256)

/-- Table A.2: the prime, and the required and recommended lengths. -/
def tableA2 : List (Nat × Nat × Nat) := [
  (Sp800186.P224.p, 224, 224), (Sp800186.P256.p, 288, 352), (Sp800186.P384.p, 384, 384), (Sp800186.P521.p, 521, 521),
  (Rfc7748.p25519, 252, 252), (Rfc7748.p448, 446, 446)]

theorem two_le {n : Nat} (h : 224 ≤ len n) : 2 ≤ n := by
  have := (least_spec (P := (n < 2 ^ ·))).2 1 (show 1 < len n by omega); omega

variable {K : Fq} (D : Domain K)

def publicKey (d : Scalar D.n) : Point K := D.mul d.val (some D.G)

/-- A.2.1. The string is `none` if the generator fails. -/
def keyByReduction (t : Nat) (returned : Option Bits) (_h : 64 ≤ t := by bound) : Option (Scalar D.n × Point K) :=
  if h : 224 ≤ len D.n then
    (returned.bind (byReduction · D.n (1 / 2 ^ t) (two_le h))).map fun d => (d, publicKey D d)
  else none

/-- A.2.2. -/
def keyByRejection (returned : Option (Vector Bool (len D.n))) : Option (Scalar D.n × Point K) :=
  if 224 ≤ len D.n then (returned.bind (byDiscarding · D.n)).map fun d => (d, publicKey D d) else none

inductive Status (α : Type)
  | success (a : α)
  | failure
  | error

/-- A.3: a failure of the generator is FAILURE, and of the conversion ERROR. -/
def Status.of (convert : β → Option α) : Option β → Status α
  | none => failure
  | some x => (convert x).elim error success

/-- A.3.1. -/
def secretByReduction (n t : Nat) (returned : Option (Vector Bool (len n + t))) : Status (Scalar n) :=
  if h : 224 ≤ len n ∧ 64 ≤ t then .of (byReduction · n (1 / 2 ^ t) (two_le h.1)) (returned.map (·.toList)) else .failure

/-- A.3.2. -/
def secretByRejection (n : Nat) (returned : Option (Vector Bool (len n))) : Status (Scalar n) :=
  if 224 ≤ len n then .of (byDiscarding · n) (returned.map (·.toList)) else .failure

namespace Deterministic
variable (H : Standards.Hash)

abbrev State := Vector Byte H.L × Vector Byte H.L

/-- A.3.3: `HMAC(Key, V)`. -/
def next (Key V : Vector Byte H.L) : Vector Byte H.L := Rfc2104.HMAC H Key V (by have := H.sizes; bound)

/-- A.3.3: a new key from `V || data`, and a new `V`. -/
def rekey (data : Bytes) (h : H.B + H.L + data.length < H.max) : State H → State H
  | (Key, V) =>
    let Key := Rfc2104.HMAC H Key (V.toList ++ data) (by have := H.sizes; bound)
    (Key, next H Key V)

/-- A.3.3: how many outputs make `len(n)` bits. -/
def outputs (n : Nat) : Nat :=
  have : NeZero (8 * H.L) := ⟨by have := H.sizes; omega⟩
  ceilDiv (len n) (8 * H.L)

/-- A.3.3: the candidate that a state gives. -/
def candidate (n : Nat) : State H → Nat
  | (Key, V) => leftmost (len n) <|
    bitsOfBytesMsb ((List.range (outputs H n)).flatMap fun i => (after (next H Key) V (i + 1)).toList)

/-- A.3.3. -/
def secret {n : Nat} (d : Scalar n) (digest : Bits) (h : H.B + H.L + 1 + 2 * octets n < H.max := by bound) :
    IfEnds (Scalar n) :=
  have := d.2
  let material : Bytes := octetString (octets n) d.val (lt_octets (by omega)) ++ reducedOctets digest n
  have : material.length = 2 * octets n := by bound
  let start := rekey H (0x01 :: material) (by bound) <| rekey H (0x00 :: material) (by bound)
    (.replicate _ 0x00, .replicate _ 0x01)
  let step : State H → State H := fun (Key, V) => rekey H [0x00] (by bound) (Key, after (next H Key) V (outputs H n))
  search fun j => some (scalar? n (candidate H n (after step start j)))

end Deterministic

abbrev Signature (n : Nat) := Scalar n × Scalar n

/-- 6.4.1, 6.4.2: `e` modulo `n`. -/
def representative (digest : Bits) : GF D.n := .ofNat D.n (leftmost (ceilLog D.n) digest)

/-- 6.4.1, 6.4.2: the first coordinate as an integer modulo `n`. The point at infinity has none. -/
def abscissa (R : Point K) : Option (GF D.n) := R.map fun (x, _) => .ofNat D.n (Fq.val x)

/-- 6.4.1: the signature that `k` gives, if neither part is zero. -/
def signWith (d : Scalar D.n) (digest : Bits) (k : Scalar D.n) : Option (Signature D.n) := do
  let r ← abscissa D (D.mul k.val (some D.G))
  let s := (representative D digest + r * .ofNat D.n d.val) / .ofNat D.n k.val
  return (← scalar? D.n r.val, ← scalar? D.n s.val)

/-- 6.4.1, with the numbers that 6.3.1 generates, of which `none` is a failure. -/
def sign (Hash : α → Bits) (M : α) (d : Scalar D.n) (k : Nat → Option (Scalar D.n)) : IfEnds (Option (Signature D.n)) :=
  search fun i => some <|
    match k i with
    | none => some none
    | some k => (signWith D d (Hash M) k).map some

/-- 6.4.1, with the number of 6.3.2. -/
def signDeterministic (H : Standards.Hash) (M : Bytes) (d : Scalar D.n) (hM : M.length < H.max := by bound)
    (h : H.B + H.L + 1 + 2 * octets D.n < H.max := by bound) : IfEnds (Option (Signature D.n)) :=
  let digest := bitsOfBytesMsb (H M hM)
  (Deterministic.secret H d digest).map (signWith D d digest)

/-- 6.4.2. -/
def verify (Hash : α → Bits) (M : α) (r s : Int) (Q : Point K) : Bool :=
  (scalar? D.n r).any fun r => (scalar? D.n s).any fun s =>
    let (r, s) := (GF.ofNat D.n r.val, GF.ofNat D.n s.val)
    abscissa D (D.add (D.mul (representative D (Hash M) / s).val (some D.G)) (D.mul (r / s).val Q)) = some r

/-! ## 7, A.2.3 EdDSA -/

/-- 7.1. Keys have `size = b / 8` octets. `H` and `prehash` give `none` for a string that is too long. `order` is the order
in which `H` takes the bits of an octet, and `top` the highest bit of the secret scalar. -/
structure Scheme (p : Nat) [NeZero p] (size : Nat) where
  curve : EdwardsDomain p
  (c top : Nat)
  order : Bytes → Bits
  H : Bits → Option (Vector Byte (2 * size))
  dom : Bytes
  prehash : Bits → Option Bits
  fits : 0 < size ∧ p ≤ 2 ^ (8 * size - 1) ∧ 0 < curve.n ∧ curve.n ≤ 256 ^ size

/-- 7.6: a string of at most 255 octets. -/
def Context := {c : Bytes // c.length ≤ 255}

/-- 7.6, 7.8.1: `dom2` and `dom4`. -/
def dom (name : String) (f : Byte) (c : Context) : Bytes :=
  name.toList.map (.ofNat 8 ·.toNat) ++ f :: .ofNat 8 c.val.length :: c.val

def sha512 (M : Bits) : Option (Vector Bool 512) := if h : M.length < 2 ^ 128 then some (Fips180.SHA512 M) else none

def Ed25519 : Scheme Rfc7748.p25519 32 where
  curve := Sp800186.Edwards25519
  c := 3
  top := 254
  order := bitsOfBytesMsb
  H M := (sha512 M).map bytesOfBitsMsb
  dom := []
  prehash := some
  fits := by decide +kernel

def Ed448 (context : Context) : Scheme Rfc7748.p448 57 where
  curve := Sp800186.Edwards448
  c := 2
  top := 447
  order := bitsOfBytesLsb
  H M := some (bytesOfBitsLsb (Fips202.SHAKE256 M 912))
  dom := dom "SigEd448" 0 context
  prehash := some
  fits := by decide +kernel

/-- 7.8. -/
def Ed25519ph (context : Context) : Scheme Rfc7748.p25519 32 :=
  { Ed25519 with dom := dom "SigEd25519 no Ed25519 collisions" 1 context, prehash M := (sha512 M).map (·.toList) }

def Ed448ph (context : Context) : Scheme Rfc7748.p448 57 :=
  { Ed448 context with dom := dom "SigEd448" 1 context, prehash M := some (Fips202.SHAKE256 M 512) }

/-- 7.2. -/
def littleEndian (size N : Nat) (h : N < 256 ^ size := by bound) : Vector Byte size := (octetString size N).reverse

namespace Scheme
variable {p size : Nat} [NeZero p] (X : Scheme p size)

/-- 7.2. -/
def encode (P : GF p × GF p) : Vector Byte size :=
  littleEndian size (P.2.val + 2 ^ (8 * size - 1) * (P.1.val % 2)) (by
    have := X.fits; have : P.2.val < p := P.2.isLt
    have : 256 ^ size = 2 ^ (8 * size - 1) * 2 := by
      rw [← Nat.pow_succ, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega
    rcases Nat.mod_two_eq_zero_or_one P.1.val with h | h <;> rw [h] <;> omega)

/-- 7.3: a list that has the square roots of `w`. -/
def roots (w : GF p) : List (GF p) :=
  let x := if p % 4 = 3 then [w ^ ((p + 1) / 4)] else [w ^ ((p + 3) / 8), w ^ ((p + 3) / 8) * 2 ^ ((p - 1) / 4)]
  x ++ x.map (-·)

/-- 7.3: the point of the curve that has this encoding. -/
def decode (s : Vector Byte size) : Option (GF p × GF p) :=
  let E := X.curve
  let y := GF.ofNat p (natOfBytesLE s % 2 ^ (8 * size - 1))
  ((roots ((y ^ 2 - 1) / (E.d * y ^ 2 - E.a))).map (·, y)).find? fun (x, y) =>
    E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2 ∧ X.encode (x, y) = s

def times (k : Nat) (P : GF p × GF p) : Extended (GF p) := X.curve.mulExtended k (.ofAffine P)

/-- A.2.3, 7.6: the scalar `s`, and `hdigest2`. -/
def expand (d : Vector Byte size) : Option (Nat × Bytes) :=
  (X.H (X.order d)).map fun h : Vector Byte _ =>
    let N := natOfBytesLE h
    (2 ^ X.top + N % 2 ^ X.top - N % 2 ^ X.c, h.toList.drop size)

/-- A.2.3. -/
def keyPair (returned : RBG size) : Option (Vector Byte size × Vector Byte size) := do
  let d ← returned
  return (d, X.encode (X.times (← X.expand d).1 X.curve.G).toAffine)

/-- 7.6 to 7.8: the hash of the prefix, some octets and the message or its hash, as an integer. -/
def challenge (octets : Bytes) (M : Bits) : Option Nat :=
  (X.prehash M).bind fun m => (X.H (X.order (X.dom ++ octets) ++ m)).map (natOfBytesLE ·)

/-- 7.6, 7.8.1. -/
def sign (d Q : Vector Byte size) (M : Bits) : Option (Vector Byte (size + size)) := do
  let (s, hdigest2) ← X.expand d
  let r ← X.challenge hdigest2 M
  let R := X.encode (X.times r X.curve.G).toAffine
  let digest ← X.challenge (R.toList ++ Q.toList) M
  return R ++ littleEndian size ((r + digest * s) % X.curve.n)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ X.fits.2.2.1) X.fits.2.2.2)

/-- 7.7, 7.8.2: `[t]G - R - [u]Q'` is the identity, after multiplication by `2 ^ c` if `cofactor` is set. The result is
`none` if the message is too long for the hash function. -/
def verify (cofactor : Bool) (Q : Vector Byte size) (M : Bits) (R S : Vector Byte size) : Option Bool :=
  match X.decode R, X.decode Q, natOfBytesLE S with
  | some R', some Q', t =>
    if X.curve.n ≤ t then some false else
      (X.challenge (R.toList ++ Q.toList) M).map fun u =>
        let difference := X.curve.addExtended (X.times t X.curve.G)
          (X.curve.addExtended (.ofAffine R') (X.times u Q')).neg
        (X.curve.mulExtended (if cofactor then 2 ^ X.c else 1) difference).toAffine = (0, 1)
  | _, _, _ => some false

end Scheme
end Standards.Fips186Second

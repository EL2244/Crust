import Standards.Rfc3526Second
import Standards.Rfc7919Second
import Standards.Sp800186
import Standards.Sp80056c
import Standards.X690

/-!
# SP 800-56A Revision 3, Pair-Wise Key Establishment Using Discrete Logarithm Cryptography (April 2018), second text

The document states each process twice, for finite fields and for elliptic curves, and each scheme as a list of
actions. Here a process is stated once, for a `Setting` of which both kinds of domain parameters are instances, and
the fourteen schemes follow from one rule on which keys a party has. Appendices C and D come first, since the
sections use them. `Theorems/Sp80056aSecond` states the same with real logarithms and Mathlib's groups, and in the
words of the steps and tables.
-/
namespace Standards.Sp80056aSecond
open Sp800108 Sp80056c
set_option exponentiation.threshold 2040

/-! ## 3.2 Symbols -/

/-- 3.2: `⌈log_b x⌉`, the number of divisions by `b`, rounding up, that take `x` to 1. -/
def ceilLog (b x : Nat) (h : 2 ≤ b := by decide) : Nat :=
  if x ≤ 1 then 0 else ceilLog b ((x - 1) / b + 1) h + 1
termination_by x
decreasing_by have := Nat.div_lt_self (n := x - 1) (k := b) (by omega) h; omega

theorem le_pow_ceilLog (b x : Nat) (h : 2 ≤ b) : x ≤ b ^ ceilLog b x h := by
  fun_induction ceilLog b x h with
  | case1 => simpa
  | case2 x _ ih =>
    have := Nat.lt_div_mul_add (a := x - 1) (b := b) (by omega)
    have := Nat.mul_le_mul_right b ih
    rw [Nat.pow_succ]; rw [Nat.add_mul] at this; omega

/-- 3.2: the least `n` with `x < 2^n`, as at the end of C.4. -/
def len (x : Nat) : Nat := ceilLog 2 (x + 1)

theorem two_le_of_len {x : Nat} (h : 2 ≤ len x) : 2 ≤ x :=
  match x, h with
  | 0, h | 1, h => absurd h (by decide +kernel)
  | _ + 2, _ => by omega

/-- 3.2. -/
def T (bitLen : Nat) (X : Bits) : Bits := if _ : X.length > bitLen then first bitLen X else X

/-- 3.2. -/
inductive Party
  | U | V
  deriving DecidableEq

def Party.other : Party → Party
  | U => V
  | V => U

instance {p : Party → Prop} [DecidablePred p] : Decidable (∀ P, p P) :=
  decidable_of_iff (p .U ∧ p .V) ⟨fun h P => by cases P <;> simp [h], fun h => ⟨h _, h _⟩⟩

/-- 3.2: the error indicator, with its cause. -/
inductive Error
  | parameters | random | absent | invalid | degenerate | derivation | unconfirmed
  deriving DecidableEq

def orElse {α : Type} (e : Error) : Option α → Except Error α
  | some a => .ok a
  | none => .error e

/-! ## Appendix C Data conversions -/

/-- C.1: the digits of `C` in base 256. -/
def integerToBytes (C n : Nat) (_h : C < 2 ^ (8 * n) := by bound) : Vector Byte n :=
  -- 1., 2., 2.1., 2.2., 2.3., 3., 4.
  .ofFn fun i => .ofFin (Fin.ofNat 256 (C / 256 ^ i.rev.val))

/-- C.1: `⌈t / 8⌉`, where `t = ⌈log₂ size⌉`. -/
def byteLength (size : Nat) : Nat := ceilLog 256 size

/-- C.2: an element of a field of `size` elements, given by its integer. -/
def elementToBytes {size : Nat} (x : Fin size) : Vector Byte (byteLength size) :=
  -- 1., 2.
  integerToBytes x _ (by rw [Nat.pow_mul]; exact Nat.lt_of_lt_of_le x.isLt (le_pow_ceilLog 256 size _))

/-- C.3. -/
def elementToInteger {K : Fq} (α : K) : Fin K.q :=
  -- 1., 2.
  ⟨Fq.val α, Fq.val_lt α⟩

/-- C.4. -/
def bitsToInteger {n : Nat} (b : Vector Bool n) : Nat :=
  -- 1., 2., 3.
  (List.ofFn fun i : Fin n => 2 ^ i.rev.val * b[i].toNat).sum

/-! ## Appendix D Approved groups -/

/-- D: the greatest strength in a range `112 ≤ s ≤ max`. -/
abbrev Strength := {max : Nat // 112 ≤ max}

def upTo (max : Nat) (h : 112 ≤ max := by decide) : Strength := ⟨max, h⟩

def Supports (max : Strength) (s : Nat) : Prop := 112 ≤ s ∧ s ≤ max

/-- Table 24. -/
def curves : List ((Σ K, Domain K) × Strength) :=
  open Sp800186 in
  [(⟨_, P224⟩, upTo 112), (⟨_, P256⟩, upTo 128), (⟨_, P384⟩, upTo 192), (⟨_, P521⟩, upTo 256),
   (⟨_, K233⟩, upTo 128), (⟨_, K283⟩, upTo 128), (⟨_, K409⟩, upTo 192), (⟨_, K571⟩, upTo 256),
   (⟨_, B233⟩, upTo 128), (⟨_, B283⟩, upTo 128), (⟨_, B409⟩, upTo 192), (⟨_, B571⟩, upTo 256)]

/-- Table 25. -/
def ikeGroups : List (Rfc3526Second.Group × Strength) :=
  open Rfc3526Second in
  [(modp2048, upTo 112), (modp3072, upTo 128), (modp4096, upTo 152), (modp6144, upTo 176), (modp8192, upTo 200)]

/-- Table 26. -/
def tlsGroups : List (Rfc7919Second.Group × Strength) :=
  open Rfc7919Second in
  [(ffdhe2048, upTo 112), (ffdhe3072, upTo 128), (ffdhe4096, upTo 152), (ffdhe6144, upTo 176), (ffdhe8192, upTo 200)]

/-- D: the values of `p`. -/
def safePrimes : List (Nat × Strength) :=
  ikeGroups.map (fun (G, s) => (G.prime, s)) ++ tlsGroups.map fun (G, s) => (G.p, s)

/-! ## 5.2 MAC tags -/

/-- 5.2: a row of Table 5. `run` is `none` on keys and data that the algorithm does not take. -/
structure MAC where
  MacOutputBits : Nat
  keyLength : (s μ : Nat) → Bool
  max : Strength
  run : (MacKey MacData : Bits) → Option (Vector Bool MacOutputBits)

/-- 5.2.1. -/
def MAC.tag (M : MAC) (MacTagBits : Nat) (MacKey MacData : Bits) : Option Bits :=
  -- 1., 2.
  (M.run MacKey MacData).map fun X => T MacTagBits X.toList

/-- 5.2.2. -/
def MAC.Verifies (M : MAC) (MacTagBits : Nat) (MacKey MacData MacTag : Bits) : Prop :=
  M.tag MacTagBits MacKey MacData = some MacTag

/-! ## 5.5 Domain parameters -/

/-- 5.5: what the processes use of domain parameters. The group is written additively. A key is an element that a
primitive does not refuse, its first coordinate makes a shared secret, and a candidate is what arrives as a key. -/
structure Setting where
  (size order cofactor : Nat)
  [nonzero : NeZero order]
  Element : Type
  [equal : DecidableEq Element]
  zero : Element
  add : Element → Element → Element
  smul : Nat → Element → Element
  base : Element
  Key : Type
  element : Key → Element
  key? : Element → Option Key
  coordinates : Key → Fin size × List (Fin size)
  Candidate : Type
  read : Candidate → Option Key
  Listed : Prop

attribute [instance] Setting.nonzero Setting.equal

/-- 5.5.1.1. -/
structure FFC where
  (p q g : Nat)
  [p_nonzero : NeZero p]
  [q_nonzero : NeZero q]

attribute [instance] FFC.p_nonzero FFC.q_nonzero

namespace FFC
variable (D : FFC)

/-- 5.5.1.1: `g` is the least representative of an element of the prime order `q`. -/
def Valid : Prop :=
  IsPrime D.p ∧ IsPrime D.q ∧ D.q ≠ 2 ∧ 1 < D.g ∧ D.g < D.p ∧ D.g ^ D.q % D.p = 1

/-- 5.5.1.1: the strength of an approved safe-prime group. -/
def safeStrength : Option Strength := if D.p = 2 * D.q + 1 ∧ D.g = 2 then safePrimes.lookup D.p else none

/-- Table 1: `len(p)` and `len(q)` in the sets FB and FC. -/
def sizes : List (Nat × Nat) := [(2048, 224), (2048, 256)]

def strength : Option Strength :=
  D.safeStrength <|> if (len D.p, len D.q) ∈ sizes then some (upTo 112) else none

/-- 5.5.1.1: the elements other than 0, 1 and -1. -/
def proper (z : GF D.p) : Option (GF D.p) := if z = 0 ∨ z = 1 ∨ z = -1 then none else some z

end FFC

/-- 3.2: the element of `GF(p)` that an integer in `[0, p - 1]` represents. -/
def residue? (p : Nat) : Int → Option (GF p)
  | .ofNat n => GF.ofNat? p n
  | .negSucc _ => none

/-- 5.5.1.1: the multiplicative structure of `GF(p)`. -/
abbrev ffc (D : FFC) : Setting where
  size := D.p
  order := D.q
  cofactor := 1
  Element := GF D.p
  zero := 1
  add := (· * ·)
  smul k y := y ^ k
  base := .ofNat D.p D.g
  Key := GF D.p
  element := id
  key? := D.proper
  coordinates y := (y, [])
  Candidate := Int
  read y := residue? D.p y >>= D.proper
  Listed := D.safeStrength.isSome

namespace ECC
variable {K : Fq} (D : Domain K)

/-- 5.5.1.2: `FR`, for a polynomial basis. -/
def FR : Fq → Option Nat
  | Fq.prime _ => none
  | .binary m r _ => some (2 ^ m + r.toNat)

/-- 5.5.1.2: the domain parameters as numbers, by which they are compared with Table 24. -/
def numbers : Nat × Option Nat × List Nat :=
  (D.n, FR K, [K.q, Fq.val D.a, Fq.val D.b, Fq.val D.G.1, Fq.val D.G.2, D.h])

def strength : Option Strength := (curves.map fun (E, s) => (numbers E.2, s)).lookup (numbers D)

theorem two_le_n (h : (strength D).isSome) : 2 ≤ D.n := by
  have all : ∀ r ∈ curves.map fun (E, s) => (numbers E.2, s), 2 ≤ r.1.1 := by decide +kernel
  obtain ⟨r, hr, e⟩ := List.lookup_isSome_iff.1 h
  have := all r hr
  rwa [← eq_of_beq e] at this

/-- 5.5.1.2: the representation of field elements, by integers or by bit strings. -/
abbrev Coordinate : Fq → Type
  | Fq.prime _ => Int
  | .binary .. => Bits

def coordinate? : (K : Fq) → Coordinate K → Option K
  | Fq.prime p, x => residue? p x
  | .binary m r _, x => if h : x.length = m then GF2.ofNat? r (bitsToInteger (first m x)) else none

end ECC

/-- 5.5.1.2: the group of points. -/
abbrev ecc {K : Fq} (D : Domain K) : Setting where
  size := K.q
  order := D.n
  cofactor := D.h
  Element := Point K
  zero := none
  add := D.add
  smul := D.mul
  base := some D.G
  Key := K × K
  element := some
  key? := id
  coordinates Q := (elementToInteger Q.1, [elementToInteger Q.2])
  Candidate := Option (ECC.Coordinate K × ECC.Coordinate K)
  read c := do
    let (x, y) ← c
    let Q := (← ECC.coordinate? K x, ← ECC.coordinate? K y)
    if D.OnCurve (some Q) then some Q else none
  Listed := (ECC.strength D).isSome

/-! ## 5.6 Key pairs -/

/-- 5.6.1: `returned_bits`, or the error of the generator. -/
abbrev Draw (n : Nat) := Option (Vector Bool n)

/-- 5.6.1: the first of `f i, f (i + 1), …` that is a value. -/
def firstValue {α : Type} (f : Nat → Option α) (i : Nat := 0) : IfEnds α :=
  match f i with
  | some a => some a
  | none => firstValue f (i + 1)
partial_fixpoint

namespace Setting
variable (S : Setting)

/-- 5.6.1: `M`, the least number above the private keys of at most `N` bits. -/
def M (N : Nat) : Nat := min (2 ^ N) S.order

def pair (x : Nat) : Nat × S.Element := (x, S.smul x S.base)

/-- 5.6.1: the method with extra random bits, after the checks of the parameters. -/
def extraBits (N : Nat) (draw : Draw (N + 64)) (h : 1 ≤ N ∧ 2 ≤ S.order := by bound) :
    Except Error (Nat × S.Element) :=
  have : NeZero (S.M N - 1) := ⟨by have := Nat.pow_le_pow_right (n := 2) (by omega) h.1; unfold M; omega⟩
  (orElse .random draw).map fun bits => S.pair ((bitsToInteger bits mod (S.M N - 1)).val + 1)

/-- 5.6.1: the method of testing candidates, after the checks of the parameters. The first draw decides that fails
or is small enough. -/
def candidates (N : Nat) (draws : Nat → Draw N) : IfEnds (Except Error (Nat × S.Element)) :=
  firstValue fun i => match draws i with
    | none => some (.error .random)
    | some bits => if bitsToInteger bits + 1 < S.M N then some (.ok (S.pair (bitsToInteger bits + 1))) else none

end Setting

namespace FFC
variable (D : FFC)

/-- 5.6.1.1.1: the values of `N` and `s` for a safe-prime group. -/
def SafeChoice (N s : Nat) : Prop := D.safeStrength.map (·.val) = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q

/-- 5.6.1.1.2: the values of `N` and `s` for a parameter-size set. -/
def SizedChoice (N s : Nat) : Prop := (len D.p, len D.q) ∈ sizes ∧ N = len D.q ∧ s = 112

/-- 5.6.1.1.3: what steps 1 and 2 of both methods let pass. -/
def Admits (N s : Nat) : Prop := D.strength.map (·.val) = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q

instance (N s : Nat) : Decidable (D.Admits N s) := inferInstanceAs (Decidable (_ ∧ _))

theorem Admits.room {D : FFC} {N s : Nat} (h : D.Admits N s) : 1 ≤ N ∧ 2 ≤ D.q := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.1 h.1
  have := h.2
  dsimp only at this
  exact ⟨by omega, two_le_of_len (by omega)⟩

/-- 5.6.1.1.3. -/
def extraBits (N s : Nat) (draw : Draw (N + 64)) : Except Error (Nat × GF D.p) :=
  -- 1., 2.
  if h : D.Admits N s then
    -- 3., 4., 5., 6., 7., 8.
    (ffc D).extraBits N draw h.room
  else .error .parameters

/-- 5.6.1.1.4. -/
def candidates (N s : Nat) (draws : Nat → Draw N) : IfEnds (Except Error (Nat × GF D.p)) :=
  -- 1., 2.
  if D.Admits N s then
    -- 3., 4., 5., 6., 7., 8., 9.
    (ffc D).candidates N draws
  else some (.error .parameters)

end FFC

namespace ECC
variable {K : Fq} (D : Domain K)

/-- 5.6.1.2.1. -/
def extraBits (s : Nat) (draw : Draw (len D.n + 64)) : Except Error (Nat × Point K) :=
  -- 1., 2.
  if h : (strength D).map (·.val) = some s then
    have : 2 ≤ D.n := two_le_n D (by cases e : strength D <;> simp_all)
    -- 3., 4., 5., 6., 7., 8.
    (ecc D).extraBits (len D.n) draw ⟨by rw [len, ceilLog]; split <;> omega, this⟩
  else .error .parameters

/-- 5.6.1.2.2. -/
def candidates (s : Nat) (draws : Nat → Draw (len D.n)) : IfEnds (Except Error (Nat × Point K)) :=
  -- 1., 2.
  if (strength D).map (·.val) = some s then
    -- 3., 4., 5., 6., 7., 8., 9.
    (ecc D).candidates (len D.n) draws
  else some (.error .parameters)

end ECC

/-- 5.6: a private key and a public key, which need not belong together. -/
structure Pair (S : Setting) where
  secret : Nat
  key : S.Key

/-- 5.6.2.1.2: the interval for keys of at most `N` bits. No more is asked than `x < q` if `N = len(q)`. -/
def Setting.ValidPrivate (S : Setting) (N x : Nat) : Prop := 1 ≤ x ∧ x < S.M N

/-- 5.6.2.1.4. -/
def Pair.Consistent {S : Setting} (P : Pair S) : Prop := S.smul P.secret S.base = S.element P.key

/-- 5.6.2.3. -/
inductive Validation
  | full | part
  deriving DecidableEq

def Setting.validate (S : Setting) (v : Validation) (c : S.Candidate) : Except Error S.Key := do
  let Q ← orElse .invalid (S.read c)
  if v = .full ∧ S.smul S.order (S.element Q) ≠ S.zero then .error .invalid else .ok Q

/-- 5.6.2.2.2: the validations that give assurance for an ephemeral public key. -/
def Setting.Suffices (S : Setting) (v : Validation) : Prop := v = .part → S.Listed

/-- 5.6.2.3.1. -/
def FFC.fullValidation (D : FFC) :=
  -- 1., 2.
  (ffc D).validate .full

/-- 5.6.2.3.2. -/
def FFC.partialValidation (D : FFC) (_h : (ffc D).Listed) := (ffc D).validate .part

/-- 5.6.2.3.3. -/
def ECC.fullValidation {K : Fq} (D : Domain K) :=
  -- 1., 2., 3., 4.
  (ecc D).validate .full

/-- 5.6.2.3.4. -/
def ECC.partialValidation {K : Fq} (D : Domain K) :=
  -- 1., 2., 3.
  (ecc D).validate .part

/-! ## 5.7 Primitives -/

namespace Setting
variable (S : Setting)

/-- 5.7: a shared secret, and the last steps of every primitive. -/
abbrev Secret := Vector Byte (byteLength S.size)

def secret (P : S.Element) : Except Error S.Secret :=
  (orElse .degenerate (S.key? P)).map fun z => elementToBytes (S.coordinates z).1

/-- 5.7.1. -/
def DH (a : Nat) (B : S.Key) : Except Error S.Secret := S.secret (S.smul (S.cofactor * a) (S.element B))

/-- 5.7.2: the low `w` bits of the first coordinate below a bit 1, where `w = ⌈log₄ order⌉`. -/
def associate (Q : S.Key) : Nat :=
  ((S.coordinates Q).1.val mod 2 ^ ceilLog 4 S.order).val + 2 ^ ceilLog 4 S.order

/-- 5.7.2: the exponent that party A knows, and the element to which party B's exponent belongs. -/
def implicitSecret (static : Nat) (second : Pair S) : Fin S.order :=
  (second.secret + S.associate second.key * static) mod S.order

def implicitKey (static second : S.Key) : S.Element :=
  S.add (S.element second) (S.smul (S.associate second) (S.element static))

def MQV (staticA : Nat) (staticB : S.Key) (secondA : Pair S) (secondB : S.Key) : Except Error S.Secret :=
  S.secret (S.smul (S.cofactor * S.implicitSecret staticA secondA) (S.implicitKey staticB secondB))

end Setting

/-- 5.7.1.1. -/
def FFC.DH (D : FFC) :=
  -- 1., 2., 3., 4., 5.
  (ffc D).DH

/-- 5.7.1.2. -/
def ECC.CDH {K : Fq} (D : Domain K) :=
  -- 1., 2., 3., 4., 5.
  (ecc D).DH

/-- 5.7.2.1. -/
def FFC.MQV (D : FFC) :=
  -- 1., 2., 3., 4., 5., 6., 7., 8., 9.
  (ffc D).MQV

/-- 5.7.2.2. -/
def ECC.avf {K : Fq} (D : Domain K) :=
  -- 1., 2., 3.
  (ecc D).associate

/-- 5.7.2.3. -/
def ECC.MQV {K : Fq} (D : Domain K) :=
  -- 1., 2., 3., 4., 5., 6.
  (ecc D).MQV

/-! ## 5.8 Key derivation -/

/-- 5.8.1: a method with its other input, which may depend on the ephemeral data of the two parties. -/
abbrev KDM (L : Nat) := (Z : Bytes) → (EphemData : Party → Bits) → Option (Vector Bool L)

def oneStep {L : Nat} (A : Auxiliary L) (FixedInfo : (Party → Bits) → Bits) : KDM L :=
  fun Z E => OneStep.KDM A Z (FixedInfo E)

/-- 5.8.2.2. -/
def twoStep {L : Nat} (X : Extraction) (o : Order) {mode : Mode} (salt : X.Salt) (IV : mode.IV)
    (FixedInfo : (Party → Bits) → Fixed) (h : 0 < L := by bound) : KDM L :=
  fun Z E => TwoStep.KDM X o Z ⟨L, IV, FixedInfo E, h⟩ salt

/-- 5.8.2: an item of information, of fixed length or after a counter of `w` bits. -/
inductive Item
  | fixed (bits : Bits)
  | counted (w : Nat) (Data : Bytes) (fits : Data.length < 2 ^ w)
  deriving DecidableEq

def Item.bits : Item → Bits
  | fixed bits => bits
  | counted _ Data fits => (bitsMsb (.ofNatLT Data.length fits)).toList ++ Sp80056c.bits Data

/-- 5.8.2: what a protocol specifies of an item, namely its format and the length that is fixed. -/
def Item.format : Item → Bool × Nat
  | fixed bits => (false, bits.length)
  | counted w .. => (true, w)

def concat (items : List Item) : Bits := items.flatMap Item.bits

/-- 5.8.2.1. -/
structure Subfields (α : Type) where
  (AlgorithmID PartyUInfo PartyVInfo : α)
  (SuppPubInfo SuppPrivInfo : Option α := none)

def Subfields.list {α : Type} (F : Subfields α) : List α :=
  [F.AlgorithmID, F.PartyUInfo, F.PartyVInfo] ++ F.SuppPubInfo.toList ++ F.SuppPrivInfo.toList

def Subfields.info {α : Type} (F : Subfields α) : Party → α
  | .U => F.PartyUInfo
  | .V => F.PartyVInfo

/-- 5.8.2.1.1. -/
def concatenation (F : Subfields (List Item)) : Bits := concat F.list.flatten

/-- 5.8.2.1.1: the requirements, where `required P` lists the identifier of `P` and the nonce that it has to give. -/
def Conforms (F : Subfields (List Item)) (required : Party → List Item) : Prop :=
  concat F.AlgorithmID ≠ [] ∧ (∀ P, concat (F.info P) ≠ [] ∧ required P ⊆ F.info P) ∧
  ∀ items ∈ F.SuppPubInfo.toList ++ F.SuppPrivInfo.toList, ∀ i ∈ items, i.format.1

/-- 5.8.2.1.2. -/
def asn1 (F : Subfields X690.Value) : Option Bits := (X690.Value.sequence F.list).encode.map bits

/-! ## 6 Categories of schemes -/

/-- Table 7. -/
inductive Subcategory
  | C2e2s | C2e0s | C1e2s | C1e1s | C0e2s
  deriving DecidableEq

namespace Subcategory

/-- Table 6: `i` in `C(ie, js)`. One ephemeral key pair is that of party U. -/
def i : Subcategory → Nat
  | C2e2s | C2e0s => 2
  | C1e2s | C1e1s => 1
  | C0e2s => 0

def ephemeral (c : Subcategory) : Party → Bool
  | .U => 1 ≤ c.i
  | .V => 2 ≤ c.i

/-- Table 7: `j` in `C(ie, js)`. One static key pair is that of party V. -/
def j : Subcategory → Nat
  | C2e2s | C1e2s | C0e2s => 2
  | C1e1s => 1
  | C2e0s => 0

def static (c : Subcategory) : Party → Bool
  | .U => 2 ≤ c.j
  | .V => 1 ≤ c.j

theorem static_of_not_ephemeral (c : Subcategory) (P : Party) : ¬c.ephemeral P → c.static P := by
  cases c <;> cases P <;> decide

end Subcategory

/-- Table 8. -/
inductive Primitive
  | DH | MQV
  deriving DecidableEq

structure Scheme where
  sub : Subcategory
  primitive : Primitive
  listed : primitive = .MQV → 1 ≤ sub.i ∧ ∀ P, sub.static P := by decide

/-! ## 5.9 Key confirmation -/

/-- 5.9: no key confirmation, unilateral from a provider, or bilateral. -/
inductive Direction
  | none | from (P : Party) | both

def Direction.provides : Direction → Party → Bool
  | none, _ => false
  | .from P, A => P = A
  | both, _ => true

/-- 5.9.1: a provider owns a static key pair. -/
def Direction.Allowed (d : Direction) (c : Subcategory) : Prop := ∀ P, d.provides P → c.static P

/-- 5.9.1: a party without an ephemeral key pair gives a nonce if it is party U (6.3) or a recipient. -/
def givesNonce (c : Subcategory) (d : Direction) (P : Party) : Bool :=
  -- 1.
  !c.ephemeral P && (P = .U || d.provides P.other)

def ascii (s : List Char) : Bits := s.flatMap fun c => bitsMsb (.ofNat 8 c.toNat)

/-- 5.9.2: the digit is 2 for bilateral key confirmation. -/
def message_string (d : Direction) (P : Party) : Bits :=
  -- 1., 2., 3.
  ascii ['K', 'C', '_', if d.provides P.other then '2' else '1', '_', if P = .U then 'U' else 'V']

/-- 5.9.1. -/
def Setting.EphemPubKey (S : Setting) (Q : S.Key) : Bits :=
  ((S.coordinates Q).1 :: (S.coordinates Q).2).flatMap fun x => bits (elementToBytes x)

def MacData (d : Direction) (ID EphemData : Party → Bits) (Text : Party → Bytes) (P : Party) : Bits :=
  -- 2.
  message_string d P ++ [ID, EphemData].flatMap (fun f => f P ++ f P.other) ++ bits (Text P)

/-- Table 5. -/
def HMAC (hash : ApprovedHash) : MAC where
  MacOutputBits := 8 * hash.L
  keyLength s μ := s ≤ μ ∧ μ ≤ 512
  max := upTo 256
  run K X :=
    if h : K.length < 2 ^ hash.B ∧ X.length < 2 ^ hash.B - 8 * hash.B then some ((HMAC_hash hash).PRF ⟨K, h.1⟩ X h.2)
    else none

def KMAC (v : Variant) (MacOutputBits : Nat) (S : Bits) (h : MacOutputBits < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    MAC where
  MacOutputBits := MacOutputBits
  keyLength s μ := s ≤ μ ∧ μ ≤ 512
  max := match v with | .KMAC128 => upTo 128 | .KMAC256 => upTo 256
  run K X :=
    if hK : K.length < 2 ^ 2040 then
      some (regrouped (v.KMAC (regroup K) · MacOutputBits (regroup S) (by simp; omega)) X)
    else none

def CMAC {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) (h : 112 ≤ 8 * n := by decide) : MAC where
  MacOutputBits := 128
  keyLength _ μ := μ = 8 * n
  max := upTo (8 * n) h
  run K X :=
    if _ : K.length = 8 * n then
      some (Sp80038b.CMAC (b := 128) (onBits (n := 16) (AES · (bytesOfBitsMsb (first _ K)))) X 128)
    else none

def AES_128_CMAC := CMAC Fips197.AES_128
def AES_192_CMAC := CMAC Fips197.AES_192
def AES_256_CMAC := CMAC Fips197.AES_256

/-- 5.9.3: the agreed parameters. -/
structure Confirmation where
  mac : MAC
  μ : Nat
  MacTagBits : Nat
  ID : Party → Bits
  Text : Party → Bytes

/-- 5.9.3: the requirements at the targeted security strength. -/
def Confirmation.Approved (C : Confirmation) (target : Nat) : Prop :=
  (∃ s ≤ C.mac.max.val, target ≤ s ∧ Supports C.mac.max s ∧ C.mac.keyLength s C.μ) ∧
  64 ≤ C.MacTagBits ∧ C.MacTagBits ≤ C.mac.MacOutputBits

section
variable (C : Confirmation) (d : Direction) {n : Nat} (DerivedKeyingMaterial : Vector Bool (C.μ + n))

/-- 5.9.1. -/
def Confirmation.MacKey : Vector Bool C.μ :=
  -- 3.
  .ofFn fun i => DerivedKeyingMaterial[i.castAdd n]

def Confirmation.KeyData : Vector Bool n := .ofFn fun i => DerivedKeyingMaterial[i.natAdd C.μ]

def Confirmation.MacTag (EphemData : Party → Bits) (P : Party) : Option Bits :=
  -- 4.
  C.mac.tag C.MacTagBits (C.MacKey DerivedKeyingMaterial) (MacData d C.ID EphemData C.Text P)

/-- 5.9.1: the keys that party A keeps, given the tag that it receives if the other party is a provider. -/
def Confirmation.accept (EphemData : Party → Bits) (A : Party) (received : d.provides A.other → Bits) :
    Except Error (Vector Bool n) :=
  -- 5.
  if ∀ h, C.MacTag d DerivedKeyingMaterial EphemData A.other = some (received h) then .ok (C.KeyData DerivedKeyingMaterial)
  else .error .unconfirmed

end

/-- 5.6.2.2.3.2: party A learns that the other party has its static private key. -/
def AssuresStatic (σ : Scheme) (d : Direction) (A : Party) : Prop := σ.sub.i = 1 ∧ A = .U ∧ d.provides A.other

/-- 5.6.2.2.4: party A learns that the other party has its ephemeral private key. -/
def AssuresEphemeral (σ : Scheme) (d : Direction) (A : Party) : Prop :=
  σ.sub = .C2e2s ∧ σ.primitive = .DH ∧ d.provides A.other

/-! ## 6 The actions of a party -/

variable {S : Setting} {σ : Scheme} {c : Subcategory} {d : Direction} {A : Party} {L : Nat}

/-- 6: a static and an ephemeral thing, each where party P has such a key pair. -/
structure Keys (c : Subcategory) (P : Party) (α β : Type) where
  static : c.static P → α
  ephemeral : c.ephemeral P → β

/-- 5.7.2.1.1, 5.7.2.1.2, 5.7.2.3.1, 5.7.2.3.2: the second key is the ephemeral one, or else the static one. -/
def Keys.second {P : Party} {α : Type} (k : Keys c P α α) : α :=
  if h : c.ephemeral P then k.ephemeral h else k.static (c.static_of_not_ephemeral P h)

/-- 6: the shared secret. With Diffie-Hellman primitives, `Z_e` comes from the second keys if there is an ephemeral
key, and `Z_s` from the static keys if there are two. -/
def Scheme.Z (σ : Scheme) (own : Keys σ.sub A (Pair S) (Pair S)) (peer : Keys σ.sub A.other S.Key S.Key) :
    Except Error Bytes :=
  if h : σ.primitive = .MQV then
    (S.MQV (own.static ((σ.listed h).2 _)).secret (peer.static ((σ.listed h).2 _)) own.second peer.second).map (·.toList)
  else do
    let Z_s ← if h : σ.sub.static A ∧ σ.sub.static A.other then
      (S.DH (own.static h.1).secret (peer.static h.2)).map (·.toList) else pure []
    let Z_e ← if 1 ≤ σ.sub.i then (S.DH own.second.secret peer.second).map (·.toList) else pure []
    pure (Z_e ++ Z_s)

/-- 6: what the parties have agreed upon. -/
structure Terms (S : Setting) (σ : Scheme) (L : Nat) where
  direction : Direction
  allowed : direction.Allowed σ.sub
  validation : Validation
  sufficient : S.Suffices validation
  kdm : KDM L

/-- 6: what party A has, and what it receives, where `none` has not arrived. -/
structure View (S : Setting) (c : Subcategory) (d : Direction) (A : Party) where
  own : Keys c A (Pair S) (Pair S)
  nonce : givesNonce c d A → Bits
  peer : Keys c A.other S.Key (Option S.Candidate)
  peerNonce : givesNonce c d A.other → Option Bits

/-- 6: a check that is made only under the condition `p`. -/
def provided {α : Type} (p : Bool) (x : p → Except Error α) : Except Error (p → α) :=
  if h : p then (x h).map fun a _ => a else .ok fun h' => absurd h' h

/-- 5.9.1: the ephemeral public key, or else the nonce, or else `Null`. -/
def ephemData {P : Party} (key : c.ephemeral P → S.Key) (nonce : givesNonce c d P → Bits) : Bits :=
  if h : c.ephemeral P then S.EphemPubKey (key h) else if h : givesNonce c d P then nonce h else []

/-- 6: the derived keying material, with the ephemeral data that key confirmation uses. -/
def actions (S : Setting) (σ : Scheme) {L : Nat} (t : Terms S σ L) (A : Party) (v : View S σ.sub t.direction A) :
    Except Error (Vector Bool L × (Party → Bits)) := do
  let key ← provided _ fun h => orElse .absent (v.peer.ephemeral h) >>= S.validate t.validation
  let nonce ← provided _ fun h => orElse .absent (v.peerNonce h)
  let Z ← σ.Z v.own ⟨v.peer.static, key⟩
  let E P := if P = A then ephemData (fun h => (v.own.ephemeral h).key) v.nonce else ephemData key nonce
  pure (← orElse .derivation (t.kdm Z E), E)

variable (D : FFC) {K : Fq} (E : Domain K)

/-- 6.1.1.1. -/
def dhHybrid1 :=
  -- 1., 2., 3., 4., 5., 6., 7., 8.
  @actions (ffc D) {sub := .C2e2s, primitive := .DH}

/-- 6.1.1.2. -/
def fullUnified :=
  -- 1., 2., 3., 4., 5., 6., 7., 8.
  @actions (ecc E) {sub := .C2e2s, primitive := .DH}

/-- 6.1.1.3. -/
def MQV2 :=
  -- 1., 2., 3., 4., 5., 6.
  @actions (ffc D) {sub := .C2e2s, primitive := .MQV}

/-- 6.1.1.4. -/
def fullMQV :=
  -- 1., 2., 3., 4., 5., 6.
  @actions (ecc E) {sub := .C2e2s, primitive := .MQV}

/-- 6.1.2.1. -/
def dhEphem :=
  -- 1., 2., 3., 4., 5.
  @actions (ffc D) {sub := .C2e0s, primitive := .DH}

/-- 6.1.2.2. -/
def ephemeralUnified :=
  -- 1., 2., 3., 4., 5.
  @actions (ecc E) {sub := .C2e0s, primitive := .DH}

/-- 6.2.1.1. -/
def dhHybridOneFlow :=
  -- 1., 2., 3., 4., 5., 6., 7.
  @actions (ffc D) {sub := .C1e2s, primitive := .DH}

/-- 6.2.1.2. -/
def onePassUnified :=
  -- 1., 2., 3., 4., 5., 6., 7.
  @actions (ecc E) {sub := .C1e2s, primitive := .DH}

/-- 6.2.1.3. -/
def MQV1 :=
  -- 1., 2., 3., 4., 5.
  @actions (ffc D) {sub := .C1e2s, primitive := .MQV}

/-- 6.2.1.4. -/
def onePassMQV :=
  -- 1., 2., 3., 4., 5.
  @actions (ecc E) {sub := .C1e2s, primitive := .MQV}

/-- 6.2.2.1. -/
def dhOneFlow :=
  -- 1., 2., 3., 4., 5.
  @actions (ffc D) {sub := .C1e1s, primitive := .DH}

/-- 6.2.2.2. -/
def onePassDH :=
  -- 1., 2., 3., 4., 5., 6.
  @actions (ecc E) {sub := .C1e1s, primitive := .DH}

/-- 6.3.1. -/
def dhStatic :=
  -- 1., 2., 3., 4.
  @actions (ffc D) {sub := .C0e2s, primitive := .DH}

/-- 6.3.2. -/
def staticUnified :=
  -- 1., 2., 3., 4., 5.
  @actions (ecc E) {sub := .C0e2s, primitive := .DH}

end Standards.Sp80056aSecond

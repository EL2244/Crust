import Spec.Points
import Gen.P384
import Gen.P521
import Gen.P384Lanes
import Gen.P521Lanes
import NistP.Cert.Shell.P521.Defs

/-! # The C programs

Gen/ holds code/c/maps.c as the reader of C (TCB/ReadC.lean) gives it: a table of functions from words to words, in which
the routines of library.h are left open. `Implements F code` says that `F` gives each function of the table its meaning.
`sub x o k` are the k words of x from o on, and `val r` reads words as digits in radix 2^r. -/
namespace HashToGroup.Code
open Standards Sp800186 Isa NistP.Word Isa.Word
open NistP.Shell (val sub word)
open Rfc8017 (OS2IP I2OSP)
open Sec1 (clog2)

/-- The text for one curve, and the format of its field elements. -/
structure Build where
  code : Table
  names : List String
  curve : String
  suffix : String            -- of the names of the field routines
  L : ℕ                      -- bytes of an element
  n : ℕ                      -- its words
  radix : ℕ
  pair : ℕ                   -- words of two elements side by side
  mag : ℕ → List W → Prop    -- magnitude
  loose : List W → Prop      -- what products and reductions take
  plain : List W → Prop      -- what from_words takes

def B384 : Build :=
  ⟨HashToGroup.C384.code, HashToGroup.C384.code.names, "384", "portable", 48, 6, 64, 12, fun _ a => val 64 a < P384.p, fun _ => True,
    fun w => val 64 w < P384.p⟩
def B521 : Build :=
  ⟨HashToGroup.C521.code, HashToGroup.C521.code.names, "521", "portable", 66, 9, 58, 18, NistP.Shell.P521.Cls, NistP.Shell.P521.Cls 8,
    fun _ => True⟩

/-- The text with -DBACKEND_IFMA, in which every power runs on a pair. -/
def B384Lanes : Build :=
  { B384 with code := HashToGroup.C384Lanes.code, names := HashToGroup.C384Lanes.code.names, suffix := "x86", pair := 16 }
def B521Lanes : Build :=
  { B521 with code := HashToGroup.C521Lanes.code, names := HashToGroup.C521Lanes.code.names, suffix := "x86", pair := 56 }

/-- One byte to a word. -/
def words (b : Bytes) : List W := b.map (·.setWidth 64)

def mask (c : Bool) : W := if c then .allOnes 64 else 0

/-- A format for two elements side by side. -/
structure Pairs (p : ℕ) where
  mag : ℕ → List W → Prop
  mono : ∀ {i j x}, mag i x → i ≤ j → mag j x
  value : List W → GF p × GF p

variable {p : ℕ} [NeZero p] (B : Build) (F : Calls)

/-- A function of the maps, the runs or the symbol, and a field routine (code/c/field), by name. -/
def Build.own (f : String) : List W → List W := F.fn (B.names.idxOf s!"p{B.curve}_{f}")
def Build.lib (f : String) : List W → List W := F.fn (B.names.idxOf s!"fastp{B.curve}_{f}_{B.suffix}")

/-- Operand or result number i, among elements. -/
def Build.at (x : List W) (i : ℕ) : List W := sub x (i * B.n) B.n
def Build.at2 (x : List W) (i : ℕ) : List W := sub x (i * B.pair) B.pair
/-- The element that limbs stand for, and the one that 64-bit words stand for. -/
def Build.fe (p : ℕ) [NeZero p] (a : List W) : GF p := .ofNat p (val B.radix a)
def num (p : ℕ) [NeZero p] (w : List W) : GF p := .ofNat p (val 64 w)

/-- `r` has magnitude m and stands for v. -/
def Build.Is (m : ℕ) (r : List W) (v : GF p) : Prop := B.mag m r ∧ B.fe p r = v
/-- `w` is the representative of v in 64-bit words. -/
def IsNum (w : List W) (v : GF p) : Prop := val 64 w = v.val

/-- What the maps need of the field routines. On P-384, fe_tighten serves as fe_to_words. -/
structure Library (p : ℕ) [NeZero p] : Prop where
  mul : ∀ x, B.loose (B.at x 0) → B.loose (B.at x 1) →
    B.Is 1 (B.at (B.lib F "fe_mul" x) 0) (B.fe p (B.at x 0) * B.fe p (B.at x 1))
  sqr : ∀ x, B.loose (B.at x 0) → B.Is 1 (B.at (B.lib F "fe_sqr" x) 0) (B.fe p (B.at x 0) ^ 2)
  add : ∀ x i j, B.mag i (B.at x 0) → B.mag j (B.at x 1) → i + j ≤ 63 →
    B.Is (i + j) (B.at (B.lib F "fe_add" x) 0) (B.fe p (B.at x 0) + B.fe p (B.at x 1))
  diff : ∀ x i, B.mag i (B.at x 0) → B.mag 1 (B.at x 1) → i + 2 ≤ 63 →
    B.Is (i + 2) (B.at (B.lib F "fe_sub" x) 0) (B.fe p (B.at x 0) - B.fe p (B.at x 1))
  is_zero : ∀ x, B.loose (B.at x 0) → word (B.lib F "fe_is_zero" x) 0 = mask (B.fe p (B.at x 0) = 0)
  to_words : ∀ x, B.loose (B.at x 0) →
    IsNum (B.at (B.lib F (if B.radix = 64 then "fe_tighten" else "fe_to_words") x) 0) (B.fe p (B.at x 0))
  from_words : ∀ x, B.plain (B.at x 0) →
    B.Is 1 (B.at (B.lib F "fe_from_words" x) 0) (.ofNat p (val 64 (B.at x 0) % 2 ^ clog2 p))
  from_bytes : ∀ x b, sub x 0 B.L = words b → val 64 (B.at (B.lib F "words_from_bytes" x) 0) = OS2IP b
  to_bytes : ∀ x b, I2OSP (val 64 (B.at x 0)) B.L = some b → word x B.n = mask true →
    sub (B.lib F "words_to_bytes" x) 0 B.L = words b.toList

/-- What they need of symbol.c. At zero, the results are still a mask and a number below p. -/
structure Symbols (p : ℕ) [NeZero p] : Prop where
  one : ∀ x, val 64 (B.at x 0) < p →
    ∃ c, word (B.own F "is_square" x) 0 = mask c ∧ (num p (B.at x 0) ≠ 0 → c = IS_SQUARE (num p (B.at x 0)))
  two : ∀ x, val 64 (B.at x 0) < p → val 64 (B.at x 1) < p → ∀ i < 2,
    ∃ c, word (B.own F "is_square2" x) i = mask c ∧ (num p (B.at x i) ≠ 0 → c = IS_SQUARE (num p (B.at x i)))
  inv : ∀ x, val 64 (B.at x 0) < p →
    ∃ c v, word (B.own F "invert_is_square" x) B.n = mask c ∧ IsNum (B.at (B.own F "invert_is_square" x) 0) v ∧
      (num p (B.at x 0) ≠ 0 → c = IS_SQUARE (num p (B.at x 0)) ∧ v = (num p (B.at x 0))⁻¹)

/-- What they need of runs.c, for counts from 1 to 1024. -/
structure Runs (Q : Pairs p) : Prop where
  sqr : ∀ x k, B.mag 1 (B.at x 0) → (word x B.n).toNat = k → 0 < k → k ≤ 1024 →
    B.Is 3 (B.at (B.own F "run_sqr" x) 0) (B.fe p (B.at x 0) ^ 2 ^ k)
  load : ∀ x, B.loose (B.at x 0) → B.loose (B.at x 1) →
    Q.mag 1 (B.at2 (B.own F "pair_load" x) 0) ∧
      Q.value (B.at2 (B.own F "pair_load" x) 0) = (B.fe p (B.at x 0), B.fe p (B.at x 1))
  store : ∀ x, Q.mag 3 (B.at2 x 0) →
    B.Is 3 (B.at (B.own F "pair_store" x) 0) (Q.value (B.at2 x 0)).1 ∧
      B.Is 3 (B.at (B.own F "pair_store" x) 1) (Q.value (B.at2 x 0)).2
  mul : ∀ x, Q.mag 3 (B.at2 x 0) → Q.mag 3 (B.at2 x 1) →
    Q.mag 1 (B.at2 (B.own F "pair_mul" x) 0) ∧ Q.value (B.at2 (B.own F "pair_mul" x) 0) =
      ((Q.value (B.at2 x 0)).1 * (Q.value (B.at2 x 1)).1, (Q.value (B.at2 x 0)).2 * (Q.value (B.at2 x 1)).2)
  sqr2 : ∀ x k, Q.mag 1 (B.at2 x 0) → (word x B.pair).toNat = k → 0 < k → k ≤ 1024 →
    Q.mag 3 (B.at2 (B.own F "pair_run_sqr" x) 0) ∧ Q.value (B.at2 (B.own F "pair_run_sqr" x) 0) =
      ((Q.value (B.at2 x 0)).1 ^ 2 ^ k, (Q.value (B.at2 x 0)).2 ^ 2 ^ k)

/-- `F` is a meaning of the text in which the open routines keep their contracts. -/
structure Linked (p : ℕ) [NeZero p] : Prop where
  text : Implements F B.code
  library : Library B F p
  symbols : Symbols B F p
  runs : ∃ Q : Pairs p, Runs B F Q

/-- The routines that the table leaves open, and those that have a contract. -/
def Build.left : List String := (B.names.zip B.code).filterMap fun e => if e.2.isNone then some e.1 else none
def Build.libName (f : String) : String := s!"fastp{B.curve}_{f}_{B.suffix}"
def Build.bound : List String :=
  ["fe_mul", "fe_sqr", "fe_add", "fe_sub", "fe_is_zero", if B.radix = 64 then "fe_tighten" else "fe_to_words", "fe_from_words",
    "words_from_bytes", "words_to_bytes"].map B.libName ++
  ["is_square", "is_square2", "invert_is_square", "run_sqr", "pair_load", "pair_store", "pair_mul", "pair_run_sqr"].map
    fun f => s!"p{B.curve}_{f}"

/-- The names are those of the entries, and exactly those of `l` are open. -/
def Build.Leaves (l : List String) : Prop := B.names.length = B.code.length ∧ B.names.Nodup ∧ B.left.Perm l

/-! ## Results -/

/-- Result number j is the triple T, in loose elements. -/
def Build.Triple (y : List W) (j : ℕ) (T : Triple p) : Prop :=
  B.Is 8 (B.at y (3 * j)) T.1 ∧ B.Is 8 (B.at y (3 * j + 1)) T.2.1 ∧ B.Is 8 (B.at y (3 * j + 2)) T.2.2

/-- (x Z : y Z : Z) with Z ≠ 0 for a point (x, y), and (0 : Y : 0) with Y ≠ 0 for the identity. -/
def Stands : Triple p → Option (GF p × GF p) → Prop
  | (X, Y, Z), none => X = 0 ∧ Y ≠ 0 ∧ Z = 0
  | (X, Y, Z), some (x, y) => X = x * Z ∧ Y = y * Z ∧ Z ≠ 0

/-- Result number j is a triple for the point P. -/
def Build.Projective (y : List W) (j : ℕ) (P : Option (GF p × GF p)) : Prop := ∃ T, B.Triple y j T ∧ Stands T P

/-- Result number j is x and y in big-endian bytes, and zeros for the identity. -/
def Build.Affine (y : List W) (j : ℕ) (P : Option (GF p × GF p)) : Prop :=
  ∃ a b, I2OSP (P.getD (0, 0)).1.val B.L = some a ∧ I2OSP (P.getD (0, 0)).2.val B.L = some b ∧
    sub y (2 * B.L * j) (2 * B.L) = words (a.toList ++ b.toList)

/-- A function on bytes. -/
def Build.run (f : String) (b : Bytes) : List W := B.own F f (words b)

/-- Result number j of both entries of the map f is the point P. -/
def Build.Map (f : String) (b : Bytes) (j : ℕ) (P : Option (GF p × GF p)) : Prop :=
  B.Projective (B.run F (f ++ "_projective") b) j P ∧ B.Affine (B.run F (f ++ "_affine") b) j P

/-- A statement on both texts for a curve, and on all four. -/
def On384 (S : Build → Calls → Prop) : Prop := ∀ B ∈ [B384, B384Lanes], ∀ F, Linked B F P384.p → S B F
def On521 (S : Build → Calls → Prop) : Prop := ∀ B ∈ [B521, B521Lanes], ∀ F, Linked B F P521.p → S B F
def OnAll (S : ∀ {p : ℕ} [NeZero p], Weierstrass (GF p) → Build → Calls → Prop) : Prop := On384 (S E384) ∧ On521 (S E521)

end HashToGroup.Code

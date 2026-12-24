import Standards.Basic

/-!
# SP 800-38E, The XTS-AES Mode for Confidentiality on Storage Devices (January 2010), second text

The mode is approved by reference to IEEE Std 1619-2007. What the Recommendation says itself concerns the shape
of a data unit: its length, and where its last two parts are stored.
-/
namespace Standards.Sp80038eSecond

/-- 3: the length of a data unit, one or more complete blocks and the bits of a partial block, if there is one. -/
structure Length where
  complete : Nat
  rest : Fin 128
  nonempty : 1 ≤ complete

/-- 3. -/
def Length.bits (l : Length) : Nat := 128 * l.complete + l.rest.val

/-- 4: the number of blocks that a data unit occupies. -/
def Length.blocks (l : Length) : Nat := if l.rest = 0 then l.complete else l.complete + 1

/-- 4: the key sizes, 256 and 512 bits. -/
inductive Key
  | XTS_AES_128 (K : Vector Bool 256)
  | XTS_AES_256 (K : Vector Bool 512)

/-- 4: the procedures that an instance implements. -/
inductive Procedures
  | enc
  | dec
  | both

/-- 4: the three elements. -/
structure Instance where
  key : Key
  length : Length
  procedures : Procedures

/-- 4: the requirement that the Recommendation adds. -/
def Length.Allowed (l : Length) : Prop := l.blocks ≤ 2 ^ 20

/-- 4: an implementation is given by the instances that it supports. `IEEE` stands for Clauses 1 to 6 of the
standard. -/
def Conforms (IEEE supported : Instance → Prop) : Prop := ∀ x, supported x → x.length.Allowed ∧ IEEE x

/-- 5: a data unit that ends in a partial block of `r` bits, with `m = k + 1`. -/
structure Stealing (k r : Nat) where
  leading : Vector (Vector Bool 128) k
  lastComplete : Vector Bool 128
  partialBlock : Vector Bool r
  proper : 0 < r ∧ r < 128

variable {k r : Nat}

/-- 5: the order of the standard, and the alternative order with `C_(m-1)` and `C_m` swapped. -/
def Stealing.standard (C : Stealing k r) : Vector Bool (k * 128 + 128 + r) :=
  C.leading.flatten ++ C.lastComplete ++ C.partialBlock

def Stealing.alternative (C : Stealing k r) : Vector Bool (k * 128 + r + 128) :=
  C.leading.flatten ++ C.partialBlock ++ C.lastComplete

end Standards.Sp80038eSecond

import Validator.ValidatorParts.Row
import Validator.ValidatorParts.Coin
/-! Where the words and the calls of a group's program lie. -/
namespace ByteValidator
/-- A symbol at byte o; word i of a message (after nx); port word j. -/
def sym (s : Str) (o : Nat) : F := sy (val (sl s o 2))
def kw (s : Str) (i : Nat) : F := phi (F.word s (2 + i))
def pw (c1 rt : Str) (j : Nat) : F := phi (if j < 106 then F.word c1 (4 + j) else F.word rt (j - 106))
namespace Tables
variable (T : Tables)
def NP3 : Nat := 5 * T.m3 - 4
def DL : Nat := 93 + T.m3
def PW : Nat := 2032 + T.NP3
def PAL : Nat := T.PW + 112
def PRC : Nat := T.PAL + 1664
def PT : Nat := T.PRC + 192
def PS : Nat := T.PT + 1792
def PU : Nat := T.PS + T.DL
def PC : Nat := (T.PU + T.DL + 3) / 4 * 4
/-- Slots 8 .. 8 + ns - 1 are hashed. -/
def ns : Nat := 56 + (T.g.size + 3) / 4 * 4
end Tables
end ByteValidator

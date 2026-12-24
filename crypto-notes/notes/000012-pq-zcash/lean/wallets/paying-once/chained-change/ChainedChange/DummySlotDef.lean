import LedgerRules.Facts
/-! The dated dummy spend as a slot. Row: ws = [th, nk, rcm], ns = [b]. i = true (D): b is in the key; i = false (O): b is in alpha. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.dk := 137
abbrev DomainTagNumber.da := 138
namespace DummySlotRows
variable {W N B : Type} (A : Alg W N B) (i : Bool)
def dkIn (nk q rc : W) (b : N) : List W := [nk, q, rc] ++ if i then [A.n b] else []
def dkOf (nk q rc : W) (b : N) : W := A.H DomainTagNumber.dk (dkIn A i nk q rc b)
variable (r : Row W N B)
def th : W := r.ws.getD 0 A.z
def nk : W := r.ws.getD 1 A.z
def rc : W := r.ws.getD 2 A.z
def b : N := r.ns.getD 0 (A.cN 0)
def key (q : W) : W := dkOf A i (nk A r) q (rc A r) (b A r)
def aIn (q : W) : List W := [th A r, key A i r q] ++ if i then [] else [A.n (b A r)]
def a (q : W) : W := A.H DomainTagNumber.da (aIn A i r q)
def chk (x : N) : Cks W N B := [(.slot 39, .isT A.tt (A.le (b A r) x))]
end DummySlotRows
def virtD (i : Bool) : Virt where
  on := true
  shape := (3, 1, 0, 0)
  a A q r := DummySlotRows.a A i r q
  g A _ _ _ := (A.z, A.z)
  leaf A _ _ _ := (A.cB false, A.z)
  key A q _ r := (A.tt, DummySlotRows.key A i r q, DummySlotRows.b A r)
  chk A _ x r := DummySlotRows.chk A r x
end LedgerRules.ChainCircuits

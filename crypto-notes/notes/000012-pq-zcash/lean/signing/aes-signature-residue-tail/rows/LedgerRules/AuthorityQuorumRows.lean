import Radius
import LedgerRules.RecursiveNode
/-! Authority instance: t of n hidden, r signature rows. au = H((t, alg, d), root of the leaves H(key, w), hv);
    rows 0..t-1 stand at rising places, later rows repeat; every row shows (key, msg) at a port. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev au := 192
abbrev kn := 193
abbrev kl := 194
abbrev kw := 195
end DomainTagNumber
section
variable {W N B : Type} (A : Alg W N B)
def Row.key (r : Row W N B) : W := r.ws.headD A.z
def Row.place (r : Row W N B) : N := A.bits (r.path.map (·.1))
def Row.under (r : Row W N B) (kr : W) : Ck × Chk W N B := (.slot 58, .eqW A.tt (A.climb DomainTagNumber.kn (A.H DomainTagNumber.kl r.ws) r.path) kr)
/-- the number that the policy word carries for signer alg -/
def algW (alg : UInt64) : UInt64 := rung(alg, alg + 8)
def auOf (alg : UInt64) (d : Nat) (t : N) (ws : List W) : W := A.H DomainTagNumber.au (A.pk t (A.cN (algW alg)) (A.cN (.ofNat d)) (A.cN 0) :: ws)
/-- j = number of the row, p = the place before -/
def rise (t : N) (kr : W) : Nat → N → List (Row W N B) → Cks W N B
  | j, _, [] => [(.slot 60, .isT (A.lt (A.cN (.ofNat j)) t) (A.cB false))]
  | j, p, r :: l => r.under A kr :: (.slot 59, .isT (A.lt (A.cN (.ofNat j)) t) (A.lt p (r.place A))) :: rise t kr (j + 1) (r.place A) l
/-- head row: words kr, hv; number t -/
def quorumMet (alg : UInt64) (d : Nat) (au : W) : List (Row W N B) → Cks W N B
  | h :: r :: l => let t := h.ns.headD (A.cN 0)
    (.slot 57, .eqW A.tt au (auOf A alg d t h.ws)) :: r.under A (h.key A) :: rise A t (h.key A) 1 (r.place A) l
  | _ => [(.slot 57, .isT A.tt (A.cB false))]
/-- the signatures that the rows must carry -/
def ports (msg : W) (rows : List (Row W N B)) : List (W × W) := rows.tail.map fun r => (r.key A, msg)
end
variable {W : Type} (o : Ops W)
structure Quo (W : Type) where
  t : UInt64
  ks : List (W × W)   -- key, second word of the leaf
  hv : W
def Quo.lv (p : Quo W) : List W := p.ks.map fun k => o.H DomainTagNumber.kl [k.1, k.2]
def Quo.au (d : Nat) (p : Quo W) (alg : UInt64 := 1) : W := auOf (val o) alg d p.t [root o DomainTagNumber.kn d (p.lv o), p.hv]
def Quo.row (d : Nat) (p : Quo W) (i : Nat) : Row W UInt64 Bool := let k := p.ks.getD i (zero o, zero o); ⟨[k.1, k.2], [], [], pathOf o DomainTagNumber.kn d (p.lv o) i⟩
/-- s = places of the members that signed, rising; the last one fills the remaining rows -/
def Quo.rows (r d : Nat) (p : Quo W) (s : List Nat) : List (Row W UInt64 Bool) :=
  ⟨[root o DomainTagNumber.kn d (p.lv o), p.hv], [p.t], [], []⟩ :: (s ++ List.replicate (r - s.length) (s.getLastD 0)).map (p.row o d)
/-- one member; the second word comes from the seed (a hash of sd) -/
def solo (sd k : W) : Quo W := ⟨1, [(k, o.H DomainTagNumber.kw [sd])], zero o⟩
/-- r rows, up to 2^d members, alg names the leaf's format; r (d + 1) + 2 calls and 2 r - 1 adders beside the rows -/
def quorum (r d : Nat) (alg : UInt64 := 1) : Auth where
  shape := (2, 1, 0, 0) :: .replicate r (2, 0, 0, d)
  met A au _ := quorumMet A alg d au
  ports A _ := ports A
  au o sd := (solo o sd (o.H DomainTagNumber.key [sd])).au o d alg
  sign o sd _ := (solo o sd (o.H DomainTagNumber.key [sd])).rows o r d [0]
end LedgerRules.ChainCircuits

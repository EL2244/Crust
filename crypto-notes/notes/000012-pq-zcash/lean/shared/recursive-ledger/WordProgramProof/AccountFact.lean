import LedgerRules.AuthorityOrdering
/-! The account fact: Lcore, the account, r rows (key, token key tk, al; path). The word m is free. Its item is the chain over `blocks`. -/
namespace LedgerRules.ChainCircuits
variable {W N B : Type} (A : Alg W N B)
abbrev Row.tk (r : Row W N B) : W := r.snd A
def Row.al (r : Row W N B) : W := r.ws.tail.tail.headD A.z
def Row.lf (r : Row W N B) : W := A.H DomainTagNumber.kl [r.key A, r.tk A]
def Row.up (r : Row W N B) (g : B) (kr : W) : Ck × Chk W N B := (.slot 58, .eqW g (A.climb DomainTagNumber.kn (r.lf A) r.path) kr)
def riseE (hd : B) (t : N) (kr : W) : Nat → N → List (Row W N B) → Cks W N B
  | j, _, [] => [(.slot 60, .isT (A.lt (A.cN (.ofNat j)) t) (A.cB false))]
  | j, p, r :: l => let g := A.and hd (A.lt (A.cN (.ofNat j)) t)
    r.up A g kr :: (.slot 59, .isT g (A.lt p (r.place A))) :: riseE hd t kr (j + 1) (r.place A) l
def eMet (alg : UInt64) (d : Nat) (hd : B) (au : W) : List (Row W N B) → Cks W N B
  | h :: r :: l => let t := h.ns.headD (A.cN 0)
    (.slot 57, .eqW A.tt au (auOf A alg d t h.ws)) :: r.up A hd (h.key A) :: riseE A hd t (h.key A) 1 (r.place A) l
  | _ => [(.slot 57, .isT A.tt (A.cB false))]
def OIn.cksE (P : Par) (d : Nat) (i : OIn W N B) : Cks W N B :=
  (Lcore A P i.1 i.2.1 ++ [(.slot 41, .eqN i.2.1.hd i.1.k i.2.1.lo), (.slot 42, .isT A.tt (A.lt i.2.1.hi (A.cN 65536)))]) ++ eMet A 1 d i.2.1.hd i.2.1.au i.2.2
/-- the two blocks under c_0 -/
def SPub.head (x : SPub W N) (m : W) : List (W × W) := [(x.A, m), (A.n x.k, x.Ap)]
/-- the blocks after the tag block -/
def OIn.blocks (i : OIn W N B) : List (W × W) := i.1.head A i.1.m ++ i.2.2.tail.map fun r => (r.al A, r.tk A)
/-- a chain of inner steps -/
def chn (f : α → α → α → α) : α → List α → α
  | k, a :: b :: l => chn f (f k a b) l
  | k, _ => k
end LedgerRules.ChainCircuits

import SharedAccounts.AccountFounding
/-! SEVERAL HOSTS: dated strings, slot addresses, the watch list. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (d tf : Nat) (sd : W)
/-- address index: slot, place, counter -/
def adr (k p ct : Nat) : Nat := (k * 256 + p) * 16 + ct
/-- the word on pages and handles; it reads the slot -/
def fpS (pk : W) (k : U) (X : W) : W := o.H tf [pk, u (val o) P (.slot 130) ((val o).n k), X]
/-- what a HOST runs to issue (no seed); out: address and fp* -/
def issue (c : Card W) (k : U) (p ct : Nat) (vf mk0 : W) (e : U) (pt : Path W Bool) : Option (W × W) :=
  if !c.single && (P.off (.slot 152) || c.vr == o.H DomainTagNumber.vr [vf, mk0]) && pt.length == P.dI + P.dH && (P.off (.slot 128) || p < c.n && ct < 16)
  then let pk := c.pk o P d (zero o) (adr k.toNat p ct); some (pk, fpS o P tf pk k ((val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt)) else none
/-- SHOW on the device: the tag, then the same -/
def shwDevice (c : Card W) (en : W) (k : U) (p ct : Nat) (vf mk0 : W) (e : U) (pt : Path W Bool) : Option (W × W) :=
  if P.off (.slot 151) || en == c.tag o d sd then issue o P Hs d tf c k p ct vf mk0 e pt else none
/-- the payer's host: a node past the prefix is not 0 -/
def hostOkPast (X rt : W) (L : List W) (k g : Nat) : Bool :=
  hostOk o P X rt L k g && L.length ≤ 2 ^ (P.dH - g) && (P.off (.slot 129) || (L.drop k).any (· != zero o))
/-- what every host derives: F in block f, tip t -/
def watch (g n f t : Nat) : List Nat := (List.range' (f / 2 ^ g + 1) (t / 2 ^ g - f / 2 ^ g)).flatMap fun k => (List.range n).flatMap fun p => (List.range 16).map (adr k p)
end LedgerRules.ChainCircuits

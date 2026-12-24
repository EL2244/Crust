import WordProgramProof.AccountFact
import LedgerRules.ClosedConfiguration
/-! The link relation as a statement on limb terms, and the check of the link circuit file. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits TowerField Leaf
/-- checks; the blocks stand in the place of ports -/
def eR (P : LedgerRules.ChainCircuits.Par) (r d : Nat) : Rel Ck := relOf P .oin (OIn.blank P r d) (fun A i => OIn.cksE A P d i) (fun A _ => A.z) fun A i => OIn.blocks A i
/-- the public word is the chain from k over the blocks; no port -/
def Rel.chain (R : Rel ν) (cv : Nat → Dg) (k : Dg) : Stm := ⟨(R.stm cv).zs, (chn (callT 64 0) (mapD cs k) (R.port (tmAlg cv) vars)).l, []⟩
namespace Cfg
variable (c : Cfg)
def LP (P : LedgerRules.ChainCircuits.Par) : Stm := (eR P c.r c.d).chain c.cv (c.cv 202)
def sndL (ex : ByteArray) (p : Prog) (L : Lay) : Bool := let x := parse ex; let T := table x 8192; exact ex && CompiledCircuits.check T x.NB (c.LP c.P) (index T).find p L
def fulL (ex : ByteArray) (p : Prog) (a : Adv) : Bool := full (table (parse ex) 8192) [(c.LP c.P, p)] a
/-- same rows in c0 and ex, sound, complete; p, L, a are advice -/
def checkE (c0 ex : ByteArray) (p : Prog) (L : Lay) (a : Adv) : Bool :=
  c.ok && (0 < c.r ∧ c.r ≤ 12) && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && c.sndL ex p L && c.fulL ex p a
end Cfg
end CompiledCircuits

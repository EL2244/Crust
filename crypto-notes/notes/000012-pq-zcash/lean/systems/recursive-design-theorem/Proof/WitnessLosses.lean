import Proof.ReadPrimitives
import RecursiveGate.ClosedInstance
import LedgerRules.RegistryPoolFrame
/-! From witnesses to the losses of the specification. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam CompiledCircuits CompiledCircuits.Cfg List
def toC (m : Msg) : LedgerRules.Safe.Call W4 := (m.1, m.2.map toW)
/-- the messages of the claims: N.calls spells them -/
def Claims.msgs (c : Cfg) (N : Claims) (ch : Chain) : List Msg := N.notes.flatMap (fun o => o.msgs c ++ (List.range (ch.len / 2 ^ c.lgE + 2)).map (o.nfm c)) ++
  N.signed.flatMap (·.msgs c) ++ N.plans.flatMap (·.msgs c) ++ N.accts.flatMap (·.msgs c)
theorem Claims.calls_eq (c N ch) : Claims.calls c N ch = (Claims.msgs c N ch).flatMap fun m => (m.run c).1 := rfl
/-- tags in ledgerTag, 1 to 8 words -/
def MsgsOk : Prop := ∀ c N ch, ∀ m ∈ Claims.msgs c N ch, ledgerTag m.1 ∧ m.2 ≠ [] ∧ m.2.length ≤ 8
variable (c : Cfg) (o : LedgerRules.Ops W4) (P : Par) (Hs : Hist) (F : Fam o P Hs)
/-- the family hashes as the specification does -/
structure Wired : Prop where
  H : ∀ t l, ledgerTag t → l ≠ [] → l.length ≤ 30 → o.H t (l.map toW) = toW (ReadStatement.H c t l)
  num : o.num = numW
  E : P.lgE = c.lgE
  C : ∀ t, (F.at' t).C = 4
  nf : ∀ k j, Hs.Nf (LedgerRules.ChainCircuits.val o) k j = o.H DomainTagNumber.nf [k, zero o, (LedgerRules.ChainCircuits.val o).n j] ∧ (F.N 0).nfC k j ⊆ [(DomainTagNumber.nf, [k, zero o, (LedgerRules.ChainCircuits.val o).n j])]
/-- no bundle is past its expiry or its epoch -/
def Timely (ch : Chain) : Prop := ∀ b ∈ ch.bodies, (0 < b.s.till → b.t ≤ b.s.till) ∧ b.t < (b.x + 2) * 2 ^ c.lgE
def Loss (N : Claims) (ch : Chain) (Sg : W → W → Prop) : Prop := ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch ∨ N.Thf c ch Sg
/-- for every wired family, timely chain and fitting claims whose messages lie in D: a witness and signatures that pass on D leave no loss -/
def NoLoss : Prop := ∀ c o P Hs (F : Fam o P Hs) Sg Ver D ca (N : Claims), Wired c o P Hs F → Timely c (toChain ca) → N.Fits → (N.msgs c (toChain ca)).map toC ⊆ D →
  WitS F Sg D ca → (∀ x, Sg x → SgQ o 4 1 Ver D x) → ¬ Loss c N (toChain ca) fun k m => Ver (toW k, toW m)
def WiredR : Prop := ∀ c (F : Fam (opsR c) (dial c).P (hsR c)) h, (dial c).chid = toW c.chid → (∀ t, (F.p t).C = 4) → (F.N 0).nfC = ((fam (cs := fun _ => dial c) h QuadByteHash.p12).N 0).nfC → Wired c _ _ _ F
def TimelyR : Prop := ∀ c ch s, (∀ t : ℕ, (dial c).next (dial c) = true) → NodeO (opsR c) (dial c).P (hsR c) (schC fun _ => dial c) (lane0 (dial c).P) ch s → Timely c (toChain ch)
/-- a signer's row of a table whose block calls are in C: its signature passes on C alone -/
def SigOn : Prop := ∀ c (z : DerivationTables.Fs) i w (C : Set Call) k m, (dial c).Sb.id = toD (setId c) → DerivationTables.wide i = false → DerivationTables.rowsOk (S := shpR) (dial c) z.b z.d i = true → DerivationTables.Rows (S := shpR) z.b z.d.xb i w →
  (∀ u ∈ RecursiveGate.blkC (capR i) w, ofCu u ∈ C) → ∀ σ ∈ DerivationTables.sgs (dial c) z.d i w, (dial c).G.Met realC ((toD k).l ++ (toD m).l) σ → ∃ g, On real C (verify c · k m g)
end ReadStatement

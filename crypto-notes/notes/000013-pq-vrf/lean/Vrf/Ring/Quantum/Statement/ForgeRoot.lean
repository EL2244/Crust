import Vrf.Ring.Quantum.Statement.Ciphered
import Vrf.Ring.Quantum.Statement.Twins
/-! # Extraction beside simulated proofs, and forging under a root

In the ideal world public keys are uniform strings, which no key opens. So the path that is extracted from a forgery is stray. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom Fintype
open Quantum (Tabled)
namespace Scheme
variable {W : Ideal.World} {K X M V Y G α : Type} {RG : G → Type} {S : Scheme W K X M V} (T : S.Told) (O : S.Opener)
/-- **ε_se:** an accepted proof, under the simulator's answers, of a statement that was not simulated and from which the extractor gives no
witness. The extractor reads the oracles as they are. -/
def Told.missed (E : Env G RG) (E₀ : Env S.Z S.RZ) (B : S.Wants RG Unit (S.St × S.Pf)) : ℝ := (S.wide E E₀).Pr do
  let r ← B.serve T.bare (T.start, [])
  let x ← S.full r.1.1
  let ok ← own ((S.Γ.verify x r.1.2).via (T.ask (fun _ => none) r.2.1))
  let w ← own ((O.extract x r.1.2).via O.expand)
  pure (ok = true ∧ r.1.1 ∉ r.2.2 ∧ ¬ ∃ w' ∈ w, S.rel x w')
def ofWide : (c : (W.Z ⊕ X × V) ⊕ S.Z) → Prog _ (S.Hashes Y) (Two (Two W.R (Outs X V Y)) S.RZ c)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inl (.inr a) => .ask (.inr a) .ret | .inr z => .ask (.inl (.inr z)) .ret
variable [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] (L : S.Listed) {U : ℕ}
/-- **The ideal run:** uniform public keys and values, and simulated proofs. -/
def Listed.ideal (A : L.Player Y U α) : Prog _ (S.Hashes Y) α :=
  (Prod.fst <$> (L.plays (S.lying U Y) A).serve T.bare (T.start, [])).via ofWide
/-- The forger's claim, for the finder of stray paths. -/
def Listed.forged (A : L.Player Y U (L.vrf Y).Claim) : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim) := (fun c => [c]) <$> L.ideal T A
/-- The claim's list, and those on which members were asked to prove. -/
def Listed.provedOn (A : L.Player Y U (L.vrf Y).Claim) : L.Player Y U (List V × List (List V)) := fun pk =>
  (fun r => (r.1.1, (Core.System.acts r.2).filterMap fun | (.prove _ l .., _) => some l | _ => none)) <$> (A pk).serve L.noting []
/-- The budgets of the forged claim and of the lister. -/
def Listed.Forged (A : L.Player Y U (L.vrf Y).Claim) (q d h n : ℕ) : Prop := let B := (L.ideal T (L.provedOn A)).via toSide
  Leaves (·.length ≤ 1) (L.forged T A) ∧ (∀ E : Env _ _, ∀ r ∈ (E.law B).support, r.2.length ≤ n) ∧
  (∀ k, (∀ x u, Law.Calls all (T.simulate x u) k) → Played Sum.isLeft onHash 1 q d h A →
    Counted all onProof 1 q d (h + n * k) (L.forged T A) ∧ Counted all onProof 1 q d (h + n * k) (L.ideal T (L.provedOn A))) ∧
  ∀ o f i w r t, S.Costs o f i w r → (∀ l v, (L.path l v).prog.Calls o t) → Played Sum.isLeft (onBase o) 1 q d h A →
    Counted all (onWorld o) 1 q d (h + n * (r + t + i)) (L.forged T A) ∧ Counted all (Sum.elim o fun _ => false) 1 q d (h + n * (r + t + i)) B
end Scheme
open Scheme

/-- **Forging under a root,** on any proof system: the bound of `QForge`, with a stray path and two lists with one root in place of
`Listed.Read`. The ideal run keeps slots and layers. For each of `n` requests it adds `k` calls for the simulated proof, and a root, a path and the public
data on the public oracles. The lister names `n` lists beside the claim's. -/
def QForgeRoot : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (R : Rooted W K X M V) (T : R.S.Told) (U : ℕ) (c : R.S.St × R.S.Pf) (A : R.L.Player Y U (R.L.vrf Y).Claim),
  T.Lifts → let L := R.L; let P := L.vrf Y
  (P.system U false).chance (R.S.upon R.E₀ Y) P.forges A ≤ L.hides T R.E₀ (L.forging A) + T.missed R.O (outerHash X V Y) R.E₀ (L.forger c id A)
    + qstray R.S.T (R.O.side R.E₀) (L.strayer R.O (L.forged T A)) + L.twinsBy (side R.E₀) ((L.ideal T (L.provedOn A)).via toSide)
    + U * card K / card V ∧
  ∀ q d h n, Sends Sum.isLeft A n → L.Forged T A q d h n

end Vrf.Ring

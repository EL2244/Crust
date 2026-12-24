import Vrf.Ring.Quantum.Statement.Headline
import Vrf.Ring.Quantum.Statement.Tables
/-! # Two lists with one root, and framing under a root, against quantum queries -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Vole Vrf.Qrom Scheme Fintype
open Quantum (Tabled)
open Vrf.Core (work)
namespace Scheme.Listed
variable {W : Ideal.World} {K X M V Y G : Type} {RG : G → Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype K] [Nonempty K] {U : ℕ}
/-- `Listed.twins` beside a side world. -/
def twinsBy (E : Env G RG) (B : Prog (W.Z ⊕ G) (Two W.R RG) (List V × List (List V))) : ℝ := chanceBy W E fun ω =>
  (fun r => ∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ L.ring r.1, ∃ g' ∈ L.ring l, (S.T.root g).val ω = (S.T.root g').val ω) <$> B
/-- The claim's list, and those on which members were asked to prove. -/
def lists (A : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) : L.Player Y U (List V × List (List V)) := fun pk =>
  (fun r => (r.1.2.2.1, (Core.System.acts r.2).filterMap fun | (.prove _ l .., _) => some l | _ => none)) <$> (A pk).serve L.noting []
/-- **The lister** draws keys and values, simulates the proofs, and names these lists. -/
def twinQ [Fintype X] [Fintype V] [Nonempty V] (T : S.Told) (A : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) :
    Prog _ (Two W.R (S.Sides Y)) (List V × List (List V)) := do
  telling (← sample (unif _)) (fun _ => false) (L.plays (T.telling U Y) (L.lists A))
end Scheme.Listed
/-- **Framing under a root,** on any proof system: the bound of `QForge`, with a term in place of `Listed.One`. The lister keeps slots and
layers, adds the members' calls, and names n lists beside the claim's. -/
def QFrameRoot : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (T : S.Told) (E₀ : Env S.Z S.RZ) (U : ℕ) (c : S.St × S.Pf) A (q d h n : ℕ),
  T.Lifts → Tabled E₀ all → Sends Sum.isLeft A n → let P := L.vrf Y
  ((∀ pk, Counted Sum.isLeft onOut 1 q d h (A pk)) → (P.system U false).chance (S.upon E₀ Y) P.frames A ≤
    L.hides T E₀ (L.framing A) + T.lies (outerHash X V Y) E₀ (L.forger c (·.2.2) A) + L.twinsBy (side E₀) (L.twinQ T A)
      + work q d (h + n + 1) ^ 2 / card Y + (n + 1) * (card K + U) / card V) ∧
  (∀ E : Env _ _, ∀ r ∈ (E.law (L.twinQ T A)).support, r.2.length ≤ n) ∧ ∀ (o : W.Z → Bool) (f i w r t : ℕ), S.Plain → S.Costs o f i w r →
    (∀ l v, (L.path l v).prog.Calls o t) → Played Sum.isLeft (onBase o) 1 q d h A →
    Counted all (Sum.elim o fun _ => false) (w + 1) q d (n * (r + t + i) + (w + 1) * h) (L.twinQ T A)
/-- `Members.twins` beside a side world. -/
def Members.twinsBy {W : Ideal.World} {V G : Type} {RG : G → Type} (T : Members W V) (ring : List V → Option T.Ring) (E : Env G RG)
    (B : Prog (W.Z ⊕ G) (Two W.R RG) (List V × List (List V))) : ℝ := chanceBy W E fun ω =>
  (fun r => ∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ ring r.1, ∃ g' ∈ ring l, (T.root g).val ω = (T.root g').val ω) <$> B
/-- The term depends on the form of ring alone. -/
def QTwins : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG),
  ∀ (W : Ideal.World) (K X M V : Type) (S : Scheme W K X M V) (L : S.Listed) B, L.twinsBy E B = S.T.twinsBy L.ring E B

end Vrf.Ring

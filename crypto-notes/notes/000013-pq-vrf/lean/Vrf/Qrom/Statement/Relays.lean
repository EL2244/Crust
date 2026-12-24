import Vrf.Qrom.Statement.Joined
import Vrf.Qrom.Statement.OneShot
import Vrf.Core.Statement.Reductions
/-! # Counts for the reductions on one-shot keys and on requests in superposition, and for private oracles moved below -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
/-- Both reductions on requests in superposition keep the attacker's counts on finite tables, and send no more acts. -/
def SuperposedCounts : Prop := ∀ (Q J Y En : Type) [Finite J] [Finite En] (R : Q → Type) (S : System Q R) [Finite S.Out]
  [∀ c, Nonempty (Two R S.Reply c)] (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y) (A : (hashed S Y cell name).Player Prop),
  (∀ j q d h i, Counted open' open' j q d h (A i) → Counted open' open' j q d h ((toValues cell name μ).run A i) ∧
    Counted open' open' j q d h ((toRandom cell name μ).run A i)) ∧
  ∀ N, Sends open' A N → Sends open' ((toValues cell name μ).run A) N ∧ Sends open' ((toRandom cell name μ).run A) N
/-- The reduction for honest keys beside one-shot keys keeps a quantum tester's slots, layers and calls. -/
def NarrowLifts : Prop := OneShot.Each fun S Γ Y μ _ => ∀ U (A : Attacker _ _ (((OneShot.wide S Γ).hashed Y).system U).Tests Prop) q d h,
  A.Caps Sum.isLeft 1 q d h → let L := OneShot.narrow S Γ Y μ U; let mark := Sum.elim Sum.isLeft fun _ : L.Z => true
  (A.through L).Within mark (Law.Plain mark · 1) q d h ∧ ∀ k, Same (L.run A.shadow k) (aside L.ν ((A.through L).shadow k))
/-- The renaming of calls in `lowered`, and `lowered` as code. -/
def lower {Q Z M : Type} : (Q ⊕ M) ⊕ Z → (Q ⊕ Z) ⊕ M | .inl (.inl x) => .inl (.inl x) | .inl (.inr m) => .inr m | .inr z => .inl (.inr z)
def lowering {Q Z M : Type} (R : Q → Type) (V : Z → Type) (RM : M → Type) (I α : Type) :
    Code I (Two (Two R RM) V) α I (Two (Two R V) RM) α :=
  ⟨Unit, fun i => pure (i, ()), fun c s => (·, s) <$> match c with
    | .inl (.inl x) => left (left (call x)) | .inl (.inr m) => right (call m) | .inr z => left (right (call z)), fun a _ => pure a⟩
/-- Moving private oracles below keeps a quantum attacker's slots, layers and calls. -/
def LoweredLifts : Prop := ∀ (Q Z M I α : Type) (R : Q → Type) (V : Z → Type) (RM : M → Type), let c := lowering R V RM I α
  (∀ p i, c.run p i = lowered (p i)) ∧ ∀ a A, Lifted c (a ∘ lower) a 0 A
end Vrf.Qrom.Normal

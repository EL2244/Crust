import Vrf.Symmetric.Rows.Statement.Row
import Vrf.Symmetric.Statement.SecrecyCounts
/-! # The proof's oracles play no part in the listing game of a row -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core
variable {G Z M O α : Type} {RG : G → Type} {V : Z → Type} {RM : M → Type}

/-- The same function beside oracles that it does not call. For a row this is the function of its frame. -/
@[reducible] def beneath (C : Keyed G RG O) (V : Z → Type) : Keyed (G ⊕ Z) (Two RG V) O :=
  ⟨C.PK, C.Key, C.In, C.Val, left C.keygen, fun pk k x => left (C.value pk k x), C.offset⟩
def holdHost (E : Env Z V) : (c : (G ⊕ Z) ⊕ M) → E.σ → Prog (G ⊕ M) (Two RG RM) (Two (Two RG V) RM c × E.σ)
  | .inl (.inl g), t => (·, t) <$> call (R := Two RG RM) (.inl g)
  | .inl (.inr z), t => sample (E.answer z t)
  | .inr m, t => (·, t) <$> call (R := Two RG RM) (.inr m)
/-- **The player that runs the side oracles itself.** -/
def hold (E : Env Z V) (p : Prog ((G ⊕ Z) ⊕ M) (Two (Two RG V) RM) α) : Prog (G ⊕ M) (Two RG RM) α :=
  sample E.start >>= fun t => Prod.fst <$> p.serve (holdHost E) t
/-- A mark on the calls that remain. -/
def kept (o : G ⊕ M → Bool) : (G ⊕ Z) ⊕ M → Bool | .inl (.inl g) => o (.inl g) | .inl (.inr _) => false | .inr m => o (.inr m)
/-- It wins as often, makes the same other calls, and gives the same results. -/
def Held : Prop := ∀ (G Z O : Type) (RG : G → Type) (V : Z → Type) (C : Keyed G RG O) (E' : Env Z V)
  (B : (beneath C V).values.guessing.Player (List O)), let B' : C.values.guessing.Player (List O) := fun pk => hold E' (B pk)
  (∀ E, (beneath C V).listing (beside E E') B = C.listing E B') ∧
  ∀ pk, (∀ o n, Law.Calls (kept o) (B pk) n → Law.Calls o (B' pk) n) ∧ ∀ T, Ends T (B pk) → Ends T (B' pk)
end Vrf.Symmetric.Rows

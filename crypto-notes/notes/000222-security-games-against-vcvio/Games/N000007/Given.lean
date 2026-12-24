import Sponge.Def
import Games.N000007.Scheme
/-! Forgery against ML-DSA with the sponge over a random permutation. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer MlDsa.Sponge
open Problems (Y)

/-- Forgers that ask for signatures and call the permutation in both directions. -/
abbrev Asks := Prog (Octets ⊕ PQ) (Bytes ⊕ St)

/-- The forger with its calls answered by `f`. -/
def given {X Y M P T α : Type} (f : P → T) : Prog (M ⊕ P) (Bytes ⊕ T) α → Prog (X ⊕ M) (Y ⊕ Bytes) α
  | .ret a => .ret a
  | .ask (.inl m) k => .ask (.inr m) fun a => given f (k (.inl (a.elim (fun _ => []) id)))
  | .ask (.inr p) k => given f (k (.inr (f p)))
  | .coin d k => .coin d fun b => given f (k b)

/-- The chance of a forgery in the standard game, where the two functions are the sponge over `π`, and its mean over a uniform permutation. -/
noncomputable def valueAt (D : Dist Seed) (strong : Bool) (A : Bytes → Asks (Octets × Bytes)) (π : St → St) : Rat :=
  (((scheme D).forge (fresh strong) fun pk => given (answer π) (A pk)).run (fun (_ : Unit) q => .pure (sponge π q, ())) ()).Pr (·.1)
noncomputable def valueP (D : Dist Seed) (strong : Bool) (A : Bytes → Asks (Octets × Bytes)) : Rat := perms.E (valueAt D strong A)

end Games.N000007

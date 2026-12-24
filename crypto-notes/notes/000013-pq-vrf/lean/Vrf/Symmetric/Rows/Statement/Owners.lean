import Vrf.Symmetric.Rows.Statement.Primitive
import Vrf.Symmetric.Rows.Statement.UpTo
/-! # From the owner that uniqueness names to the game of two openings (designs/d-symmetric/proofs.md, sections 4 and 6) -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Qrom
variable {G Z J Y α : Type} {RG : G → Type} {V : Z → Type} {RJ : J → Type} {T : Y → Type}

/-- The owner that makes p's calls of the row's hashes, of the proof's oracles and of H′, and computes the primitive t. -/
def computing (t : (y : Y) → T y) (p : Prog ((G ⊕ Z ⊕ J) ⊕ Y) (Two (Two RG (Two V RJ)) T) α) (_ : Unit) : Prog ((G ⊕ Z) ⊕ J) (Two (Two RG V) RJ) α :=
  p.via fun
    | .inl (.inl g) => left (left (call g)) | .inl (.inr (.inl z)) => left (right (call z)) | .inl (.inr (.inr j)) => right (call j)
    | .inr y => pure (t y)
/-- **The terms that UpTo leaves** are at most the chance of p itself in the game of two openings, with the proof's oracles and H′ as the side
world. So IdealBinds and ClassicalBinds apply to p at its own counts. A fork names one key. -/
def Owners : Prop := ∀ (G Z Y W O P Out : Type) (RG : G → Type) (V : Z → Type) (T : Y → Type) ℓ (R : Row RG ℓ) (offset : R.Key → O)
  (wit : R.St → R.Key → W) rel (Γ : Nizk.System rel V P O) (E : Env G RG) (E' : Env Z V) (μ : PMF Out) (t : (y : Y) → T y),
  let F := R.frame V offset wit; let side := beside E' (.random fun _ : (R.PK × R.In) × R.Val => μ); Math.Steady (beside E side) →
  let term A := F.ambiguous Γ (beside E E') ((Normal.holding (S := (F.core Γ).toVerifier) μ id).run A)
  let game := twoKeys (.pure ()) (fun _ => t) R.read (fun _ => R.opens) (beside E side)
  (∀ p, term (computing t p) ≤ game (List.map (·.1) <$> p)) ∧
  ∀ p, term ((F.scheme Γ Out).toVerifier.pair.run (computing t p)) ≤ game ((fun c => [c.1.1]) <$> p)
end Vrf.Symmetric.Rows

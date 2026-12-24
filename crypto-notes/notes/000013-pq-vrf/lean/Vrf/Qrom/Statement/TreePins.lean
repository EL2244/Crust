import Vrf.Qrom.Statement.Trees
/-! # Pins for proofs in superposition -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees.Pins
open Classical Common Quantum Vrf.Core Function Fintype
open Vole (Shape Rel Bits Whole)

/-- The mark holds H′ and the hashes of the proof system, and neither the oracles below nor requests. -/
def Marks : Prop := ∀ (Q Z P M : Type) (x : Q) (z : Z) (p : P) (m : M), let h := hashes (Q := Q) (Z := Z) (P := P) (M := M)
  h (.inl (.inl (.inr z))) ∧ h (.inl (.inr p)) ∧ ¬ h (.inl (.inl (.inl x))) ∧ ¬ h (.inr m)
/-- Where the value needs no call, the real peek is the prover on that value and its witness. Outputs and other peeks are those of S. -/
def Proves : Prop := ∀ (Q Z : Type) (R : Q → Type) (V : Z → Type) (S : System Q R) (Sh : Shape) (Rl : Rel Sh.K Sh.Wit Sh.Pad)
  (X : Subject S Rl) (Γ : Prover Rl V) k s κ, (∀ c v, X.look k c = .ret v →
    (proved X Γ).peek k (.inr c) (s, κ) = right (Γ.prove κ (X.st k c v, X.say (X.st k c v)) (X.wit s c v))) ∧
  (∀ p, (proved X Γ).peek k (.inl p) (s, κ) = left (S.peek k p s)) ∧ (∀ e, (proved X Γ).output k e (s, κ) = left (S.output k e s)) ∧
  ∀ p, truly k s (call (R := Two R S.Seen) (.inr p)) = S.peek k p s
/-- If values and tests need no call, the subject is flawed exactly if a statement is false or, with
labels, a witness is zero or a test errs. -/
def Flaws : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) (Sh : Shape) (Rl : Rel Sh.K Sh.Wit Sh.Pad) (X : Subject S Rl) g k s
  (v : X.C → X.Val) (u : X.C → Bits Sh.Label → Option (Bits Sh.Wit)), S.start = .ret (k, s) → (∀ c, X.look k c = .ret (v c)) →
  (∀ c δ, X.test k c (v c) δ = .ret (u c δ)) → fixed g X.flawed = .pure (∃ c, let w := X.wit s c (v c); let x := X.st k c (v c)
    ¬ Rl.Holds (x, X.say x) w ∨ Nonempty Sh.E ∧ (Sh.cut w = 0 ∨ ∃ δ, u c δ ≠ if Sh.cut w = δ then some w else none))
/-- The prover is that of WholeRuns under the owner's key. The price has these three terms and no other. -/
def Values : Prop := ∀ (F : Whole) e (U : Type) [Fintype U] (owner : F.R.St → U), let Γ := whole F e owner
  (∀ κ x w, Γ.prove κ x w = Vole.rekeyed (κ (owner x.1)) x w) ∧ ∀ W n : ℝ, price F e owner W n =
    √(W * (max (1 / card F.Seed : ℝ) (1 / card F.Com ^ F.G.τ) + Γ.F.stuck)) + 2 * n * Γ.F.stuck + √(W / card F.z.Key)
def Claim : Prop := Marks ∧ Proves ∧ Flaws ∧ Values
end Vrf.Qrom.Normal.Trees.Pins

import Vrf.Transparency.Statement.Even
/-! # The assumptions on the AES form, for an ideal cipher (proofs.md, list of assumptions)

The cipher is a uniform family of permutations. Attackers are classical, call it under any key in both directions, and may call
any other oracles that do not read it. -/
noncomputable section
namespace Vrf.Transparency.Block
open Classical Common Vrf.Core Fintype
variable {B K Q α : Type} {A : Q → Type}

/-- A program with its calls to the cipher answered by `E`. -/
def fixing (E : K → Equiv.Perm B) (D : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) α) : Prog Q A α :=
  D.via fun | .inl z => pure (both (E z.1) z.2) | .inr c => call c
/-- The mean over a uniform cipher. -/
def ideally [Fintype K] [Fintype B] (f : (K → Equiv.Perm B) → ℝ) : ℝ := ∑ E, f E / card (K → Equiv.Perm B)

/-- **Binding,** for any public key that the attacker names, with any `β`, and so for a hashed one. -/
def Binding : Prop := ∀ (X K S B Q : Type) (A : Q → Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S]
    [Nonempty S] (p : Padding X B) (W : Env Q A) (D : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) (Pub S B × K × K)) (q : ℕ),
  Law.Calls Sum.isLeft D q → q + 3 < card B →
  let ε := ideally fun E => W.Pr ((fun r => r.2.1 ≠ r.2.2 ∧ (labelling E p).opens r.1 r.2.1 ∧ (labelling E p).opens r.1 r.2.2) <$>
    fixing E D)
  ε ≤ 2 * (q + 2).choose 2 / (card B - (q + 3)) ^ 2 ∧
  (card B = 2 ^ 128 → q + 3 ≤ 2 ^ 120 → ε ≤ 1.01 * (q + 2) ^ 2 / 2 ^ 256)
/-- **Pseudorandomness.** Only calls to the cipher under the secret key help. -/
def Prp : Prop := ∀ (K B Q : Type) (A : Q → Type) [Fintype B] [Fintype K] [Nonempty K] (W : Env Q A)
    (D : Prog ((K × Bool × B) ⊕ Q ⊕ B) (Two (fun _ => B) (Two A fun _ => B)) Prop) (q : ℕ), Law.Calls Sum.isLeft D q →
  |ideally fun E => prp W (fun k x => pure (E k x)) (fixing E D)| ≤ q / card K
end Vrf.Transparency.Block

namespace Vrf.Transparency
open Fintype
/-- **Stray keys,** for every cipher of the page's sizes: the chance that some key opens the public key of an ideal generation. -/
def StrayFigures : Prop :=
  (∀ (X K S B : Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (E : K → Equiv.Perm B)
    (p : Block.Padding X B), card B = 2 ^ 128 → card K = 2 ^ 128 → (Block.labelling (S := S) E p).Stray (1 / (2 ^ 128 - 1))) ∧
  ∀ (K S F C P Sd : Type) [Field F] [Fintype F] [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd]
    (E : K → Equiv.Perm F) (κ : ℕ), card F = 2 ^ 320 → card K = 2 ^ κ → κ ≤ 320 →
    (Alternating.labelling (S := S) E).Stray (1 / 2 ^ (320 - κ)) ∧
    (Anchored.labelling (S := S) (C := C) (P := P) (Sd := Sd) E).Stray (1 / 2 ^ (320 - κ))
end Vrf.Transparency

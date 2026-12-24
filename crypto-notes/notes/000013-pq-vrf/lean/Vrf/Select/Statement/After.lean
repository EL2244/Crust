import Vrf.Select.Statement.Select
/-! # Selection and chains with a verifier whose calls are free

The points that the player outputs cost one classical call in the work, however many calls the verifier makes. -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
variable {Z G α β : Type} {V : Z → Type} {RG : G → Type}

/-- The player, and then a verifier on its output. -/
def checked (p : Prog (Z ⊕ G) (Two V RG) α) (verify : α → Prog (Z ⊕ G) (Two V RG) β) : Prog (Z ⊕ G) (Two V RG) (α × β) :=
  p >>= fun y => (y, ·) <$> verify y
/-- The selection lemma, where the counts are those of p alone. -/
def TuplesAfter : Prop := ∀ (Z G Y α β : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a o (t : ℕ)
  (P : Places V Y t) (S : Set (Fin t → Y)) (p : Prog (Z ⊕ G) (Two V RG) α) (verify : α → Prog (Z ⊕ G) (Two V RG) β) test
  (points : α → Fin t → Z) (q d h : ℕ), P.Ok ν o → Tabled E a → Player a o q d h p →
  Implies ν E (checked p verify) test (fun g y => P.Hit S g (points y.1)) →
  passes ν E (checked p verify) test ≤ .ofReal (Core.work q d (h + 1) ^ t) * P.density S
/-- The chain lemma, where the counts are those of p alone, and p names the transcript. The claims are at True with chainBound
and at False with sharedBound. -/
def DigestsAfter (apart : Prop) (bound : (W ε M : ℝ) → ℕ → ℝ) : Prop := ∀ (Z G K α β : Type) (V : Z → Type) (RG : G → Type) (J : ℕ)
  (D : Fin J → Type) (C : Chain V K D)
  [∀ z, Fintype (V z)] [∀ k, Fintype (C.Cell k)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] ν (E : Env G RG) a o
  (p : Prog (Z ⊕ G) (Two V RG) α) (verify : α → Prog (Z ⊕ G) (Two V RG) β) test (script : α → (Fin J → Z) × K) (q d h : ℕ)
  (F : Finset Z) (bad : ((z : F) → V z) → Prop) (ε M b : ℝ), 0 ≤ ε → 0 < M → 0 ≤ b →
  mean (tables fun z : F => ν z) (fun w => ind (bad w)) ≤ .ofReal b → (∀ i, M ≤ Fintype.card (D i)) → C.Ok ν o ε → (apart → C.Apart) →
    Tabled E a → Player a (o ∘ C.cell) q d h p →
  Implies ν E (checked p verify) test (fun g y => bad (fun z => g z) ∨ C.Hit g (script y.1).1 (script y.1).2) →
  passes ν E (checked p verify) test ≤ .ofReal (bound (Core.work q d (h + 1)) ε M J + b)
end Vrf.Select

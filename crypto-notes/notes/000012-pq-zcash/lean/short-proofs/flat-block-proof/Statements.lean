import ListedProofs
/-!
# The opening of the flat block proof at its listed parameters

These statements serve notes/short-proofs/flat-block-proof.md. B has 2^32 elements and F has 2^128.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FlatBlock
open PolyMultLevels FoldTowerTests BlockRowFolds
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] {lam : ℕ} {X : Type}
  {s : Stage F X} {xs : List LRow} {y : TRow}

/-- A stack of listed levels is sound round by round, with no further hypothesis. -/
theorem listed_sound (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128)
    (h : Listed B F lam X s xs y) : s.Sound := Proofs.listed_sound hB hF h

/-- With a front and the switch from cells in E (bits, at level 0), both run after the commitment and the samples: if
the front leaves a false claim on the cells of each table that is not good, then off the bad sets acceptance gives
the table tied to the oracle, and that table is good. -/
theorem listed_claim (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {E J : Type}
    [Fintype X] [Field E] [Algebra E F] [Fintype E] [Fintype J] (h : Listed B F lam X s xs y)
    {m : ℕ} (hm : finrank E F = 2 ^ m) (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0)
    (front : Proto (Prop × (J → X → F) × F)) (Good : (X → F) → Prop)
    (hfront : ∀ φ, ¬ Good φ → front.RBR fun c => c.1 → onCells e c.2.1 φ ≠ c.2.2) :
    (s (switched E m es front)).RBR fun o => o.1 → ∃ φ, o.2 φ ∧ Good φ :=
  Proofs.listed_claim hB hF h hm e es hes front Good hfront

/-- No round of a listed stack has an empty set of challenges or a label above 2^(24 - lam). -/
theorem listed_labels (hF : Fintype.card F = 2 ^ 128) (h : Listed B F lam X s xs y) :
    ∀ cl, Labels (ground lam 24) cl → Labels (ground lam 24) (s cl) := Proofs.listed_labels hF h

/-- The 45 entries use every listed level, in order. -/
theorem entries_count : entries.length = 45 ∧ (entries.map (·.1)).flatten = levels ∧
    entries.map (·.2) = lastLevels := Proofs.entries_count

/-- Each entry has a listed stack that accepts every table at all challenges after a true claim. -/
theorem entry_exists (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {e} (he : e ∈ entries) :
    ∃ (X : Type) (s : Stage F X), Listed B F e.2.lam X s e.1 e.2 ∧ ∀ cl φ,
      Proto.Complete (fun c => c.1 ∧ c.2.1 φ = c.2.2) cl → (s cl).Complete fun o => o.1 :=
  Proofs.entry_exists hB hF he

/-- Each entry has a listed stack, and words of 128 bits, for which the front for a product meets the hypotheses of
listed_claim. The prover sends its two values after the samples. Off the bad sets, acceptance gives a table on whose
bits the product holds, and if it holds on some table a prover is accepted at all challenges. -/
theorem entry_front (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {e} (he : e ∈ entries) :
    ∃ (X : Type) (_ : Fintype X) (s : Stage F X) (_ : Algebra (ZMod 2) F) (b : Basis (Fin 128) (ZMod 2) F)
      (es : Fin 128 → F), Listed B F e.2.lam X s e.1 e.2 ∧ finrank (ZMod 2) F = 2 ^ 7 ∧
      (∀ j j', Algebra.trace (ZMod 2) F (es j * b j') = if j' = j then 1 else 0) ∧
      ∀ (Ψ₁ Ψ₂ : Fin 128 → X → F) (c : F),
      let π := s (switched (ZMod 2) 7 es (productFront Ψ₁ Ψ₂ c))
      (∀ φ, ¬ onCells b Ψ₁ φ * onCells b Ψ₂ φ = c →
        (productFront Ψ₁ Ψ₂ c).RBR fun o => o.1 → onCells b o.2.1 φ ≠ o.2.2) ∧
      Labels (ground e.2.lam 24) π ∧
      π.RBR (fun o => o.1 → ∃ φ, o.2 φ ∧ onCells b Ψ₁ φ * onCells b Ψ₂ φ = c) ∧
      ∀ φ, onCells b Ψ₁ φ * onCells b Ψ₂ φ = c → π.Complete fun o => o.1 :=
  Proofs.entry_front hB hF he

/-- The definition tells claims apart: after the claim 0 = 1 the verifier rejects off the bad sets, and after the
claim 0 = 0 no choice of bad sets within the labels makes it reject. -/
theorem entry_separates (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 128) {e} (he : e ∈ entries) :
    ∃ (X : Type) (s : Stage F X), Listed B F e.2.lam X s e.1 e.2 ∧
      (s (.done (True, 0, 1))).RBR (fun o => ¬ o.1) ∧ ¬ (s (.done (True, 0, 0))).RBR fun o => ¬ o.1 :=
  Proofs.entry_separates hB hF he
end FlatBlock
#print axioms FlatBlock.listed_sound
#print axioms FlatBlock.listed_claim
#print axioms FlatBlock.listed_labels
#print axioms FlatBlock.entries_count
#print axioms FlatBlock.entry_exists
#print axioms FlatBlock.entry_front
#print axioms FlatBlock.entry_separates

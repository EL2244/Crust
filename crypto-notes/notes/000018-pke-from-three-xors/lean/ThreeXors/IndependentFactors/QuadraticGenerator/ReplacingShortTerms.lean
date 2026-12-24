import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorAtPrescribedCut

/-! # Changing the terms of a generator family

A generator family records, for each window, a short term that witnesses (Gen-large). Any other witnesses will do, since
the windows and their security do not depend on them. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.CutLaw

open Pke.Keys

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}
  (L : CutLaw σ Src Ty Cmp)

/-- A witness of (Gen-large) for every window: a short term whose set lies in it. -/
structure Terms : Type where
  term : Src → (C.Area → C.Chunk) → Finset X → Role Ty × Cmp → Finset (Lit Nd C)
  fresh : ∀ so n S c, Fresh (L.own so) L.size (term so n S c)
  subset : ∀ so n S c, σ.meet (term so n S c) ⊆ L.win so n S c

instance : Nonempty L.Terms := ⟨L.term, L.term_fresh, L.term_subset⟩

/-- The same generator family with the witnesses `T`. -/
def withTerms (T : L.Terms) : CutLaw σ Src Ty Cmp :=
  { L with term := T.term, term_fresh := T.fresh, term_subset := T.subset }

/-- Security does not depend on the witnesses. -/
theorem Holds.withTerms [Fintype Ty] [Fintype Cmp] {L : CutLaw σ Src Ty Cmp} {s : ℕ} {ε : ℝ} (h : L.Holds s ε)
    (T : L.Terms) : (L.withTerms T).Holds s ε := h

end Pke.IndependentFactors.CutLaw

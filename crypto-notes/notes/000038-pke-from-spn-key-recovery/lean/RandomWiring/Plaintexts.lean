import RandomWiring.ImaginaryFault.Guessing
import RandomWiring.Plaintexts.Sizes

/-!
# The chosen plaintexts

Section 13. The lower gadget tests words `V₁`. From these the attacker learns the plaintexts with which the upper gadget
tests words `V₂`, and from those it learns the first round key. The whole *plan* depends on the round keys only through
a short string of advice, so it can be guessed (Proposition 13.2). Each plaintext for the upper gadget depends on so few
of the words `V₁` that we look it up in a table, where the paper computes it.

With advice of about `√n` bits, the attacker can do without the lower gadget (Step 1 of Proposition 15.5).
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Finset

variable {F : Type} [Words F] {a h : ℕ}

/-- A plaintext or ciphertext for each tested word, each guess for it, and each input of the formula. -/
abbrev Family (F : Type) (a h : ℕ) (Q : Type) (μ : ℕ) : Type := Fin h × Q → F → Str μ → State F a h

/-! ## Two gadgets -/

/-- What the attacker derives from the advice. -/
structure Plan (F : Type) (a h L μ₁ μ₂ : ℕ) where
  Δ₁ : (Str μ₁ → F2) → RoundKeys F a h
  Δ₂ : (Str μ₂ → F2) → RoundKeys F a h
  /-- The plaintexts for the lower gadget. -/
  first : Family F a h (Probe F a L) μ₁
  /-- The plaintexts for the upper gadget, for every possible list of the values of the lower target for their node.
  This table stands for both the paper's set `𝒳` and its circuit `D₁`. -/
  second : (Probe F a L → F) → Family F a h (Query F a) μ₂
  /-- The first round key, as a function of the values of the upper target. -/
  firstKey : (Fin h × Query F a → F) → State F a h

/-- The entries of that table, or of the table of their ciphertexts, that belong to the values `V₁` of the lower
target. -/
def selectFamily {L μ : ℕ} (all : (Probe F a L → F) → Family F a h (Query F a) μ) (V₁ : Fin h × Probe F a L → F) :
    Family F a h (Query F a) μ :=
  fun q => all (fun probe => V₁ (q.1, probe)) q

/-- The four parts of Proposition 13.2, for the round keys `κ`. -/
structure Plan.Works {L μ₁ μ₂ : ℕ} (plan : Plan F a h L μ₁ μ₂) (N : Network F a h) (r e₁ e₂ : ℕ) (κ : RoundKeys F a h)
    (V₁ : Fin h × Probe F a L → F) (V₂ : Fin h × Query F a → F) : Prop where
  lower : ∀ ψ₂, Tests e₁ (cipherDepth F a r) (N.encrypt (κ + plan.Δ₂ ψ₂) r)
    (fun ψ₁ => N.encrypt (κ + plan.Δ₂ ψ₂ + plan.Δ₁ ψ₁) r) plan.first V₁
  upper : Tests e₂ (cipherDepth F a r) (N.encrypt κ r) (fun ψ₂ => N.encrypt (κ + plan.Δ₂ ψ₂) r)
    (selectFamily plan.second V₁) V₂
  key : plan.firstKey V₂ = κ 0
  idle : ∀ ψ₁ ψ₂, HasDepth e₁ ψ₁ → ∀ values q b p,
    N.encrypt (κ + plan.Δ₂ ψ₂ + plan.Δ₁ ψ₁) r (plan.second values q b p) =
      N.encrypt (κ + plan.Δ₂ ψ₂) r (plan.second values q b p)

variable {N : Network F a h} {P : Windows} {U₁ U₂ : Bottom a h} {r μ₁ e₁ μ₂ e₂ : ℕ}

/-- **Proposition 13.2.** In a good wiring there is a working plan for all round keys, and `a ^ (24 H₁)` bits of advice
determine it. -/
theorem exists_plan (adm : Admissible N.S N.M) (good : N.W.HasControls P U₁ U₂) (ordered : P.Ordered r)
    (large : P.Large F a h) (J_eq : P.J = 10 * P.H₁) (faults₁ : Faults N r P.ℓ₁ P.H₁ μ₁ e₁ U₁)
    (faults₂ : Faults N r P.ℓ₂ P.H₂ μ₂ e₂ U₂) :
    ∃ plan : RoundKeys F a h → Plan F a h P.L μ₁ μ₂, Guessable (2 ^ a ^ (24 * P.H₁)) plan ∧ ∀ κ,
      (plan κ).Δ₁ = (faults₁.fault κ).Δ ∧ (plan κ).Δ₂ = (faults₂.fault κ).Δ ∧
      HasCirc (plan κ).firstKey (blockLength F a h ^ 2) ∧ ∃ V₁ V₂, (plan κ).Works N r e₁ e₂ κ V₁ V₂ := by
  obtain ⟨C⟩ : Nonempty (Controls N.W P.ℓ₁ U₁) := by
    choose control isControl using fun v : U₁.sides => good.lower v v.2
    exact ⟨control, isControl⟩
  obtain ⟨Y⟩ := good.nonempty_layout adm.three_le ordered (univ.image C.control)
  let base (κ) := Y.idleBase (Y.lowerTables κ) (faults₁.fault κ)
  refine ⟨fun κ => {
    Δ₁ := (faults₁.fault κ).Δ
    Δ₂ := (faults₂.fault κ).Δ
    first := Y.firstFamily (C.table κ 0 (κ 0)) (faults₁.fault κ)
    second := fun values q =>
      Y.secondFamily (Y.recoveredKeys κ q.1 values) (base κ) (Y.upperTables κ (base κ)) (faults₂.fault κ) q
    firstKey := Y.firstKey κ }, ?_, fun κ => ⟨rfl, rfl, (Y.hasCirc_firstKey κ).mono large.firstKey_le, ?_⟩⟩
  · -- The advice: the key words of the gadgets and of a few other wires, and the tables that steer the side wires.
    refine .of_words (faults₁.inner ∪ faults₂.inner ∪ Y.guessedWires)
      (ι := (U₁.sides × F) ⊕ (BaseIndex F a P × U₁.sides × F) ⊕ (BaseIndex F a P × U₂.sides × F))
      (fun κ => Sum.elim (fun i => C.table κ 0 (κ 0) i.1 i.2) <| Sum.elim (fun i => Y.lowerTables κ i.1 i.2.1 i.2.2)
        fun i => Y.upperTables κ (base κ) i.1 i.2.1 i.2.2) (fun κ κ' agree words => ?_) ?_
    · simp only [agreeOn_union] at agree
      obtain ⟨⟨lower, upper⟩, guessed⟩ := agree
      have table : C.table κ 0 (κ 0) = C.table κ' 0 (κ' 0) := funext₂ fun v y => congrFun words (.inl (v, y))
      have tables₁ : Y.lowerTables κ = Y.lowerTables κ' := funext₃ fun β v y => congrFun words (.inr (.inl (β, v, y)))
      have tables₂ : Y.upperTables κ (base κ) = Y.upperTables κ' (base κ') :=
        funext₃ fun β v y => congrFun words (.inr (.inr (β, v, y)))
      have bases : base κ = base κ' := congrArg₂ Y.idleBase tables₁ (faults₁.fault_congr _ _ lower)
      rw [table, tables₂, bases, faults₁.fault_congr _ _ lower, faults₂.fault_congr _ _ upper,
        Y.recoveredKeys_congr guessed, Y.firstKey_congr guessed]
    · exact large.advice_for_two Y J_eq faults₁ faults₂
  · have low (ψ₂) (i) (le : i ≤ P.ℓ₁ + P.H₁) : (κ + (faults₂.fault κ).Δ ψ₂) i = κ i := by
      have := ordered.lower_lt
      rw [Pi.add_apply, faults₂.Δ_eq_zero κ ψ₂ i (by omega) (by omega), add_zero]
    refine ⟨Y.lowerValues κ, Y.upperValues κ (base κ), {
      lower := fun ψ₂ => Y.firstFamily_tests adm.mds ordered.L_pos faults₁ (low ψ₂)
      upper := ?_
      key := Y.firstKey_upperValues adm (Y.isBase_idleBase _ _)
      idle := fun ψ₁ ψ₂ shallow values q b p =>
        Y.secondFamily_idle adm.mds ordered.L_pos faults₁ (low ψ₂) _ _ _ q b p shallow }⟩
    -- The key words that the lower target reveals are enough to compute the second family.
    refine (congrArg (Tests _ _ _ _ · _) (funext fun q => ?_)).mpr
      (Y.secondFamily_tests adm.mds ordered faults₂ κ (base κ))
    obtain ⟨guessed, injections⟩ := Y.recoveredKeys_agree adm ordered κ q.1
    exact Y.secondFamily_congr adm.mds guessed injections

/-! ## One gadget -/

/-- What an attacker that uses only the upper gadget derives from the advice. -/
structure UpperPlan (F : Type) (a h μ : ℕ) where
  Δ : (Str μ → F2) → RoundKeys F a h
  plaintexts : Family F a h (Query F a) μ
  firstKey : (Fin h × Query F a → F) → State F a h

/-- **Proposition 15.5, Step 1.** If `J` is about halfway up to the upper gadget, then there are only about `a ^ J`
injection wires, and the key words below them can be part of the advice. -/
theorem exists_upperPlan (adm : Admissible N.S N.M) (good : N.W.HasControls P U₁ U₂) (ordered : P.Ordered r)
    (large : P.Large F a h) (halfway : P.ℓ₂ ≤ 2 * P.J + P.H₁) (faults : Faults N r P.ℓ₂ P.H₂ μ₂ e₂ U₂) :
    ∃ plan : RoundKeys F a h → UpperPlan F a h μ₂, Guessable (2 ^ a ^ (P.J + 6 * P.H₁)) plan ∧ ∀ κ,
      (plan κ).Δ = (faults.fault κ).Δ ∧ HasCirc (plan κ).firstKey (blockLength F a h ^ 2) ∧
      ∃ V, (plan κ).firstKey V = κ 0 ∧
        Tests e₂ (cipherDepth F a r) (N.encrypt κ r) (fun ψ => N.encrypt (κ + (plan κ).Δ ψ) r)
          (plan κ).plaintexts V := by
  obtain ⟨Y⟩ := good.nonempty_layout adm.three_le ordered ∅
  refine ⟨fun κ => ⟨(faults.fault κ).Δ, Y.secondFamily κ Y.raw (Y.upperTables κ Y.raw) (faults.fault κ), Y.firstKey κ⟩,
    ?_, fun κ => ⟨rfl, (Y.hasCirc_firstKey κ).mono large.firstKey_le, _, Y.firstKey_upperValues adm fun _ _ _ => rfl,
      Y.secondFamily_tests adm.mds ordered faults κ Y.raw⟩⟩
  refine .of_words (faults.inner ∪ Y.injections.biUnion (N.W.cone P.L) ∪ Y.guessedWires)
    (fun κ (i : BaseIndex F a P × U₂.sides × F) => Y.upperTables κ Y.raw i.1 i.2.1 i.2.2)
    (fun κ κ' agree words => ?_) ?_
  · simp only [agreeOn_union, agreeOn_biUnion] at agree
    obtain ⟨⟨inner, injections⟩, guessed⟩ := agree
    have tables : Y.upperTables κ Y.raw = Y.upperTables κ' Y.raw := funext₃ fun β v y => congrFun words (β, v, y)
    rw [tables, faults.fault_congr _ _ inner, Y.firstKey_congr guessed]
    exact congrArg (UpperPlan.mk _ · _) <| funext fun q =>
      Y.secondFamily_congr adm.mds guessed fun usable b => injections _ (Y.injection_mem _ usable b)
  · exact large.advice_for_one Y halfway faults

end RandomWiring

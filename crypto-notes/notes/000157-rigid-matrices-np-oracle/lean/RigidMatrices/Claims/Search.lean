import RigidMatrices.Claims.Batching
import RigidMatrices.Claims.CheckLaws

/-!
# The oracle finds the tables and the helpers

The paper computes the curve, the large field and the codes in polynomial time. With an oracle there is a shortcut. They
consist of arrays of polynomial size, so guess the arrays and check the laws. Hence it is an NP question whether the
tables are valid, and whether the helpers of a product are right.
-/

noncomputable section

-- Arrays with five indices are too deep for the default limit.
set_option synthInstance.maxSize 1000

namespace RigidMatrices.Claims

open RankCode

variable {K Γ : Type} [Field K] [Fintype K] [Context Γ] {σ : CurveShape} {G : Grid} {κ : Constants K} {C M : ℕ}
  {N n size bound : Γ → ℕ} {F : ∀ γ, NumberedField (size γ)}

/-! ## The three things that are guessed -/

omit [Fintype K] in
@[checkable] theorem count_le {n bound : ℕ} {L : Type} [Field L] (J : {J : Jets K σ M n L // J.count ≤ bound}) :
    J.1.count ≤ bound := J.2

section
variable (hsize : PolyAccessible size) (small : PolySize size)
include hsize small

/-- A field of polynomial size. -/
@[checkable] theorem exists_field_inNP {P : ∀ γ, NumberedField (size γ) → Prop}
    (hP : InNP fun x : Σ γ, NumberedField (size γ) => P x.1 x.2) : InNP fun γ => ∃ F, P γ F := by
  simp only [Subtype.exists]
  checkable

variable (hF : PolyAccessible F)
include hF

/-- A list of functions of polynomial length. -/
@[checkable] theorem exists_jets_inNP {P : ∀ γ, {J : Jets K σ M (n γ) (Element (F γ)) // J.count ≤ bound γ} → Prop}
    (hn : PolyAccessible n) (few : Logarithmic n) (hbound : PolyAccessible bound) (short : PolySize bound)
    (hP : InNP fun x : Σ γ, {J : Jets K σ M (n γ) (Element (F γ)) // J.count ≤ bound γ} => P x.1 x.2) :
    InNP fun γ => ∃ J, P γ J := by
  refine Checks.congr (P := fun γ => ∃ (count : Fin (bound γ + 1))
    (a : (Fin count → Fin (M + 1)) × (Fin count → Series K (n γ)) × (Fin count → Element (F γ))) (b : _ × _)
    (laws : FunctionList.Lawful σ ⟨count, a.1, a.2.1, a.2.2⟩ b.1 b.2),
      P γ ⟨⟨_, _, _, laws⟩, Nat.le_of_lt_succ count.2⟩) (by checkable) fun γ => ⟨?_, fun ⟨_, _, _, _, p⟩ => ⟨_, p⟩⟩
  exact fun ⟨⟨J, le⟩, p⟩ => ⟨⟨J.count, Nat.lt_succ_of_le le⟩, (J.level, J.series, J.value), (J.unit, J.mix), J.laws, p⟩

/-- A rank-metric code. -/
@[checkable] theorem exists_code_inNP {P : ∀ γ, Code G (N γ) (Element (F γ)) → Prop} (hN : PolyAccessible N)
    (order : PolySize N) (hP : InNP fun x : Σ γ, Code G (N γ) (Element (F γ)) => P x.1 x.2) :
    InNP fun γ => ∃ c, P γ c := by
  refine Checks.congr (P := fun γ => ∃ (a : _ × _ × _ × _) (laws : Suitable G (N γ) a.1 a.2.1 a.2.2.1 a.2.2.2),
    P γ ⟨_, _, _, _, laws⟩) (by checkable) fun γ => ⟨?_, fun ⟨_, _, p⟩ => ⟨_, p⟩⟩
  exact fun ⟨c, p⟩ => ⟨(c.ω, c.γ, c.parity, c.condenser), c.laws, p⟩

end

/-! ## The two questions -/

variable {T : ∀ γ, Tables K κ.format (N γ) (n γ)} (hN : PolyAccessible N) (order : PolySize N) (hn : PolyAccessible n)
  (few : Logarithmic n) (hT : PolyAccessible T)
include hN order hn few hT

/-- **Whether the tables are valid is an NP question.** -/
theorem valid_inNP : InNP fun γ => Valid κ C (T γ) := by
  simp only [Valid, explained_iff]
  checkable

/-- **So is whether the helpers of a product are right.** -/
theorem helpedProduct_inNP {x : ∀ γ, Fin 3 ⊕ Fin κ.helpers → Square (N γ) (Fin (n γ) → K)} (hx : PolyAccessible x) :
    InNP fun γ => HelpedProduct κ C (T γ) (x γ) := by
  simp only [HelpedProduct, explained_iff]
  checkable

end RigidMatrices.Claims

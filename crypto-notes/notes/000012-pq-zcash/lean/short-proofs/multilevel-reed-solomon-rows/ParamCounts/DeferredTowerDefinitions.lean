import ParamCounts.PaddedListDefinitions
/-! Definitions for towers with early values and deferred terms. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B F J O Ξ Y Q A Γ T : Type} [Field B] [Field F] [Algebra B F] [Fintype J]

/-- `π` is sound for any `ℒ` tables at once, with its own labels. -/
def SoundAll {H : ℕ} (ℒ : ℕ) (Rel : Table B J H → Prop) (π : Proto O) (y : O → J → F)
    (Adm : O → Set F[X]) : Prop :=
  ∀ 𝒯 : Finset (Table B J H), #𝒯 ≤ ℒ →
    π.RBR fun o => ∀ f ∈ 𝒯, ¬ Rel f → fold (y o) (fun j => (f j : B[X])) ∉ Adm o

/-- `Π⁺` with early values: functionals `ξ`, values `υ`, points `q` with the merging coin, rounds with
deferred terms. Only the merging error and the rounds carry the factor `ℒ`. -/
noncomputable def earlyDown [Fintype F] [Fintype Ξ] [Fintype Q] [Fintype A] [Fintype Γ] [Fintype T]
    {n : ℕ} (ℒ : ℕ) (η εq εm : ℝ≥0) (cf : Γ → A → F)
    (w : Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Ξ → Y → Q → A → T → Term F n)
    (v : Ξ → Y → Q → A → F) : Proto ((Fin n → F) × Dual F F[X] × F) :=
  .coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => .coin (εq + ℒ * εm) (Q × Γ) fun c =>
  ((cubeRounds n (fun b => ∑ a, cf c.2 a • w ξ υ c.1 a b) (∑ a, cf c.2 a * v ξ υ c.1 a)).bind fun o =>
    .done (o.1, o.2.1, o.2.2 - ∑ a, cf c.2 a * ∑ t, (tm ξ υ c.1 a t).at o.1)).times ℒ

/-- The table `f`, its cell `j` at the bits `idx j`, meets the equations `(w, tm, v)`. -/
def Meets [Fintype T] {n H : ℕ} (idx : J → Fin n → Bool) (w : A → (Fin n → Bool) → Dual F F[X])
    (tm : A → T → Term F n) (v : A → F) (f : Table B J H) : Prop :=
  ∀ a, ∑ j, w a (idx j) ((f j : B[X]).map (algebraMap B F)) + ∑ t, (tm a t).value = v a

/-- A clear last table that is checked by the rounds `π`. -/
noncomputable def clearRounds {n : ℕ} (B : Type) [Field B] [Algebra B F] (H : ℕ) (idx : J → Fin n → Bool)
    (π : Proto ((Fin n → F) × Dual F F[X] × F)) : Proto (Outcome Unit (Table B J H)) :=
  .send (Table B J H) fun f => π.bind fun o =>
    .done ⟨(), o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2, some f⟩

variable {I W Ch St St' Cells : Type} [Fintype I] [Fintype W] [Fintype Ch] {Dom : Finset B} {H : ℕ}

/-- `G` is valid: the checks without points hold and more than `Θ = A - 1` points pass. -/
def PadRow.Valid (lv : PadRow F I W Ch Dom H) (y' : O → W → F) (y'' : O → I → F) (Adm : O → Set F[X])
    (p : Late St W O F Ch Dom) (G : lv.Row) : Prop :=
  lv.eqs y'' Adm p G ∧ lv.As - 1 < #{x | lv.pass y' p G x}

/-- The level with the claim protocol `π` as labelled, on top of the proofs `next` for cells that are
read as `G`. -/
noncomputable def PadRow.over (lv : PadRow F I W Ch Dom H) (π : St → Proto O) (y' : O → W → F)
    (read : Cells → lv.Row) (next : Late St W O F Ch Dom → Proto (Outcome St' Cells)) :
    Proto (Outcome St (Table B (W × I) H)) :=
  (late W Dom π H lv.ε lv.Z Ch).onTop (·.st) (fun p f => some (lv.solve y' p (read f))) next

end SeedParamCount

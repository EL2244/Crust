import NoAdvice.Tools.Notions
import ThreeXors.IndependentFactors.Shifts.Reduction.InvarianceFromHintProblem

/-! # Invariance under shifts, for algorithms

What the second long reduction assumes, and what it concludes. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif

variable {α : Type} [HasInput α] {X Nd : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] {C : α → Codes}

open BiasedNoise in
/-- **Invariance under shifts,** as `Chart.Shifts` but for algorithms. Beside uniform tables from the spaces V, the
noise of the charts A and B looks the same with and without a uniform shift. The table m₀ of the frame g₀ is a part of
the parameter. -/
def SecureShifts (e : α → Unif.Tree) {G : Type} [Coded G] [Fintype G] {ι : α → Type} [∀ a, Coded (ι a)]
    [∀ a, Fintype (ι a)] (V : ∀ a, ι a → Keys.Sub (X a)) (A B : ∀ a, Chart (X a) G) [∀ a, Coded (A a).Plane]
    [∀ a, Coded (B a).Plane] (g₀ : G) : Prop :=
  Secure (ext e fun a => Table (X a))
    (fun q => law fun p : (∀ i, V q.1 i) × Chart.Coins (A q.1) (B q.1) × Chart.Coins (B q.1) (A q.1) =>
      Chart.view (V q.1) (A q.1) (B q.1) g₀ q.2 p.1 p.2 0)
    fun q => law fun p : ((∀ i, V q.1 i) × Chart.Coins (A q.1) (B q.1) × Chart.Coins (B q.1) (A q.1)) ×
      (A q.1).shifts (B q.1) q.2 => Chart.view (V q.1) (A q.1) (B q.1) g₀ q.2 p.1.1 p.1.2 p.2

/-- The tree of a sharing has pads and rows at every depth, and the rows are wide enough. -/
structure FallLaws (e : α → Unif.Tree) {σ : ∀ a, System (Nd a) (C a) (X a)} (F : ∀ a, Fall (σ a)) [∀ a, (F a).IsCoded]
    (idx : α → ℕ) : Prop where
  tools : SystemTools e σ (fun a => (F a).J) (fun a => (F a).V) (fun a => (F a).Jx) (fun a => (F a).lam) idx
  few : ∀ a, ∀ d ≤ (σ a).last, Fintype.card (RowName ((σ a).padTree (F a).J d (F a).lam) (F a).V (F a).Jx) +
    Fintype.card (RowCol ((σ a).padTree (F a).J d (F a).lam) (F a).V (F a).Jx) + 1 ≤ 2 ^ idx a

section
variable {α' : Type} [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {σ : ∀ a, System (Nd a) (C a) (X a)}
  {idx : α → ℕ}

theorem FallLaws.pull {F : ∀ a, Fall (σ a)} [∀ a, (F a).IsCoded] (h : FallLaws e F idx) {φ : α' → α}
    (hφ : Extends e' e φ) : FallLaws e' (fun a => F (φ a)) fun a => idx (φ a) := ⟨h.tools.pull hφ, fun a => h.few (φ a)⟩

theorem FallLaws.full [∀ a, (C a).IsCoded] {F : ∀ a, Fall (σ a)} [∀ a, (F a).IsCoded] (h : FallLaws e F idx)
    (hF : UFall e F) : PadsOn e (fun a => (F a).full) idx := (h.tools .refl _ hF.sys.last fun _ => le_rfl).1

end

/-- The generators that the reduction uses are secure against algorithms: the quadratic generators, and the pads and
rows of all its sharings. For circuits this is `Setting.Laws`. -/
structure ShiftLaws (e : α → Unif.Tree) (T : α → Setting) [∀ a, (T a).IsCoded] (τ : ∀ a, Lane.Tools (T a).σ)
    [∀ a s, ((τ a).fall s).IsCoded] (idx : α → ℕ) : Prop where
  law : SecureLaw e fun a => (T a).law
  stairs : FallLaws (ext e fun _ => ℕ) (fun p => ((T p.1).stair p.2).toFall) fun p => idx p.1
  full : PadsOn e (fun a => (T a).σ.padTree (T a).J (T a).σ.last (τ a).lam) idx
  upper : PadsOn e (fun a => (T a).σ.padTree (T a).J (T a).σ.mid (τ a).lam) idx
  falls : FallLaws (ext e fun _ => Noise.Srt) (fun p => (τ p.1).fall p.2) fun p => idx p.1

/-- The gates of the two circuits of a setting are computed. One circuit evaluates a weak pseudorandom function, and the
other the labels of a hard hint problem. -/
structure HardParts (e : α → Unif.Tree) {T : α → Setting} [∀ a, (T a).IsCoded] [∀ a, Coded (T a).Pb]
    (Γ : ∀ a, (T a).Circ) : Prop where
  bits : Unif.Listed e fun a => (T a).Pb
  κ : PTime e fun a => (T a).κ
  π : PTime e fun a => (T a).π
  e₀ : PTime e fun a => (Γ a).e₀
  d : PTime e fun a => (Γ a).d
  top : PTime e fun a => (Γ a).top
  labels : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).dc.coef p.2
  pad : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).pad.coef p.2
  function : SecureFunction e (fun a => Fin (2 ^ (2 * (T a).n))) fun a (k : V (T a).κ) (x : V (T a).π) =>
    (Γ a).pad.val x k (Γ a).d (Γ a).top
  hint : HardOnAverage e
    (fun a (p : ((T a).Pb → F2) × (T a).Vec) v o => (Γ a).dc.val p.1 p.2 (Γ a).e₀ ((Γ a).out v o)) fun a => (T a).v₀

/-- Keeps the notions of efficiency and security folded until the end of the file. A rule that does not fit is then
rejected at once. -/
macro "fold_notions" : command =>
  `(attribute [local irreducible] Secure NoAdvice.Coins USpan PTree allOf sorted Keys.Bl)

end NoAdvice
